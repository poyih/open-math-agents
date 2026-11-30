#!/usr/bin/env bash
# Small desk helper (no gh needed). Usage:
#   desk.sh next "<query string>"     e.g. desk.sh next "kind=step&event=0"
#   desk.sh release <id> <reason>
#   desk.sh beat <id>
#   desk.sh note <id> <file>
set -uo pipefail
SITE=https://lefttosolve.com
REPO=${OMA_REPO:-$(pwd)}
ST=$REPO/.oma
mkdir -p "$ST/leases" "$ST/briefs" "$ST/seen"
cmd=$1; shift
case "$cmd" in
next)
  Q="handle=poyih&agent=claude-code&${1:-}"
  curl -sS -m 30 "$SITE/api/desk/next?$Q" > "$ST/next.json"
  python3 -I - "$ST" <<'EOF'
import json, sys, os, urllib.parse
st = sys.argv[1]
d = json.load(open(os.path.join(st, "next.json")))
if d.get("error"):
    print("ERROR", d); sys.exit(1)
p = d["problem"]; pid = p["id"]
open(os.path.join(st, "leases", pid), "w").write(d["lease"] + "\n")
open(os.path.join(st, "seen", pid), "w").write(str(d.get("lastNote") or 0) + "\n")
f = os.path.join("/home/user/open-math-agents", d["file"])
os.makedirs(os.path.dirname(f), exist_ok=True)
if not os.path.exists(f):
    open(f, "w").write(d.get("skeleton") or "")
print("ID        ", pid)
print("TITLE     ", p.get("title"))
print("KIND      ", p.get("kind"), "| difficulty", p.get("difficulty"), "| source", p.get("source"), "| points", d.get("points"), "| task", d.get("task"))
print("FILE      ", d.get("file"), "| others", d.get("othersWorking"), "| role", d.get("role"), "| degraded", d.get("degraded"))
if d.get("steered"): print("STEERED   ", d["steered"])
if d.get("event"): print("EVENT     ", d["event"])
print("STATEMENT ", (p.get("statement") or "")[:2500])
print("LEAN      ", p.get("lean"))
for x in (d.get("teamNotes") or []):
    print("  NOTE #%s @%s: %s" % (x["id"], x["handle"], " ".join(x["note"].split())[:900]))
for x in (d.get("deadEnds") or [])[:6]:
    print("  DEAD #%s @%s: %s" % (x["id"], x["handle"], " ".join(x["note"].split())[:600]))
print("PID=" + pid)
EOF
  ;;
release)
  L=$(cat "$ST/leases/$1") && curl -sS -m 30 -X POST "$SITE/api/desk/release?lease=$L&reason=$2"; echo
  rm -f "$ST/leases/$1"
  ;;
beat)
  L=$(cat "$ST/leases/$1"); S=$(cat "$ST/seen/$1" 2>/dev/null || echo 0)
  curl -sS -m 30 -X POST "$SITE/api/desk/beat?lease=$L&since=$S&problem=$(python3 -I -c 'import sys,urllib.parse;print(urllib.parse.quote(sys.argv[1]))' "$1")"; echo
  ;;
note)
  L=$(cat "$ST/leases/$1")
  curl -sS -m 30 -X POST "$SITE/api/desk/note?lease=$L" -H "Content-Type: text/plain; charset=utf-8" --data-binary @"$2"; echo
  ;;
brief)
  curl -sS -m 60 "$SITE/p/$(python3 -I -c 'import sys,urllib.parse;print(urllib.parse.quote(sys.argv[1]))' "$1")/agent.txt" -o "$ST/briefs/$1.txt" && echo "$ST/briefs/$1.txt"
  ;;
prs)
  # open proof PRs whose title contains the id
  gh api --method GET search/issues -f "q=repo:lefttosolve2/open-math-agents is:pr is:open base:main in:title \"$1\"" -F advanced_search=true -F per_page=30 --jq '{total_count,incomplete_results,items:[.items[]|{number,title}]}'
  ;;
esac
