import json, subprocess, time, datetime, sys
OUT = "e1052_pr_titles.json"
titles = {}
def search(q, page):
    r = subprocess.run(["gh", "api", "--method", "GET", "search/issues", "-f", "q=" + q, "-F", "per_page=100", "-F", f"page={page}",
                        "--jq", "{total_count, items: [.items[] | {t: .title, n: .number, u: .user.login}]}"],
                       capture_output=True, text=True)
    if r.returncode != 0:
        return None, r.stderr[-300:]
    return json.loads(r.stdout), None
start = datetime.datetime(2026, 11, 27, 0, 0)
end = datetime.datetime(2026, 11, 30, 1, 0)
step = datetime.timedelta(hours=1)
t = start
while t < end:
    a, b = t, t + step
    q = f"repo:lefttosolve2/open-math-agents is:pr is:open in:title Erdos1052 created:{a:%Y-%m-%dT%H:%M:%SZ}..{b:%Y-%m-%dT%H:%M:%SZ}"
    page = 1
    while True:
        res, err = search(q, page)
        time.sleep(2.2)
        if res is None:
            print("ERR", a, err, flush=True); time.sleep(20); continue
        for it in res["items"]:
            titles.setdefault(it["t"].strip(), []).append([it["n"], it["u"]])
        if res["total_count"] > 1000:
            print("WINDOW TOO BIG", a, res["total_count"], flush=True)
        if page * 100 >= min(res["total_count"], 1000):
            break
        page += 1
    print(f"{a:%m-%d %H}: total so far {len(titles)}", flush=True)
    t = b
json.dump(titles, open(OUT, "w"))
print("DONE", len(titles))
