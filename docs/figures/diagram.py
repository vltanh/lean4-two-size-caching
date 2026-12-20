"""Draw the three omission states used in the manuscript."""

from pathlib import Path
from subprocess import check_output

from reportlab.lib.colors import HexColor as color
from reportlab.pdfbase import pdfmetrics
from reportlab.pdfbase.ttfonts import TTFont
from reportlab.pdfgen import canvas

fonts = Path(
    check_output(["fc-match", "-f", "%{file}", "DejaVu Sans"], text=True)
).parent
output = Path(__file__).resolve().parents[1] / "paper" / "figures" / "states.pdf"
for alias, name in [("reg", "DejaVuSans"), ("bold", "DejaVuSans-Bold")]:
    pdfmetrics.registerFont(TTFont(alias, str(fonts / (name + ".ttf"))))
c = canvas.Canvas(str(output), pagesize=(432, 72), invariant=1)
c.setTitle("Omission states of a triple")
ink, blue, teal, pale = map(color, ("#222D42", "#234761", "#09685D", "#F0F6F5"))
for i, v in enumerate([3, 2, 1]):
    x = 59 + 157 * i
    for j in (1, 2, 3):
        xx = x + 30 * (j - 2)
        c.setLineWidth(1.25)
        c.setStrokeColor(teal if j == v else blue)
        c.setFillColor(pale if j == v else blue)
        c.roundRect(xx - 12.5, 30, 25, 25, 3, stroke=1, fill=1)
        c.setFillColor(teal if j == v else color("#FFFFFF"))
        c.setFont("bold", 11)
        c.drawCentredString(xx, 38.5, str(j))
    c.setFont("reg", 10)
    c.setFillColor(ink)
    c.drawCentredString(x, 11, "Omit " + str(v))
    if i != 2:
        c.setLineWidth(1.25)
        c.setStrokeColor(teal)
        c.line(x + 55, 42.5, x + 102, 42.5)
        c.line(x + 96, 46.5, x + 102, 42.5)
        c.line(x + 96, 38.5, x + 102, 42.5)
c.showPage()
c.save()
