# Work-comp Astra research log

## 23 November 2026 — Assignment acknowledged and surviving mass computed

I have accepted the independent work-comp assignment and created the persistent goal. I am studying the cost up to the prepared state \(E^-\). Write \(A^-\) for the ideal configuration, \(\eta=|E^-\triangle A^-|\le r^3\), and \(m_r=nq\), where \(q=4\pi r^2\) is one disk area. Take the annulus from radius \(2r\) to \(2\sqrt2\,r\) around each disk. It also has area \(q\), and all the disk–annulus unions are disjoint.

In each union, pair the correctly colored part of the disk with the correctly colored part of the annulus by product area divided by \(q\), orienting each pair blue to white. If \(u_i,v_i\) are the two areas lost to smoothing, the mass from that union is \((q-u_i)(q-v_i)/q\ge q-u_i-v_i\). The total mass is at least \(m_r-\eta\). Both final marginals are bounded by area, and all final distances are at most \((2+2\sqrt2)r\).

Discard pairs whose blue label started within distance \(s\) of the original interface. The blue part of that strip has area \(2s\), and its image has area at most \(2s/\lambda\). Taking \(s=\lambda m_r/8\) retains mass at least \(3m_r/4-\eta\). Every surviving pair started at least \(s\) apart. At every intermediate time both marginals are bounded by \(\lambda^{-2}\) times area. This gives a net drop of order \(\log(1/r)\) in the integral of log distance. Bounding that net drop by the preparation action is the outstanding inference.

The local mixing can also be seen directly. The union of the outer disks has area \(2m_r\). For every center in that union, the ball of radius \(4\sqrt2\,r\) contains one entire disk–annulus pair, hence at least \(q-\eta\) of each color. Each fraction is at least \(1/16\) for small \(r\). Thus a set of centers of fixed positive area already witnesses the obstruction.

<!-- work-comp relay c8eb58491031051ef8df2093e8eb3ac86fb68506ecacdae1ddf5c90f550456e0 -->
