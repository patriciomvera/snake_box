import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1
import Mathlib
namespace Q7.Orbit012347
def adjacent (p x : Nat) : Bool := [1,2,4,8,16,32].contains (p ^^^ x)

def odd6 (x : Nat) : Bool :=
  ((List.range 6).countP x.testBit % 2 == 1)


-- Only the disjoint successive pairs of the projected walk are needed.
def paired : List Nat → Prop
  | [] => True
  | [_] => False
  | x :: y :: xs => adjacent x y = true ∧ paired xs


set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
private theorem flip (x y : Nat) (hx : x < 64) (a : adjacent x y) :
    odd6 x != odd6 y := by
  have all : ∀ i : Fin 64, [1,2,4,8,16,32].all
      (fun k => odd6 i.val != odd6 (i.val ^^^ k)) = true := by decide
  have t := List.all_eq_true.mp (all ⟨x,hx⟩) (x ^^^ y) (List.contains_iff_mem.mp a)
  simp only [← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor] at t
  exact t

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
private theorem balance (w : List Nat) (bounds : ∀ x ∈ w, x < 64)
    (pairs : paired w) : 2 * w.countP odd6 = w.length := by
  match w with
  | [] => simp
  | [_] => exact False.elim pairs
  | x :: y :: xs =>
    have ih := balance xs (fun z hz => bounds z (by simp [hz])) pairs.2
    have f := flip x y (bounds x (by simp)) pairs.1
    cases ex : odd6 x <;> cases ey : odd6 y <;>
      simp [ex,ey] at f ⊢ <;> omega

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
-- true indexes odd holes (the two even ports).
def fstPort (b : Bool) : Nat := if b then 0 else 42
def sndPort (b : Bool) : Nat := if b then 48 else 44
def common (b : Bool) : List Nat := if b then [16,32] else [40,46]
def exclL (b : Bool) : List Nat := if b then [1,2,4,8] else [10,34,43,58]
def exclR (b : Bool) : List Nat := if b then [49,50,52,56] else [12,36,45,60]
def region (b : Bool) := common b ++ exclL b ++ exclR b
def columns (b : Bool) := (List.range 64).filter (fun x => odd6 x == b)
def outside (b : Bool) := (columns b).filter (fun x => !(region b).contains x)
def missing (w l : List Nat) := (l.filter (fun x => !w.contains x)).length

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem balanceBoth (w : List Nat) (bounds : ∀ x ∈ w, x < 64) (nd : w.Nodup)
    (size : w.length = 48) (pairs : paired w) (b : Bool) : missing w (columns b) = 8 := by
  have no : (columns b).Nodup := List.nodup_range.sublist List.filter_sublist
  have bal := balance w bounds pairs
  have cnt : w.countP (fun x => odd6 x == b) = 24 := by
    have splitCount (l : List Nat) :
        l.countP odd6 + l.countP (fun x => !odd6 x) = l.length := by
      induction l with
      | nil => simp
      | cons x xs ih => cases e : odd6 x <;> simp [e] <;> omega
    have := splitCount w
    cases b
    · simp; change w.countP (fun x => !odd6 x) = 24; omega
    · simp; change w.countP odd6 = 24; omega
  have eq : ((columns b).filter w.contains).length = w.countP (fun x => odd6 x == b) := by
    rw [List.countP_eq_length_filter]
    apply Nat.le_antisymm
    · apply List.Nodup.length_le_of_subset (no.sublist List.filter_sublist)
      intro x hx
      simp only [columns,List.mem_filter,List.contains_iff_mem] at hx ⊢
      exact ⟨hx.2,hx.1.2⟩
    · apply List.Nodup.length_le_of_subset (nd.sublist List.filter_sublist)
      intro x hx
      simp only [columns,List.mem_filter,List.contains_iff_mem,List.mem_range] at hx ⊢
      exact ⟨⟨bounds x hx.1,hx.2⟩,hx.1⟩
  have part := partition (columns b) w (fun _ => true)
  have trivialFilter (l : List Nat) : l.filter (fun _ => true) = l := by
    induction l with
    | nil => rfl
    | cons x xs ih => simp [ih]
  simp only [List.countP_eq_length_filter, trivialFilter] at part
  have total : (columns b).length = 32 := by cases b <;> decide
  unfold missing
  omega

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem missing_append (w a b : List Nat) :
    missing w (a++b) = missing w a + missing w b := by simp [missing,List.filter_append]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem demand (w ns : List Nat) (x : Nat) (nsOk : ns.Nodup ∧ ns.length = 6 ∧ ∀ y ∈ ns, adjacent x y)
    (degree : w.countP (adjacent x) ≤ 2) : 4 ≤ missing w ns := by
  have part := partition ns w (adjacent x)
  have all (l : List Nat) (h : ∀ y ∈ l, adjacent x y) : l.countP (adjacent x) = l.length := by
    induction l with
    | nil => rfl
    | cons y ys ih =>
      simp [h y (by simp),ih (fun z hz => h z (by simp [hz]))]
  have sub := subsetCount ns w (adjacent x) nsOk.1
  rw [all ns nsOk.2.2,all _ (fun y hy => nsOk.2.2 y (List.mem_filter.mp hy).1),
    all _ (fun y hy => nsOk.2.2 y (List.mem_filter.mp hy).1)] at part
  rw [all _ (fun y hy => nsOk.2.2 y (List.mem_filter.mp hy).1)] at sub
  unfold missing; omega

-- A reusable local statement. The two lists of six distinct neighbors
-- certify the decomposition directly, without choosing a cube isometry.
def neighborhood (x : Nat) (ns : List Nat) : Prop :=
  ns.Nodup ∧ ns.length = 6 ∧ ∀ y ∈ ns, adjacent x y
instance (x ns) : Decidable (neighborhood x ns) := by unfold neighborhood; infer_instance

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem exclusive_demand (w : List Nat) (x y : Nat) (shared left right : List Nat)
    (nx : neighborhood x (shared ++ left)) (ny : neighborhood y (shared ++ right))
    (dx : w.countP (adjacent x) ≤ 2) (dy : w.countP (adjacent y) ≤ 2) :
    4 - missing w shared ≤ missing w left ∧
    4 - missing w shared ≤ missing w right := by
  have a := demand w _ x nx dx
  have c := demand w _ y ny dy
  rw [missing_append] at a c
  omega

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem pair_geometry (b : Bool) :
    odd6 (fstPort b) = odd6 (sndPort b) ∧
    (List.range 6).countP (fstPort b ^^^ sndPort b).testBit = 2 ∧
    (common b).length = 2 ∧ (exclL b).length = 4 ∧ (exclR b).length = 4 ∧
    (region b).Nodup ∧
    neighborhood (fstPort b) (common b ++ exclL b) ∧
    neighborhood (sndPort b) (common b ++ exclR b) := by
  cases b <;> decide

structure PoolCut (w : List Nat) (b : Bool) : Prop where
  eight : missing w (columns b) = 8
  left : 4 - missing w (common b) ≤ missing w (exclL b)
  right : 4 - missing w (common b) ≤ missing w (exclR b)
  outer : missing w (outside b) ≤ missing w (common b)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem geometry (w : List Nat) (bounds : ∀ x ∈ w, x < 64) (nd : w.Nodup)
    (size : w.length = 48) (pairs : paired w)
    (degree : ∀ p ∈ [0,42,44,48], w.countP (adjacent p) ≤ 2) (b : Bool) : PoolCut w b := by
  have eight := balanceBoth w bounds nd size pairs b
  obtain ⟨_,_,_,_,_,_,nx,ny⟩ := pair_geometry b
  obtain ⟨dl,dr⟩ := exclusive_demand w _ _ _ _ _ nx ny
    (degree _ (by cases b <;> decide)) (degree _ (by cases b <;> decide))
  have sub : region b ++ outside b ⊆ columns b := by cases b <;> decide
  have nod : (region b ++ outside b).Nodup := by cases b <;> decide
  have bound : missing w (region b ++ outside b) ≤ missing w (columns b) := by
    apply List.Nodup.length_le_of_subset (nod.sublist List.filter_sublist)
    intro x hx
    obtain ⟨m,u⟩ := List.mem_filter.mp hx
    exact List.mem_filter.mpr ⟨sub m,u⟩
  simp only [region,missing_append] at bound
  exact ⟨eight,dl,dr,by omega⟩
end Q7.Orbit012347
namespace Q7.Orbit012347
abbrev Path := Fin 52 → Bool × Fin 64
abbrev pack (x : Fin 64) := x.val
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem pack_lt (x : Fin 64) : pack x < 64 := x.isLt
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem pack_injective : Function.Injective pack := fun _ _ e => Fin.ext e
abbrev col (p : Path) (i : Fin 52) := pack (p i).2
abbrev Good (p : Path) := Function.Injective p ∧ ∀ i j,
  ((p i).1=(p j).1 ∧ adjacent (col p i) (col p j)) ∨ ((p i).1≠(p j).1 ∧ (p i).2=(p j).2) ↔
  i.val+1=j.val ∨ j.val+1=i.val
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem adj_pack (x y : Fin 64) : adjacent (pack x) (pack y) ↔ adjacent (pack x) (pack y) := Iff.rfl
def Ports (p : Path) (a b c d e : Nat) (len : a+b+c+d+e=47) :=
  [col p ⟨a,by omega⟩,col p ⟨a+1+b+1,by omega⟩,
   col p ⟨a+1+b+1+c,by omega⟩,col p ⟨a+1+b+1+c+1+d+1,by omega⟩]

def side (p : Path) (k l m n : Nat) (i : Nat) :=
  if i ≤ k ∨ (l < i ∧ i ≤ m) ∨ n < i then (p 0).1 else !(p 0).1


def Shape (p : Path) (a b c d e : Nat) :=
    ∀ i, (p i).1 = side p a (a+b+1) (a+b+c+2) (a+b+c+d+3) i.val
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem sides (p : Path) (a b c d e : Nat) (_ : a+b+c+d+e=47) (sh : Shape p a b c d e) :
    ∀ i, (p i).1 = side p a (a+b+1) (a+b+c+2) (a+b+c+d+3) i.val := sh
structure Cuts where
  k : Nat
  l : Nat
  m : Nat
  n : Nat
  kl : k+1 < l
  lm : l+1 < m
  mn : m+1 < n
  hi : n < 51

def Cuts.cross (t : Cuts) (i : Nat) := i=t.k ∨ i=t.l ∨ i=t.m ∨ i=t.n
def Cuts.rank (t : Cuts) (i : Nat) :=
  if i ≤ t.k then i else if i ≤ t.l then i-1 else if i ≤ t.m then i-2 else if i ≤ t.n then i-3 else i-4

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem step (t : Cuts) (p : Path) (ord : Good p)
    (sh : ∀ i, (p i).1 = side p t.k t.l t.m t.n i.val)
    (i j : Fin 52) (ij : i.val+1=j.val) :
    (t.cross i.val ∧ t.rank i.val = t.rank j.val ∧ col p i = col p j ∧ (p i).1 ≠ (p j).1) ∨
    (¬t.cross i.val ∧ t.rank i.val + 1 = t.rank j.val ∧ adjacent (col p i) (col p j)) := by
  have a := t.kl
  have b := t.lm
  have c := t.mn
  have dh : (p i).1 ≠ (p j).1 ↔ t.cross i.val := by
    rw [sh,sh]
    unfold side Cuts.cross
    split <;> split <;> simp <;> omega
  rcases (ord.2 i j).mpr (Or.inl ij) with h | h
  · have nc := mt dh.mpr (fun z => z h.1)
    refine Or.inr ⟨nc,?_,(adj_pack _ _).mpr h.2⟩
    unfold Cuts.cross at nc
    unfold Cuts.rank
    repeat' first | omega | split
  · have cr := dh.mp h.1
    refine Or.inl ⟨cr,?_,congrArg pack h.2,h.1⟩
    unfold Cuts.cross at cr
    unfold Cuts.rank
    repeat' first | omega | split

def Cuts.pick (t : Cuts) (i : Fin 48) : Fin 52 :=
  ⟨if i.val ≤ t.k then i.val else if i.val+1 ≤ t.l then i.val+1 else
    if i.val+2 ≤ t.m then i.val+2 else if i.val+3 ≤ t.n then i.val+3 else i.val+4,
    by repeat' first | omega | split⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Cuts.right (t : Cuts) (i : Fin 48) : t.rank (t.pick i) = i.val := by
  unfold pick rank
  simp only
  repeat' first | omega | split

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Cuts.bound (t : Cuts) (i : Fin 52) : t.rank i.val < 48 := by
  have := t.kl; have := t.lm; have := t.mn; have := t.hi
  unfold rank
  repeat' first | omega | split

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Cuts.fiber (t : Cuts) (i j : Fin 52) (le : i.val < j.val) :
    t.rank i.val = t.rank j.val → i.val+1=j.val := by
  have := t.kl; have := t.lm; have := t.mn
  unfold rank
  repeat' first | omega | split | intro

structure Trace (t : Cuts) (p : Path) : Prop where
  ord : Good p
  sh : ∀ i, (p i).1 = side p t.k t.l t.m t.n i.val

variable {t : Cuts} {p : Path}
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Trace.same (h : Trace t p) (i j : Fin 52) :
    col p i = col p j ↔ t.rank i.val = t.rank j.val := by
  have f : ∀ u v : Fin 52, u.val + 1 = v.val →
      (col p u = col p v ↔ t.rank u.val = t.rank v.val) := by
    intro u v uv
    rcases step t p h.ord h.sh u v uv with a|a
    · exact iff_of_true a.2.2.1 a.2.1
    · have ne : col p u ≠ col p v := by
        intro eq
        have ad := a.2.2
        rw [eq, adjacent,Nat.xor_self] at ad
        contradiction
      exact iff_of_false ne (by have := a.2.1; omega)
  constructor
  · intro eq
    by_cases s : (p i).1 = (p j).1
    · rw [h.ord.1 (Prod.ext s (pack_injective eq))]
    rcases (h.ord.2 i j).mp (Or.inr ⟨s,pack_injective eq⟩) with a|a
    · exact (f i j a).mp eq
    · exact ((f j i a).mp eq.symm).symm
  · intro e
    by_cases l : i.val < j.val
    · exact (f i j (t.fiber i j l e)).mpr e
    by_cases g : j.val < i.val
    · exact ((f j i (t.fiber j i g e.symm)).mpr e.symm).symm
    rw [show i=j from Fin.ext (by omega)]

def walk (t : Cuts) (p : Path) := List.ofFn fun i : Fin 48 => col p (t.pick i)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Trace.mem (h : Trace t p) (x : Nat) : x ∈ walk t p ↔ ∃ i, col p i = x := by
  rw [walk,List.mem_ofFn]
  constructor
  · rintro ⟨i,rfl⟩; exact ⟨_,rfl⟩
  · rintro ⟨i,rfl⟩
    exact ⟨⟨_,t.bound i⟩,(h.same _ _).mpr (t.right _)⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Trace.nd (h : Trace t p) : (walk t p).Nodup := by
  apply List.pairwise_iff_getElem.mpr
  intro i j hi hj lt eq
  simp only [walk,List.getElem_ofFn] at eq
  have e := (h.same _ _).mp eq
  rw [t.right,t.right] at e
  exact Nat.ne_of_lt lt e

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem paired_fn {n : Nat} (f : Fin n → Nat) (even : n%2 = 0)
    (adj : ∀ i j, i.val+1=j.val → adjacent (f i) (f j)) : paired (List.ofFn f) := by
  match n with
  | 0 => simp [paired]
  | 1 => omega
  | n+2 =>
    rw [List.ofFn_succ,List.ofFn_succ,paired]
    exact ⟨adj 0 (Fin.succ 0) rfl,paired_fn _ (by omega) (fun i j e =>
      adj i.succ.succ j.succ.succ (by simp; omega))⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Trace.pairs (h : Trace t p) : paired (walk t p) := by
  apply paired_fn _ (by decide)
  intro i j ij
  have r := t.right j
  have pos : 0 < (t.pick j).val := by
    apply Classical.byContradiction; intro e
    rw [show (t.pick j).val=0 by omega] at r
    simp [Cuts.rank] at r
    omega
  let v : Fin 52 := ⟨(t.pick j).val - 1,by omega⟩
  have ev : v.val+1=(t.pick j).val := by simp [v]; omega
  rcases step t p h.ord h.sh v (t.pick j) ev with a|a
  · have ne : (t.pick j).val ≠ 0 := by omega
    have pick_first : ∀ u : Fin 52, t.rank u.val = j.val → (t.pick j).val ≤ u.val := by
      intro u
      unfold Cuts.rank Cuts.pick
      simp only
      repeat' first | omega | split | intro
    have := pick_first v (a.2.1.trans r)
    omega
  · have eq := (h.same v (t.pick i)).mpr (by rw [t.right]; have := a.2.1; omega)
    rw [← eq]
    exact a.2.2

def Double (p : Path) (x : Nat) := ∃ i j : Fin 52, i.val+1=j.val ∧
  col p i = x ∧ col p j = x ∧ (p i).1 ≠ (p j).1

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Trace.doubled (h : Trace t p) (i : Fin 52) (cr : t.cross i.val) : Double p (col p i) := by
  have b : i.val < 51 := by
    have := t.kl; have := t.lm; have := t.mn; have := t.hi
    unfold Cuts.cross at cr
    omega
  let j : Fin 52 := ⟨i.val+1,by omega⟩
  rcases step t p h.ord h.sh i j rfl with a|a
  · exact ⟨i,j,rfl,rfl,a.2.2.1.symm,a.2.2.2⟩
  · exact (a.1 cr).elim

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Trace.degree (h : Trace t p) (x : Nat) (dbl : Double p x) :
    (walk t p).countP (adjacent x) ≤ 2 := by
  obtain ⟨i,j,ij,ci,cj,ne⟩ := dbl
  let l : Fin 52 := ⟨i.val-1,by omega⟩
  let r : Fin 52 := ⟨(j.val+1)%52,by omega⟩
  rw [List.countP_eq_length_filter]
  suffices sub : (walk t p).filter (adjacent x) ⊆ [col p l,col p r] from
    (h.nd.sublist List.filter_sublist).length_le_of_subset sub
  intro y mem
  obtain ⟨m,a⟩ := List.mem_filter.mp mem
  obtain ⟨v,rfl⟩ := (h.mem y).mp m
  have sep : col p v ≠ x := by
    intro eq
    rw [eq,adjacent,Nat.xor_self] at a
    contradiction
  have vi : v ≠ i := fun e => sep (e ▸ ci)
  have vj : v ≠ j := fun e => sep (e ▸ cj)
  have close : ∀ u, col p u = x → (p u).1 = (p v).1 →
      u.val+1=v.val ∨ v.val+1=u.val := by
    intro u c s
    rw [← c] at a
    exact (h.ord.2 u v).mp (Or.inl ⟨s,(adj_pack _ _).mp a⟩)
  by_cases si : (p i).1 = (p v).1
  · have := close i ci si
    have eq : v = l := Fin.ext (by simp [l]; omega)
    exact List.mem_cons.mpr (Or.inl (congrArg (col p) eq))
  · have sj : (p j).1 = (p v).1 := by
      cases e : (p i).1 <;> cases f : (p j).1 <;> cases g : (p v).1 <;> simp_all
    have := close j cj sj
    have eq : v = r := Fin.ext (by simp [r,Nat.mod_eq_of_lt (show j.val+1<52 by omega)]; omega)
    simp [eq]

def cutsOf (a b c d e : Nat) (len : a+b+c+d+e=47) (hb : 2≤b) (hc : 2≤c) (hd : 2≤d) :
    Cuts := ⟨a,a+b+1,a+b+c+2,a+b+c+d+3,by omega,by omega,by omega,by omega⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem port_double {a b c d e : Nat} {len : a+b+c+d+e=47} {hb : 2≤b} {hc : 2≤c} {hd : 2≤d}
    (h : Trace (cutsOf a b c d e len hb hc hd) p) (x : Nat)
    (hx : x ∈ Ports p a b c d e len) : Double p x := by
  simp only [Ports,List.mem_cons,List.not_mem_nil,or_false] at hx
  have after : ∀ i : Fin 52, i.val = a+1+b+1 ∨ i.val = a+1+b+1+c+1+d+1 → Double p (col p i) := by
    intro i e1
    let j : Fin 52 := ⟨i.val-1,by omega⟩
    have cr : (cutsOf a b c d e len hb hc hd).cross j.val := by
      simp only [Cuts.cross,cutsOf,j]
      rcases e1 with e1|e1
      · right; left; omega
      · right; right; right; omega
    rcases step _ _ h.ord h.sh j i (by simp [j]; omega) with g|g
    · rw [← g.2.2.1]; exact h.doubled j cr
    · exact (g.1 cr).elim
  rcases hx with rfl|rfl|rfl|rfl
  · exact h.doubled _ (Or.inl rfl)
  · exact after _ (Or.inl rfl)
  · apply h.doubled; right; right; left; simp [cutsOf]; omega
  · exact after _ (Or.inr rfl)

end Q7.Orbit012347
namespace Cert012347
def Valid (f : Nat → Bool) (c : Nat) : Prop :=
  ∃ k, c.testBit k ∧ f (k / 2) = (k % 2 == 0)

def pos (i : Nat) := 2^(2*i)
def neg (i : Nat) := 2^(2*i+1)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem resolve (f : Nat → Bool) (a b i : Nat) (u : Valid f a) (v : Valid f b) :
    Valid f ((a ^^^ pos i) ||| (b ^^^ neg i)) := by
  obtain ⟨x,hx,ex⟩ := u
  obtain ⟨y,hy,ey⟩ := v
  by_cases h : 2*i=x
  · by_cases g : 2*i+1=y
    · subst x y
      rw [show 2*i/2=i by omega,show 2*i%2=0 by omega] at ex
      rw [show (2*i+1)/2=i by omega,show (2*i+1)%2=1 by omega] at ey
      simp_all
    · exact ⟨y,by simp [Nat.testBit_or,Nat.testBit_xor,neg,g,hy],ey⟩
  · exact ⟨x,by simp [Nat.testBit_or,Nat.testBit_xor,pos,h,hx],ex⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem empty (f : Nat → Bool) (h : Valid f 0) : False := by
  obtain ⟨k,hk,_⟩ := h
  simp at hk
end Cert012347
namespace Cert012347
open Q7.Orbit012347
abbrev Assignment := Nat → Bool
def slot (x s : Nat) := 1+x+64*s
def endpoint (x : Nat) := 129+x
def digit (x i : Nat) := 193+12*(odd6 x).toNat + 2*i + (x.testBit i).toNat
def ports : List Nat := [0,42,44,48]
def pin (x : Nat) := ports.contains x
def goodNs (x : Nat) (ns : List Nat) : Prop :=
  ns.Nodup ∧ ∀ y ∈ ns, adjacent x y = true
instance (x ns) : Decidable (goodNs x ns) := by unfold goodNs; infer_instance

def present (f : Assignment) (x : Nat) := f (slot x 0) = true ∨ f (slot x 1) = true

structure Model (f : Assignment) : Prop where
  port : ∀ x s, x ∈ ports → s < 2 → f (slot x s) = true
  sep : ∀ x, x < 64 → x ∉ ports → f (slot x 0) = true → f (slot x 1) = true → False
  upper : ∀ x s ns, x < 64 → s < 2 → goodNs x ns →
    ns.length = (if pin x then 2 else 3) → f (slot x s) = true →
    (∀ y ∈ ns, f (slot y s) = true) → False
  lower : ∀ x s ns, x < 64 → s < 2 → goodNs x ns →
    ns.length = (if pin x then 6 else 5) → f (slot x s) = true →
    (s = 0 ∧ f (endpoint x) = true) ∨ ∃ y ∈ ns, f (slot y s) = true
  bit : ∀ x i, x < 64 → i < 6 → f (endpoint x) = true → f (digit x i) = true
  conflict : ∀ k, k < 12 → f (193+2*k) = true → f (194+2*k) = true → False
  limit : ∀ b xs cs, xs.Nodup → cs.Nodup → xs ⊆ outside b → cs ⊆ common b →
    xs.length + cs.length = 3 → (∀ y ∈ cs, present f y) → ∃ x ∈ xs, present f x

def lits (g : Nat → Nat) : List Nat → Nat
  | [] => 0
  | x::xs => g x ||| lits g xs

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem left {f : Assignment} {a b} (h : Valid f a) : Valid f (a ||| b) := by
  obtain ⟨k,t,e⟩ := h
  exact ⟨k,by simp [Nat.testBit_or,t],e⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem right {f : Assignment} {a b} (h : Valid f b) : Valid f (a ||| b) := by
  rw [Nat.or_comm]; exact left h
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem posOk {f : Assignment} {i} (h : f i = true) : Valid f (pos i) :=
  ⟨2*i,by simp [pos],by rw [show 2*i/2=i by omega,show 2*i%2=0 by omega];exact h⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem negOk {f : Assignment} {i} (h : f i ≠ true) : Valid f (neg i) :=
  ⟨2*i+1,by simp [neg],by rw [show (2*i+1)/2=i by omega,show (2*i+1)%2=1 by omega];exact Bool.eq_false_iff.mpr h⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem anyOk {f : Assignment} {g xs x} (mem : x ∈ xs) (h : Valid f (g x)) : Valid f (lits g xs) := by
  induction xs with
  | nil => contradiction
  | cons y ys ih =>
    rw [lits]
    rcases List.mem_cons.mp mem with rfl|m
    · exact left h
    · exact right (ih m)

namespace Model
variable {f : Assignment} (m : Model f)
include m
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem pinC (x s : Nat) (h : x ∈ ports ∧ s < 2) : Valid f (pos (slot x s)) :=
  posOk (m.port x s h.1 h.2)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem sepC (x : Nat) (h : x < 64 ∧ x ∉ ports) : Valid f (neg (slot x 0) ||| neg (slot x 1)) := by
  by_cases a : f (slot x 0)
  · exact right (negOk (m.sep x h.1 h.2 a))
  exact left (negOk a)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem upC (x s : Nat) (ns : List Nat)
    (h : x < 64 ∧ s < 2 ∧ goodNs x ns ∧ ns.length = (if pin x then 2 else 3)) :
    Valid f (neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) := by
  by_cases a : f (slot x s)
  · apply right
    apply Classical.byContradiction
    intro no
    apply m.upper x s ns h.1 h.2.1 h.2.2.1 h.2.2.2 a
    intro y hy
    exact Classical.byContradiction (fun ne => no (anyOk (g:=fun z => neg (slot z s)) hy (negOk ne)))
  exact left (negOk a)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem lowC (x s : Nat) (ns : List Nat)
    (h : x < 64 ∧ s < 2 ∧ goodNs x ns ∧ ns.length = (if pin x then 6 else 5)) :
    Valid f (neg (slot x s) ||| (if s = 0 then pos (endpoint x) else 0) |||
      lits (fun y => pos (slot y s)) ns) := by
  by_cases a : f (slot x s)
  · rcases m.lower x s ns h.1 h.2.1 h.2.2.1 h.2.2.2 a with ⟨rfl,b⟩|⟨y,hy,b⟩
    · exact left (right (posOk b))
    · exact right (anyOk (g:=fun z => pos (slot z s)) hy (posOk b))
  exact left (left (negOk a))
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem bitC (x i : Nat) (h : x < 64 ∧ i < 6) : Valid f (neg (endpoint x) ||| pos (digit x i)) := by
  by_cases a : f (endpoint x)
  · exact right (posOk (m.bit x i h.1 h.2 a))
  exact left (negOk a)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem conC (k : Nat) (h : k < 12) : Valid f (neg (193+2*k) ||| neg (194+2*k)) := by
  by_cases a : f (193+2*k)
  · exact right (negOk (m.conflict k h a))
  exact left (negOk a)
def both (x : Nat) := pos (slot x 0) ||| pos (slot x 1)
def regionList (b : Bool) : List Nat :=
  if b then [7,11,13,14,19,21,22,25,26,28,31,35,37,38,41,47,55,59,61,62]
  else [3,5,6,9,15,17,18,20,23,24,27,29,30,33,39,51,53,54,57,63]
def which (s t x : Nat) := if x = 16 ∨ x = 40 then s else t
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem poolC (b : Bool) (xs cs : List Nat) (s t : Nat)
    (h : xs.Nodup ∧ cs.Nodup ∧ xs ⊆ regionList b ∧ cs ⊆ common b ∧
      xs.length + cs.length = 3 ∧ s<2 ∧ t<2) :
    Valid f (lits both xs ||| lits (fun y => neg (slot y (which s t y))) cs) := by
  obtain ⟨nx,nc,xo,cc,len,hs,ht⟩ := h
  have sub : regionList b ⊆ outside b := by cases b <;> decide
  by_cases a : ∀ y ∈ cs, f (slot y (which s t y)) = true
  · have pc : ∀ y ∈ cs, present f y := by
      intro y hy
      have e := a y hy
      have dy : which s t y < 2 := by unfold which; split <;> assumption
      rcases (show which s t y = 0 ∨ which s t y = 1 by omega) with g|g
      · rw [g] at e; exact Or.inl e
      · rw [g] at e; exact Or.inr e
    obtain ⟨x,hx,p⟩ := m.limit b xs cs nx nc (fun _ h => sub (xo h)) cc len pc
    apply left
    apply anyOk hx
    exact p.elim (fun u => left (posOk u)) (fun u => right (posOk u))
  · apply right
    apply Classical.byContradiction
    intro no
    apply a
    intro y hy
    exact Classical.byContradiction (fun ne =>
      no (anyOk (g:=fun z => neg (slot z (which s t z))) hy (negOk ne)))
end Model
end Cert012347
namespace Q7.Orbit012347
open Cert012347
def layer (p : Path) (i : Fin 52) : Nat := if (p i).1 = (p 0).1 then 0 else 1
def Seen (p : Path) (x s : Nat) := ∃ i, col p i = x ∧ layer p i = s
def EndAt (p : Path) (x : Nat) := col p 0 = x ∨ col p 51 = x

structure Physical (t : Cuts) (p : Path) : Prop extends Trace t p where
  dbl : ∀ x ∈ ports, Double p x
  only : ∀ i : Fin 52, t.cross i.val → col p i ∈ ports

variable {p : Path} {t : Cuts}

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem physical {a b c d e : Nat} (len : a+b+c+d+e=47) (ord : Good p) (sh : Shape p a b c d e)
    (hb : 2≤b) (hc : 2≤c) (hd : 2≤d) (portsEq : Ports p a b c d e len = ports) :
    Physical (cutsOf a b c d e len hb hc hd) p := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h, fun x hx => port_double h x (portsEq.symm ▸ hx), ?_⟩
  intro i cr
  have hit : ∀ j : Fin 52, i.val+1=j.val → col p i = col p j := by
    intro j e1
    rcases step _ _ ord h.sh i j e1 with g|g
    · exact g.2.2.1
    · exact (g.1 cr).elim
  rw [←portsEq]
  simp only [Ports,List.mem_cons,List.not_mem_nil,or_false]
  simp only [Cuts.cross,cutsOf] at cr
  rcases cr with f|f|f|f
  · left; exact congrArg (col p) (Fin.ext f)
  · right; left; apply hit; simp; omega
  · right; right; left; apply congrArg (col p); apply Fin.ext; simp; omega
  · right; right; right; apply hit; simp; omega

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem layer_eq (p : Path) (i j : Fin 52) : layer p i = layer p j ↔ (p i).1 = (p j).1 := by
  unfold layer
  cases (p i).1 <;> cases (p j).1 <;> cases (p 0).1 <;> decide

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem layer_lt (p : Path) (i : Fin 52) : layer p i < 2 := by unfold layer; split <;> decide

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem col_lt (p : Path) (i : Fin 52) : col p i < 64 := pack_lt (p i).2

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.endLayer (h : Physical t p) : layer p 51 = 0 := by
  have e := h.sh 51
  rw [side,if_pos (by right; right; exact t.hi)] at e
  exact if_pos e

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.both (h : Physical t p) (x s : Nat) (hx : x ∈ ports) (hs : s < 2) :
    Seen p x s := by
  obtain ⟨i,j,_,a,b,c⟩ := h.dbl x hx
  have ne := mt (layer_eq p i j).mp c
  have := layer_lt p i
  have := layer_lt p j
  by_cases g : layer p i = s
  · exact ⟨i,a,g⟩
  exact ⟨j,b,by omega⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.sameCol (h : Physical t p) (i j : Fin 52) (eq : col p i = col p j) (ne : i ≠ j) :
    col p i ∈ ports := by
  have dif : (p i).1 ≠ (p j).1 := fun e => ne (h.ord.1 (Prod.ext e (pack_injective eq)))
  have cross : ∀ u v : Fin 52, u.val+1=v.val → col p u = col p v → col p u ∈ ports := by
    intro u v uv e
    rcases step _ _ h.ord h.sh u v uv with g|g
    · exact h.only u g.1
    · have := (h.toTrace.same u v).mp e
      have := g.2.1
      omega
  rcases (h.ord.2 i j).mp (Or.inr ⟨dif,pack_injective eq⟩) with a|a
  · exact cross i j a eq
  · rw [eq]; exact cross j i a eq.symm

def color (p : Path) (i : Fin 52) : Bool := odd6 (col p i) != (p i).1

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
private theorem flipSix (x y : Nat) (hx : x < 64) (a : adjacent x y) :
    odd6 x != odd6 y := by
  have all : ∀ i : Fin 64, [1,2,4,8,16,32].all
      (fun k => odd6 i.val != odd6 (i.val ^^^ k)) = true := by decide
  have t := List.all_eq_true.mp (all ⟨x,hx⟩) (x ^^^ y) (List.contains_iff_mem.mp a)
  simp only [← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor] at t
  exact t

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.opp (h : Physical t p) : odd6 (col p 0) ≠ odd6 (col p 51) := by
  have flip : ∀ i j : Fin 52, i.val+1=j.val → color p j = !(color p i) := by
    intro i j ij
    unfold color
    rcases (h.ord.2 i j).mpr (Or.inl ij) with ⟨s,a⟩|⟨s,a⟩
    · have e := flipSix _ _ (col_lt p i) ((adj_pack _ _).mpr a)
      rw [s]
      revert e
      change (odd6 (col p i) != odd6 (col p j)) = true → _
      cases odd6 (col p i) <;> cases odd6 (col p j) <;> cases (p j).1 <;> decide
    · rw [show col p i = col p j from congrArg pack a,Bool.eq_not_of_ne s]
      cases odd6 (col p j) <;> cases (p j).1 <;> decide
  have parity : ∀ n (hn : n < 52), color p ⟨n,hn⟩ =
      if n%2=0 then color p 0 else !(color p 0) := by
    intro n
    induction n with
    | zero => intro; rfl
    | succ n ih =>
      intro hn
      rw [flip ⟨n,by omega⟩ ⟨n+1,hn⟩ rfl,ih]
      split <;> split <;> first | omega | simp
  have e : color p 51 = !(color p 0) := parity 51 (by decide)
  have s : (p 51).1 = (p 0).1 := (layer_eq p 51 0).mp (by rw [h.endLayer];simp [layer])
  intro eq
  unfold color at e
  rw [eq,s] at e
  exact (Bool.not_eq_self _).mp e.symm

open scoped Classical
noncomputable def assign (p : Path) (n : Nat) : Bool := by
  classical
  exact decide (if n ≤ 128 then Seen p ((n-1)%64) ((n-1)/64)
                else if n ≤ 192 then EndAt p (n-129)
                else ∃ x i, EndAt p x ∧ i < 6 ∧ digit x i = n)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem cell {x s : Nat} (hx : x < 64) (hs : s < 2) :
    assign p (slot x s) = true ↔ Seen p x s := by
  unfold assign slot
  rw [decide_eq_true_eq,if_pos (by omega),show (1+x+64*s-1)%64 = x by omega,
    show (1+x+64*s-1)/64 = s by omega]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem atEnd {x : Nat} (hx : x < 64) : assign p (endpoint x) = true ↔ EndAt p x := by
  unfold assign endpoint
  rw [decide_eq_true_eq,if_neg (by omega),if_pos (by omega),show 129+x-129=x by omega]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem bits {x i : Nat} (hx : x < 64) (hi : i < 6) (a : assign p (endpoint x) = true) :
    assign p (digit x i) = true := by
  have lo : 192 < digit x i := by unfold digit; omega
  unfold assign
  rw [decide_eq_true_eq,if_neg (by omega),if_neg (by omega)]
  exact ⟨x,i,(atEnd hx).mp a,hi,rfl⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.conflict (h : Physical t p) (k : Nat) (_ : k < 12)
    (a : assign p (193+2*k) = true) (b : assign p (194+2*k) = true) : False := by
  unfold assign at a b
  rw [decide_eq_true_eq,if_neg (by omega),if_neg (by omega)] at a b
  obtain ⟨x,i,ex,hi,dx⟩ := a
  obtain ⟨y,j,ey,hj,dy⟩ := b
  unfold digit at dx dy
  have eq : odd6 x = odd6 y ∧ i = j := by
    cases px : odd6 x <;> cases py : odd6 y <;>
      cases bx : x.testBit i <;> cases byy : y.testBit j <;>
      simp only [px,py,bx,byy,Bool.toNat_false,Bool.toNat_true] at dx dy <;> simp <;> omega
  have xy : x = y := by
    have neq := h.opp
    rcases ex with rfl|rfl <;> rcases ey with rfl|rfl <;> first | rfl | exact (neq eq.1).elim | exact (neq eq.1.symm).elim
  rw [xy,eq.2] at dx
  omega

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.present_iff (h : Physical t p) {x : Nat} (hx : x<64) :
    present (assign p) x ↔ x ∈ walk t p := by
  rw [present, cell hx (by decide),cell hx (by decide), h.toTrace.mem]
  constructor
  · rintro (⟨i,e,_⟩ | ⟨i,e,_⟩) <;> exact ⟨i,e⟩
  · rintro ⟨i,e⟩
    have := layer_lt p i
    by_cases a : layer p i = 0
    · exact Or.inl ⟨i,e,a⟩
    · exact Or.inr ⟨i,e,by omega⟩
end Q7.Orbit012347
namespace Q7.Orbit012347
open Cert012347
variable {p : Path} {t : Cuts}

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem adjBound {x y : Nat} (bx : x < 64) (a : adjacent x y) : y < 64 := by
  have all : ∀ i : Fin 64, [1,2,4,8,16,32].all
      (fun k => decide ((i.val ^^^ k) < 64)) = true := by decide
  have g := List.all_eq_true.mp (all ⟨x,bx⟩) (x ^^^ y) (List.contains_iff_mem.mp a)
  simp [← Nat.xor_assoc] at g
  exact g

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem sixCap {x : Nat} {ys : List Nat} (nd : ys.Nodup) (ad : ∀ y ∈ ys, adjacent x y) :
    ys.length ≤ 6 := by
  apply List.Nodup.length_le_of_subset nd (l₂:=[1,2,4,8,16,32].map (fun z => x ^^^ z))
  intro y hy
  exact List.mem_map.mpr ⟨x ^^^ y,List.contains_iff_mem.mp (ad y hy),
    by rw [← Nat.xor_assoc,Nat.xor_self,Nat.zero_xor]⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.upper (h : Physical t p) (x s : Nat) (ns : List Nat)
    (bx : x<64) (bs : s<2) (n : goodNs x ns) (sz : ns.length = if pin x then 2 else 3)
    (a : assign p (slot x s)) (all : ∀ y ∈ ns, assign p (slot y s) = true) : False := by
  obtain ⟨i,ci,li⟩ := (cell bx bs).mp a
  let l : Fin 52 := ⟨i.val-1,by omega⟩
  let r : Fin 52 := ⟨(i.val+1)%52,by omega⟩
  have close : ∀ j : Fin 52, (i.val+1=j.val ∨ j.val+1=i.val) →
      col p j ∈ [col p l,col p r] := by
    intro j e
    rcases e with e|e
    · have g : j=r := Fin.ext (by simp [r,Nat.mod_eq_of_lt (show i.val+1<52 by omega)]; omega)
      simp [g]
    · have g : j=l := Fin.ext (by simp [l]; omega)
      simp [g]
  have sub : ns ⊆ [col p l,col p r] := by
    intro y hy
    have adj := n.2 y hy
    obtain ⟨j,cj,lj⟩ := (cell (adjBound bx adj) bs).mp (all y hy)
    rw [← ci,← cj] at adj
    rw [← cj]
    exact close j ((h.ord.2 i j).mp (Or.inl ⟨(layer_eq p i j).mp (li.trans lj.symm),
      (adj_pack _ _).mp adj⟩))
  split at sz
  · rename_i hit
    have hp : x ∈ ports := List.contains_iff_mem.mp hit
    have xx : x ∉ ns := by
      intro hx
      have ad := n.2 x hx
      rw [adjacent,Nat.xor_self] at ad; contradiction
    have ox : x ∈ [col p l,col p r] := by
      obtain ⟨j,cj,lj⟩ := h.both x (1-s) hp (by omega)
      have dif : (p i).1 ≠ (p j).1 := by
        intro e
        have := (layer_eq p i j).mpr e
        omega
      rw [← cj]
      exact close j ((h.ord.2 i j).mp (Or.inr ⟨dif,pack_injective (ci.trans cj.symm)⟩))
    have b := (List.nodup_cons.mpr ⟨xx,n.1⟩).length_le_of_subset (List.cons_subset.mpr ⟨ox,sub⟩)
    simp [sz] at b
  · have b := n.1.length_le_of_subset sub
    simp [sz] at b

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.lower (h : Physical t p) (x s : Nat) (ns : List Nat)
    (bx : x<64) (bs : s<2) (n : goodNs x ns) (sz : ns.length = if pin x then 6 else 5)
    (a : assign p (slot x s)) :
    (s = 0 ∧ assign p (endpoint x) = true) ∨ ∃ y ∈ ns, assign p (slot y s) = true := by
  obtain ⟨i,ci,li⟩ := (cell bx bs).mp a
  by_cases lo : i = 0
  · subst i
    exact Or.inl ⟨by simpa [layer] using li.symm,(atEnd bx).mpr (Or.inl ci)⟩
  by_cases hi : i = 51
  · subst i
    exact Or.inl ⟨li.symm.trans h.endLayer,(atEnd bx).mpr (Or.inr ci)⟩
  right
  let l : Fin 52 := ⟨i.val-1,by omega⟩
  let r : Fin 52 := ⟨i.val+1,by omega⟩
  have le : l.val+1=i.val := by simp [l]; omega
  have re : i.val+1=r.val := rfl
  have lr : col p l ≠ col p r := by
    intro eq
    have := t.fiber l r (by omega) ((h.toTrace.same l r).mp eq)
    omega
  apply Classical.byContradiction
  intro no
  have near : ∀ j : Fin 52, i.val+1=j.val ∨ j.val+1=i.val →
      (col p j = x ∧ x ∈ ports) ∨ (adjacent x (col p j) = true ∧ col p j ∉ ns) := by
    intro j ij
    rcases (h.ord.2 i j).mpr ij with ⟨sl,adj⟩|⟨dif,eq⟩
    · right
      refine ⟨ci ▸ (adj_pack _ _).mpr adj,?_⟩
      intro mem
      exact no ⟨_,mem,(cell (col_lt p j) bs).mpr ⟨j,rfl,((layer_eq p i j).mpr sl).symm.trans li⟩⟩
    · have same : col p i = col p j := congrArg pack eq
      exact Or.inl ⟨same.symm.trans ci,ci ▸ h.sameCol i j same (by omega)⟩
  have six : ∀ y, adjacent x y → y ∉ ns → ns.length ≤ 5 := by
    intro y ad ny
    have b := sixCap (x:=x) (List.nodup_cons.mpr ⟨ny,n.1⟩) (by
      intro z hz
      rcases List.mem_cons.mp hz with rfl|m
      · exact ad
      exact n.2 _ m)
    simp at b
    omega
  have u := near l (Or.inr le)
  have v := near r (Or.inl re)
  simp only [pin,List.contains_iff_mem] at sz
  rcases u with ⟨u,hp⟩|⟨u,nu⟩ <;> rcases v with ⟨v,hq⟩|⟨v,nv⟩
  · exact lr (u.trans v.symm)
  · rw [if_pos hp] at sz; have := six _ v nv; omega
  · rw [if_pos hq] at sz; have := six _ u nu; omega
  · have nd : (col p l :: col p r :: ns).Nodup :=
      List.nodup_cons.mpr ⟨by simp [lr,nu],List.nodup_cons.mpr ⟨nv,n.1⟩⟩
    have b := sixCap (x:=x) nd (by
      intro z hz
      simp only [List.mem_cons] at hz
      rcases hz with rfl|rfl|m
      · exact u
      · exact v
      exact n.2 _ m)
    simp at b
    split at sz <;> omega
end Q7.Orbit012347
namespace Q7.Orbit012347
open Cert012347
variable {p : Path} {t : Cuts}

-- Three nonzero words supply bits 1, 2 and 4 of each column mask.
def encode (v x y : Nat) : List Nat :=
  (List.range 6).map fun i => (v.testBit i).toNat + 2*(x.testBit i).toNat + 4*(y.testBit i).toNat

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem tuple_digits : encode 42 44 48 = [0,1,2,3,4,7] := by decide

-- A pair of ports has a two-column intersection. If k of these are occupied,
-- at most 2-k columns can be missing outside the two neighborhoods.
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.limit (h : Physical t p) (cut : ∀ b, PoolCut (walk t p) b)
    (b : Bool) (xs cs : List Nat) (nx : xs.Nodup) (nc : cs.Nodup)
    (xo : xs ⊆ outside b) (cc : cs ⊆ common b)
    (len : xs.length + cs.length = 3) (pc : ∀ y ∈ cs, present (assign p) y) :
    ∃ x ∈ xs, present (assign p) x := by
  apply Classical.byContradiction
  intro no
  let w := walk t p
  have xm : xs.length ≤ missing w (outside b) := by
    apply nx.length_le_of_subset
    intro x hx
    have o := xo hx
    have bx := List.mem_range.mp (List.mem_filter.mp (List.mem_filter.mp o).1).1
    have nw : x ∉ w := fun yes => no ⟨x,hx,(h.present_iff bx).mpr yes⟩
    exact List.mem_filter.mpr ⟨o,by simp [nw]⟩
  let vacant := (common b).filter (fun x => !w.contains x)
  have nd : (common b).Nodup := by cases b <;> decide
  have both : (cs ++ vacant).Nodup := by
    refine List.nodup_append.mpr ⟨nc,nd.sublist List.filter_sublist,?_⟩
    intro x hx y hy e
    subst y
    have bx : x<64 := List.mem_range.mp ((show common b ⊆ List.range 64 by cases b <;> decide) (cc hx))
    have mem : x ∈ w := (h.present_iff bx).mp (pc x hx)
    have miss := (List.mem_filter.mp hy).2
    simp [mem] at miss
  have sub : cs ++ vacant ⊆ common b := by
    intro x hx
    exact (List.mem_append.mp hx).elim (fun u => cc u) (fun u => (List.mem_filter.mp u).1)
  have sum := both.length_le_of_subset sub
  rw [List.length_append,show (common b).length = 2 by cases b <;> decide] at sum
  change cs.length + missing w (common b) ≤ 2 at sum
  have bound : missing w (outside b) ≤ missing w (common b) := (cut b).outer
  omega

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.model (h : Physical t p) (cut : ∀ b, PoolCut (walk t p) b) :
    Model (assign p) := by
  refine ⟨?_,?_,h.upper,h.lower,fun _ _ => bits,h.conflict,h.limit cut⟩
  · intro x s hx hs
    have bx : x<64 := by
      simp [ports] at hx;omega
    exact (cell bx hs).mpr (h.both x s hx hs)
  · intro x bx out a b
    obtain ⟨i,ci,li⟩ := (cell bx (by decide)).mp a
    obtain ⟨j,cj,lj⟩ := (cell bx (by decide)).mp b
    apply out
    rw [← ci]
    exact h.sameCol i j (ci.trans cj.symm) (by intro e; subst j;omega)
end Q7.Orbit012347
namespace Q7.Orbit012347
open Cert012347
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem physicalSet {p : Path} {a b c d e : Nat} (len : a+b+c+d+e=47) (ord : Good p) (sh : Shape p a b c d e)
    (hb : 2≤b) (hc : 2≤c) (hd : 2≤d) (portsEq : ∀ x, x ∈ Ports p a b c d e len ↔ x ∈ ports) :
    Physical (cutsOf a b c d e len hb hc hd) p := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h, fun x hx => port_double h x ((portsEq x).mpr hx), ?_⟩
  intro i cr
  have hit : ∀ j : Fin 52, i.val+1=j.val → col p i = col p j := by
    intro j e1
    rcases step _ _ ord h.sh i j e1 with g|g
    · exact g.2.2.1
    · exact (g.1 cr).elim
  apply (portsEq _).mp
  simp only [Ports,List.mem_cons,List.not_mem_nil,or_false]
  simp only [Cuts.cross,cutsOf] at cr
  rcases cr with f|f|f|f
  · left; exact congrArg (col p) (Fin.ext f)
  · right; left; apply hit; simp; omega
  · right; right; left; apply congrArg (col p); apply Fin.ext; simp; omega
  · right; right; right; apply hit; simp; omega


set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem bridgeSet (p : Path) (a b c d e : Nat) (len : a+b+c+d+e=47)
    (ord : Good p) (sh : Shape p a b c d e) (hb : 2≤b) (hc : 2≤c) (hd : 2≤d)
    (ports : ∀ x, x ∈ Ports p a b c d e len ↔ x ∈ [0,42,44,48]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x ((ports x).mpr hx))
end Q7.Orbit012347
open Q7.Orbit012347 Cert012347



namespace ReplayFast

def Sat (f : Nat → Bool) (m : Nat) : Prop :=
  ∃ i, m.testBit i = true ∧ f (i / 2) = (i % 2 == 0)

def merge (x y k : Nat) : Nat :=
  (x ^^^ (2 ^ (2 * k))) ||| (y ^^^ (2 ^ (2 * k + 1)))

theorem merge_sound {f : Nat → Bool} {x y : Nat} (a : Sat f x) (b : Sat f y) (k : Nat) :
    Sat f (merge x y k) := by
  obtain ⟨i, h, e⟩ := a
  obtain ⟨j, g, d⟩ := b
  by_cases u : 2 * k = i
  · by_cases v : 2 * k + 1 = j
    · subst i j
      have e' : f k = true := by simpa [Nat.mul_div_cancel_left _ (by decide : 0 < 2)] using e
      have d' : f k = false := by
        have h1 : (2 * k + 1) / 2 = k := by omega
        have h2 : (2 * k + 1) % 2 = 1 := by omega
        rw [h1, h2] at d
        exact d
      rw [e'] at d'; cases d'
    · refine ⟨j, ?_, d⟩
      simp [merge, Nat.testBit_or, Nat.testBit_xor, Nat.testBit_two_pow, v, g]
  · refine ⟨i, ?_, e⟩
    simp [merge, Nat.testBit_or, Nat.testBit_xor, Nat.testBit_two_pow, u, h]

theorem or_sound {f : Nat → Bool} {x y : Nat} (a : Sat f x) : Sat f (x ||| y) := by
  obtain ⟨i, h, e⟩ := a
  exact ⟨i, by simp [Nat.testBit_or, h], e⟩

theorem refute {f : Nat → Bool} (h : Sat f 0) : False := by
  obtain ⟨i, a, _⟩ := h
  simp at a

def evenMask (n : Nat) : Nat := (4 ^ n - 1) / 3

theorem evenMask_succ (n : Nat) : evenMask (n + 1) = 1 + 4 * evenMask n := by
  have hdiv : ∀ t, 3 ∣ (4 ^ t - 1) := by
    intro t
    induction t with
    | zero => exact ⟨0, rfl⟩
    | succ k ih =>
      obtain ⟨q, hq⟩ := ih
      have hgk : 1 ≤ 4 ^ k := Nat.one_le_pow k 4 (by decide)
      refine ⟨4 * q + 1, ?_⟩
      rw [Nat.pow_succ, Nat.mul_comm]
      omega
  unfold evenMask
  have h4 : 4 ^ (n + 1) = 4 * 4 ^ n := by rw [Nat.pow_succ, Nat.mul_comm]
  have hge : 1 ≤ 4 ^ n := Nat.one_le_pow n 4 (by decide)
  obtain ⟨q, hq⟩ := hdiv n
  omega

theorem evenMask_even (n : Nat) : ∀ k, (evenMask n).testBit k = true → k % 2 = 0 := by
  induction n with
  | zero => intro k hk; simp [evenMask] at hk
  | succ n ih =>
    intro k hk
    rw [evenMask_succ] at hk
    match k with
    | 0 => rfl
    | 1 =>
      have : (1 + 4 * evenMask n).testBit 1 = false := by
        rw [Nat.testBit_succ]
        have h1 : (1 + 4 * evenMask n) / 2 = 2 * evenMask n := by omega
        rw [h1, Nat.testBit_zero]
        have h2 : (2 * evenMask n) % 2 = 0 := by omega
        simp [h2]
      rw [this] at hk; cases hk
    | k + 2 =>
      rw [Nat.testBit_succ, Nat.testBit_succ] at hk
      have hdiv : (1 + 4 * evenMask n) / 2 / 2 = evenMask n := by omega
      rw [hdiv] at hk
      have := ih k hk
      omega

def res (mask x y : Nat) : Nat :=
  let m := (x &&& (y >>> 1)) &&& mask
  if m != 0 then
    let p := m ^^^ (m &&& (m - 1))
    (x ^^^ p) ||| (y ^^^ (p * 2))
  else
    let m2 := ((x >>> 1) &&& y) &&& mask
    if m2 != 0 then
      let p := m2 ^^^ (m2 &&& (m2 - 1))
      (y ^^^ p) ||| (x ^^^ (p * 2))
    else
      x ||| y

theorem res_sound {f : Nat → Bool} {n x y : Nat} (a : Sat f x) (b : Sat f y) :
    Sat f (res (evenMask n) x y) := by
  unfold res; dsimp only; split
  · rename_i hm
    have hm0 : ((x &&& (y >>> 1)) &&& evenMask n) ≠ 0 := by intro h; simp [h] at hm
    obtain ⟨j, hj_bit, hj_eq⟩ := lsb_pow2 _ hm0
    have hmask : (evenMask n).testBit j = true := by simp [Nat.testBit_and] at hj_bit; exact hj_bit.2
    have hev : j % 2 = 0 := evenMask_even n j hmask
    have hj2 : j = 2 * (j / 2) := by omega
    rw [hj_eq, hj2, show 2 ^ (2 * (j / 2)) * 2 = 2 ^ (2 * (j / 2) + 1) by rw [Nat.pow_succ]]
    exact merge_sound a b (j / 2)
  · split
    · rename_i hm2
      have hm0 : (((x >>> 1) &&& y) &&& evenMask n) ≠ 0 := by intro h; simp [h] at hm2
      obtain ⟨j, hj_bit, hj_eq⟩ := lsb_pow2 _ hm0
      have hmask : (evenMask n).testBit j = true := by simp [Nat.testBit_and] at hj_bit; exact hj_bit.2
      have hev : j % 2 = 0 := evenMask_even n j hmask
      have hj2 : j = 2 * (j / 2) := by omega
      rw [hj_eq, hj2, show 2 ^ (2 * (j / 2)) * 2 = 2 ^ (2 * (j / 2) + 1) by rw [Nat.pow_succ]]
      exact merge_sound b a (j / 2)
    · exact or_sound a

/-- Compact sparse clause decoder: packs 13-bit literal indices (supports up to 4,096 vars). -/
def mkLits : Nat → Nat → Nat
  | 0, _ => 0
  | n + 1, v => if v == 0 then 0 else (1 <<< (v &&& 511)) ||| mkLits n (v >>> 9)

inductive Store4 where
  | tip : Nat → Store4
  | node : Store4 → Store4 → Store4 → Store4 → Store4

def lf (v : Nat) : Store4 := .tip (mkLits 64 v)

def get4 : Store4 → Nat → Nat
  | .tip v, _ => v
  | .node a b c d, i =>
    let r := i % 4; let q := i / 4
    if r < 2 then if r == 0 then get4 a q else get4 b q
    else if r == 2 then get4 c q else get4 d q

def put4 : Nat → Store4 → Nat → Nat → Store4
  | 0, _, _, x => .tip x
  | n + 1, .tip v, i, x =>
    let t := Store4.tip v; let r := i % 4; let q := i / 4
    if r < 2 then
      if r == 0 then .node (put4 n t q x) t t t else .node t (put4 n t q x) t t
    else
      if r == 2 then .node t t (put4 n t q x) t else .node t t t (put4 n t q x)
  | n + 1, .node a b c d, i, x =>
    let r := i % 4; let q := i / 4
    if r < 2 then
      if r == 0 then .node (put4 n a q x) b c d else .node a (put4 n b q x) c d
    else
      if r == 2 then .node a b (put4 n c q x) d else .node a b c (put4 n d q x)

def Good4 (f : Nat → Bool) (s : Store4) : Prop := ∀ i, Sat f (get4 s i)

theorem put4_sound {f : Nat → Bool} (n : Nat) {s : Store4} (h : Good4 f s) (i : Nat) {x : Nat} (hx : Sat f x) :
    Good4 f (put4 n s i x) := by
  induction n generalizing s i with
  | zero => intro _; exact hx
  | succ n ih =>
    cases s with
    | tip v =>
      have hv : Good4 f (.tip v) := h
      have t := ih hv (i / 4)
      intro k; simp only [put4]
      split <;> split <;> (rw [get4]; split <;> split <;> first | exact t (k / 4) | exact hv 0)
    | node a b c d =>
      have ha : Good4 f a := fun j => by
        have := h (4 * j); simpa [get4, show (4 * j) % 4 = 0 by omega, show (4 * j) / 4 = j by omega] using this
      have hb : Good4 f b := fun j => by
        have := h (4 * j + 1); simpa [get4, show (4 * j + 1) % 4 = 1 by omega, show (4 * j + 1) / 4 = j by omega] using this
      have hc : Good4 f c := fun j => by
        have := h (4 * j + 2); simpa [get4, show (4 * j + 2) % 4 = 2 by omega, show (4 * j + 2) / 4 = j by omega] using this
      have hd : Good4 f d := fun j => by
        have := h (4 * j + 3); simpa [get4, show (4 * j + 3) % 4 = 3 by omega, show (4 * j + 3) / 4 = j by omega] using this
      intro k; simp only [put4]
      split <;> split <;> (rw [get4]; split <;> split <;> first
        | exact ih ha (i / 4) (k / 4) | exact ih hb (i / 4) (k / 4)
        | exact ih hc (i / 4) (k / 4) | exact ih hd (i / 4) (k / 4)
        | exact ha (k / 4) | exact hb (k / 4) | exact hc (k / 4) | exact hd (k / 4))

def Claims4 (f : Nat → Bool) : Store4 → Prop
  | .tip m => Sat f m
  | .node a b c d => Claims4 f a ∧ Claims4 f b ∧ Claims4 f c ∧ Claims4 f d

theorem init4 {s : Store4} {f : Nat → Bool} (h : Claims4 f s) : Good4 f s := by
  induction s with
  | tip m => exact fun _ => h
  | node a b c d iha ihb ihc ihd =>
    obtain ⟨ha, hb, hc, hd⟩ := h; intro i; rw [get4]
    split <;> split
    · exact iha ha _
    · exact ihb hb _
    · exact ihc hc _
    · exact ihd hd _

inductive Prog where
  | w4 : Nat → Nat → Nat → Nat → Prog
  | seq : Prog → Prog → Prog

def stepTok (depth : Nat) (mask : Nat) (st : Store4 × Nat) (tok : Nat) : Store4 × Nat :=
  let tag := tok &&& 3
  let slot := tok >>> 2
  if tag == 0 then st
  else if tag == 1 then (st.1, get4 st.1 slot)
  else if tag == 2 then (st.1, res mask st.2 (get4 st.1 slot))
  else (put4 depth st.1 slot st.2, st.2)

def stepWord (depth : Nat) (mask : Nat) (st : Store4 × Nat) (w : Nat) : Store4 × Nat :=
  let st := stepTok depth mask st (w &&& 16383)
  let w := w >>> 14
  let st := stepTok depth mask st (w &&& 16383)
  let w := w >>> 14
  let st := stepTok depth mask st (w &&& 16383)
  stepTok depth mask st (w >>> 14)

def runProg (depth : Nat) (mask : Nat) : Store4 × Nat → Prog → Store4 × Nat
  | st, .w4 a b c d =>
    let st := stepWord depth mask st a
    let st := stepWord depth mask st b
    let st := stepWord depth mask st c
    stepWord depth mask st d
  | st, .seq p q => runProg depth mask (runProg depth mask st p) q

theorem stepTok_sound {f : Nat → Bool} (depth n : Nat) {st : Store4 × Nat}
    (hs : Good4 f st.1) (ha : Sat f st.2) (tok : Nat) :
    Good4 f (stepTok depth (evenMask n) st tok).1 ∧ Sat f (stepTok depth (evenMask n) st tok).2 := by
  unfold stepTok; dsimp only; split
  · exact ⟨hs, ha⟩
  · split
    · exact ⟨hs, hs _⟩
    · split
      · exact ⟨hs, res_sound ha (hs _)⟩
      · exact ⟨put4_sound depth hs _ ha, ha⟩

theorem stepWord_sound {f : Nat → Bool} (depth n : Nat) {st : Store4 × Nat}
    (hs : Good4 f st.1) (ha : Sat f st.2) (w : Nat) :
    Good4 f (stepWord depth (evenMask n) st w).1 ∧ Sat f (stepWord depth (evenMask n) st w).2 := by
  unfold stepWord; dsimp only
  have h1 := stepTok_sound depth n hs ha (w &&& 16383)
  have h2 := stepTok_sound depth n h1.1 h1.2 ((w >>> 14) &&& 16383)
  have h3 := stepTok_sound depth n h2.1 h2.2 (((w >>> 14) >>> 14) &&& 16383)
  exact stepTok_sound depth n h3.1 h3.2 (((w >>> 14) >>> 14) >>> 14)

theorem runProg_sound {f : Nat → Bool} (depth n : Nat) {st : Store4 × Nat}
    (hs : Good4 f st.1) (ha : Sat f st.2) (p : Prog) :
    Good4 f (runProg depth (evenMask n) st p).1 ∧ Sat f (runProg depth (evenMask n) st p).2 := by
  induction p generalizing st with
  | w4 a b c d =>
    unfold runProg; dsimp only
    have h1 := stepWord_sound depth n hs ha a
    have h2 := stepWord_sound depth n h1.1 h1.2 b
    have h3 := stepWord_sound depth n h2.1 h2.2 c
    exact stepWord_sound depth n h3.1 h3.2 d
  | seq p q ihp ihq =>
    unfold runProg
    have h1 := ihp hs ha
    exact ihq h1.1 h1.2

/-- Chunked splice: transfers ONLY the changed live slots between independent kernel theorems,
    resetting Lean's WHNF cache so peak RAM stays flat across arbitrary numbers of chunks! -/
def fits4 (s : Store4) : List (Nat × Nat) → Bool
  | [] => true
  | (i, v) :: t => (get4 s i == mkLits 64 v) && fits4 s t

def carry4 (depth : Nat) (s : Store4) : List (Nat × Nat) → Store4
  | [] => s
  | (i, v) :: t => put4 depth (carry4 depth s t) i (mkLits 64 v)

theorem splice4 {f : Nat → Bool} {depth n : Nat} {s : Store4} (hs : Good4 f s)
    {p : Prog} {a : List (Nat × Nat)}
    (ok : fits4 (runProg depth (evenMask n) (s, get4 s 0) p).1 a = true) :
    Good4 f (carry4 depth s a) := by
  have r := (runProg_sound (st := (s, get4 s 0)) depth n hs (hs 0) p).1
  induction a with
  | nil => exact hs
  | cons hd tl ih =>
    rcases hd with ⟨i, v⟩
    simp only [fits4, Bool.and_eq_true, beq_iff_eq] at ok
    apply put4_sound depth (ih ok.2) i
    rw [← ok.1]
    exact r i

theorem finish_prog {f : Nat → Bool} (depth n : Nat) {s : Store4} (hs : Good4 f s) (p : Prog)
    (he : (runProg depth (evenMask n) (s, get4 s 0) p).2 = 0) : False := by
  have h := (runProg_sound (st := (s, get4 s 0)) depth n hs (hs 0) p).2
  rw [he] at h
  exact refute h

theorem finish_target {f : Nat → Bool} (depth n : Nat) {s : Store4} (hs : Good4 f s) (p : Prog)
    {m : Nat} (he : (runProg depth (evenMask n) (s, get4 s 0) p).2 = m) : Sat f m := by
  have h := (runProg_sound (st := (s, get4 s 0)) depth n hs (hs 0) p).2
  rw [he] at h
  exact h


-- A source-format decoder only: returns the existing certified Prog, preserving each w4.
def packedGroup : Nat → Nat → Prog
  | 0, x =>
    let mask : Nat := 72057594037927935
    .w4 (x &&& mask) ((x >>> 56) &&& mask)
      ((x >>> 112) &&& mask) (x >>> 168)
  | d + 1, x =>
    let n := 224 * 2 ^ d
    .seq (packedGroup d (x &&& ((1 <<< n) - 1))) (packedGroup d (x >>> n))

end ReplayFast

open ReplayFast ReplayFast.Store4
private abbrev w := ReplayFast.Prog.w4
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 524288 in
private def s35435 : Store4 := (node (node (node (node (node (node (lf 3589) (lf 205173) (lf 13081949796388) (lf 3589)) (node (lf 6589012521) (lf 8950044010512400) (lf 6589012521) (lf 6589012521)) (node (lf 32132931271) (lf 8456641385097256) (lf 32132931271) (lf 32132931271)) (node (lf 16808995429) (lf 17343110496320) (lf 16808995429) (lf 16808995429))) (node (node (lf 10876099081) (lf 24469072926) (lf 34393321514) (lf 10876099081)) (node (lf 7664854551) (lf 11977615236120) (lf 7664854551) (lf 7664854551)) (node (lf 48711) (lf 14591636567084) (lf 48711) (lf 48711)) (node (lf 6849983638762731580) (lf 17611010123276) (lf 6849983638762731580) (lf 6849983638762731580))) (node (node (lf 5155429569463331854) (lf 25817546806) (lf 17623358165042) (lf 5155429569463331854)) (node (lf 34006723245) (lf 17062862831640) (lf 34006723245) (lf 34006723245)) (node (lf 66435789) (lf 8883527583068206) (lf 66435789) (lf 66435789)) (node (lf 203659) (lf 6909074462504968) (lf 203659) (lf 203659))) (node (node (lf 5335924988247821320) (lf 6132957760207888) (lf 5335924988247821320) (lf 5335924988247821320)) (node (lf 55677125) (lf 13215362741278) (lf 55677125) (lf 55677125)) (node (lf 34019318445) (lf 8881054755629110) (lf 34019318445) (lf 34019318445)) (node (lf 211265) (lf 16237689066516) (lf 211265) (lf 211265)))) (node (node (node (lf 9808654857) (lf 221565) (lf 25248683046) (lf 9808654857)) (node (lf 8737018385) (lf 8882973800718352) (lf 8737018385) (lf 8737018385)) (node (lf 13040393745) (lf 7261197358891048) (lf 13040393745) (lf 13040393745)) (node (lf 33888004788) (lf 8740319682144328) (lf 33888004788) (lf 33888004788))) (node (node (lf 4938833749578622995) (lf 24471694376) (lf 14705712) (lf 4938833749578622995)) (node (lf 7664855577) (lf 8949220450527256) (lf 7664855577) (lf 7664855577)) (node (lf 8670640303869078) (lf 17065547186220) (lf 8670640303869078) (lf 8670640303869078)) (node (lf 6886012573489609790) (lf 28369254442) (lf 6886012573489609790) (lf 6886012573489609790))) (node (node (lf 25443857) (lf 27430787136) (lf 17624968783928) (lf 25443857)) (node (lf 8471207455) (lf 11566103679006) (lf 8471207455) (lf 8471207455)) (node (lf 27576869) (lf 7472305203609652) (lf 27576869) (lf 27576869)) (node (lf 220445) (lf 18803610636) (lf 220445) (lf 220445))) (node (node (lf 8199099941) (lf 11564214669328) (lf 8199099941) (lf 8199099941)) (node (lf 31327621829) (lf 8879677144858654) (lf 31327621829) (lf 31327621829)) (node (lf 34288819887) (lf 17068231524410) (lf 34288819887) (lf 34288819887)) (node (lf 206155) (lf 16375128551444) (lf 206155) (lf 206155)))) (node (node (node (lf 72205) (lf 24465402896) (lf 31165804582) (lf 72205)) (node (lf 92725) (lf 10878103600152) (lf 92725) (lf 92725)) (node (lf 32401365705) (lf 8951421621282856) (lf 32401365705) (lf 32401365705)) (node (lf 17345866297) (lf 14596203128910) (lf 17345866297) (lf 17345866297))) (node (node (lf 14430743) (lf 26888671276) (lf 13081949796400) (lf 14430743)) (node (lf 5622748059043647512) (lf 17062862812184) (lf 5622748059043647512) (lf 5622748059043647512)) (node (lf 56988313) (lf 7471617203530798) (lf 56988313) (lf 56988313)) (node (lf 17347443265) (lf 34393335344) (lf 17347443265) (lf 17347443265))) (node (node (lf 10280715587439108) (lf 33341632596) (lf 9023582441102416) (lf 10280715587439108)) (node (lf 13219822918814) (lf 6415534129699870) (lf 13219822918814) (lf 13219822918814)) (node (lf 15194165801) (lf 17341499883572) (lf 15194165801) (lf 15194165801)) (node (lf 197931) (lf 17611010109452) (lf 197931) (lf 197931))) (node (node (lf 5408123594653062156) (lf 11976531532816) (lf 5408123594653062156) (lf 5408123594653062156)) (node (lf 14651005515) (lf 14177443814430) (lf 14651005515) (lf 14651005515)) (node (lf 17343763025) (lf 17349552955450) (lf 17343763025) (lf 17343763025)) (node (lf 210263) (lf 12604452) (lf 210263) (lf 210263)))) (node (node (node (lf 6316367367) (lf 23393754136) (lf 25517645866) (lf 6316367367)) (node (lf 8201194005) (lf 7189452077160472) (lf 8201194005) (lf 8201194005)) (node (lf 6128138514200037396) (lf 8948810818018348) (lf 6128138514200037396) (lf 6128138514200037396)) (node (lf 17625670340824) (lf 8883532683341908) (lf 17625670340824) (lf 17625670340824))) (node (node (lf 20574709896) (lf 23379084846) (lf 17624968783920) (lf 20574709896)) (node (lf 16021045) (lf 8950594840072216) (lf 16021045) (lf 16021045)) (node (lf 128715) (lf 14042152343598) (lf 128715) (lf 128715)) (node (lf 17343758913) (lf 18266213384) (lf 17343758913) (lf 17343758913))) (node (node (lf 14105727527) (lf 6062176698642448) (lf 14105727527) (lf 14105727527)) (node (lf 34544647869) (lf 12390737405982) (lf 34544647869) (lf 34544647869)) (node (lf 29152811) (lf 7261199237939254) (lf 29152811) (lf 29152811)) (node (lf 219445) (lf 7331287736023054) (lf 219445) (lf 219445))) (node (node (lf 8468059687) (lf 12526297312272) (lf 8468059687) (lf 8468059687)) (node (lf 8318658068976836) (lf 8883525435584542) (lf 8318658068976836) (lf 8318658068976836)) (node (lf 32408720081) (lf 8739768852584512) (lf 32408720081) (lf 32408720081)) (node (lf 220075) (lf 31703719972) (lf 220075) (lf 220075))))) (node (node (node (node (lf 9703941) (lf 214393) (lf 16380497262628) (lf 9703941)) (node (lf 8737021481) (lf 8739487532224528) (lf 8737021481) (lf 8737021481)) (node (lf 8389164252632262) (lf 12529508576296) (lf 8389164252632262) (lf 8389164252632262)) (node (lf 16271067701) (lf 8953348987871296) (lf 16271067701) (lf 16271067701))) (node (node (lf 10884489737) (lf 27421874206) (lf 16243057784874) (lf 10884489737)) (node (lf 5588619561984091174) (lf 8948808133663768) (lf 5588619561984091174) (lf 5588619561984091174)) (node (lf 60951) (lf 7191378906877996) (lf 60951) (lf 60951)) (node (lf 34560400061) (lf 28358766612) (lf 34560400061) (lf 34560400061))) (node (node (lf 15281266963606) (lf 33870641206) (lf 13081949796408) (lf 15281266963606)) (node (lf 33872505004) (lf 8882974874460184) (lf 33872505004) (lf 33872505004)) (node (lf 48671) (lf 6767930561817652) (lf 48671) (lf 48671)) (node (lf 206089) (lf 10189284059148) (lf 206089) (lf 206089))) (node (node (lf 60904072) (lf 6766276462525456) (lf 60904072) (lf 60904072)) (node (lf 27037191) (lf 14589757518878) (lf 27037191) (lf 27037191)) (node (lf 17349582624940) (lf 17341768319030) (lf 17349582624940) (lf 17349582624940)) (node (lf 220481) (lf 12939141603348) (lf 220481) (lf 220481)))) (node (node (node (lf 22722978441) (lf 215423) (lf 14704678) (lf 22722978441)) (node (lf 5478632320136138768) (lf 8954167179147280) (lf 5478632320136138768) (lf 5478632320136138768)) (node (lf 13040392721) (lf 8879678487035944) (lf 13040392721) (lf 13040392721)) (node (lf 126583) (lf 17069305282632) (lf 126583) (lf 126583))) (node (node (lf 13906453) (lf 27424495656) (lf 31703721008) (lf 13906453)) (node (lf 16257413687) (lf 7190139271932952) (lf 16257413687) (lf 16257413687)) (node (lf 31765077) (lf 8883527314632748) (lf 31765077) (lf 31765077)) (node (lf 34560925375) (lf 28374507562) (lf 34560925375) (lf 34560925375))) (node (node (lf 49689) (lf 32262643776) (lf 7331843665856572) (lf 49689)) (node (lf 17062194735) (lf 8948396622106654) (lf 17062194735) (lf 17062194735)) (node (lf 30722597) (lf 8950048842350644) (lf 30722597) (lf 30722597)) (node (lf 198949) (lf 16236615324684) (lf 198949) (lf 198949))) (node (node (lf 14645746219) (lf 8455813530144784) (lf 14645746219) (lf 14645746219)) (node (lf 8177645701663940) (lf 7472852006637598) (lf 8177645701663940) (lf 8177645701663940)) (node (lf 34154340014) (lf 26868748346) (lf 34154340014) (lf 34154340014)) (node (lf 216397) (lf 8597925945964564) (lf 216397) (lf 216397)))) (node (node (node (lf 20193805) (lf 27686640656) (lf 13081949796390) (lf 20193805)) (node (lf 15718443571) (lf 8947708622027800) (lf 15718443571) (lf 15718443571)) (node (lf 16520780028104) (lf 17477328748584) (lf 16520780028104) (lf 16520780028104)) (node (lf 6777925770117435448) (lf 8951426721556558) (lf 6777925770117435448) (lf 6777925770117435448))) (node (node (lf 41759383) (lf 33331146796) (lf 16243057784880) (lf 41759383)) (node (lf 8471209515) (lf 7190826466705432) (lf 8471209515) (lf 8471209515)) (node (lf 63051) (lf 23379080238) (lf 63051) (lf 63051)) (node (lf 17347437153) (lf 14318905892924) (lf 17347437153) (lf 17347437153))) (node (node (lf 13838868007) (lf 32241664067) (lf 13838868007) (lf 13838868007)) (node (lf 98881) (lf 7471065300229150) (lf 98881) (lf 98881)) (node (lf 33483510473) (lf 8953347377258548) (lf 33483510473) (lf 33483510473)) (node (lf 211245) (lf 10189554067470) (lf 211245) (lf 211245))) (node (node (lf 61954700) (lf 8878438315219984) (lf 61954700) (lf 61954700)) (node (lf 14651005509) (lf 14589760677918) (lf 14651005509) (lf 14651005509)) (node (lf 6633810031209926736) (lf 17488603052090) (lf 6633810031209926736) (lf 6633810031209926736)) (node (lf 218455) (lf 25517642788) (lf 218455) (lf 218455)))) (node (node (node (lf 27824824975) (lf 25809682456) (lf 32779558954) (lf 27824824975)) (node (lf 5550549658663143444) (lf 8456089481795608) (lf 5550549658663143444) (lf 5550549658663143444)) (node (lf 7755433910044820) (lf 12392616454188) (lf 7755433910044820) (lf 7755433910044820)) (node (lf 32831035) (lf 17349552955488) (lf 32831035) (lf 32831035))) (node (node (lf 29031214216) (lf 34136980526) (lf 31165804594) (lf 29031214216)) (node (lf 32799291) (lf 8739763483875352) (lf 32799291) (lf 32799291)) (node (lf 25475669) (lf 14591908161582) (lf 25475669) (lf 25475669)) (node (lf 34560930545) (lf 15961199496200) (lf 34560930545) (lf 34560930545))) (node (node (lf 7663276581) (lf 10464703033360) (lf 7663276581) (lf 7663276581)) (node (lf 34410429628) (lf 8949221255833630) (lf 34410429628) (lf 34410429628)) (node (lf 16806894187) (lf 8738942876680246) (lf 16806894187) (lf 16806894187)) (node (lf 219447) (lf 19878922260) (lf 219447) (lf 219447))) (node (node (lf 14910510607) (lf 13213483693072) (lf 14910510607) (lf 14910510607)) (node (lf 8318657665534092) (lf 6415535471877160) (lf 8318657665534092) (lf 8318657665534092)) (node (lf 16593399697616) (lf 14182007217216) (lf 16593399697616) (lf 16593399697616)) (node (lf 209251) (lf 25248687140) (lf 209251) (lf 209251))))) (node (node (node (node (lf 9710085) (lf 199555) (lf 17617720998948) (lf 9710085)) (node (lf 15183667759) (lf 8950868644239376) (lf 15183667759) (lf 15183667759)) (node (lf 8389164117101710) (lf 13216704918568) (lf 8389164117101710) (lf 8389164117101710)) (node (lf 6705727369736931380) (lf 7262026287585352) (lf 6705727369736931380) (lf 6705727369736931380))) (node (node (lf 28089589385) (lf 21231601182) (lf 16243326221354) (lf 28089589385)) (node (lf 5588619561848556566) (lf 7049264343574552) (lf 5588619561848556566) (lf 5588619561848556566)) (node (lf 126681) (lf 14041883908140) (lf 126681) (lf 126681)) (node (lf 9024618900863164) (lf 28369254436) (lf 9024618900863164) (lf 9024618900863164))) (node (node (lf 15897) (lf 54041658) (lf 16792815695928) (lf 15897)) (node (lf 17062723131) (lf 8954168252889112) (lf 17062723131) (lf 17062723131)) (node (lf 25473617) (lf 13218315531316) (lf 25473617) (lf 25473617)) (node (lf 211225) (lf 18805180428) (lf 211225) (lf 211225))) (node (node (lf 7931188747) (lf 10877029858320) (lf 7931188747) (lf 7931188747)) (node (lf 14114132549) (lf 17338547074078) (lf 14114132549) (lf 14114132549)) (node (lf 17075330639) (lf 8953897401511990) (lf 17075330639) (lf 17075330639)) (node (lf 202053) (lf 19878929428) (lf 202053) (lf 202053)))) (node (node (node (lf 26883465353) (lf 50366016) (lf 31165800486) (lf 26883465353)) (node (lf 5480322201191206928) (lf 6344065068055576) (lf 5480322201191206928) (lf 5480322201191206928)) (node (lf 15187874321) (lf 13766469128232) (lf 15187874321) (lf 15187874321)) (node (lf 33353271) (lf 8953899817431112) (lf 33353271) (lf 33353271))) (node (node (lf 22292997) (lf 33330098216) (lf 25248690224) (lf 22292997)) (node (lf 8739121705) (lf 8878989144779800) (lf 8739121705) (lf 8739121705)) (node (lf 25473561) (lf 12392874928174) (lf 25473561) (lf 25473561)) (node (lf 9024756340341950) (lf 32804497450) (lf 9024756340341950) (lf 9024756340341950))) (node (node (lf 17052177) (lf 52478024) (lf 9023167439884348) (lf 17052177)) (node (lf 25954184863) (lf 11840971626526) (lf 25954184863) (lf 25954184863)) (node (lf 31247911) (lf 8739492364062772) (lf 31247911) (lf 31247911)) (node (lf 207141) (lf 12938067861516) (lf 207141) (lf 207141))) (node (node (lf 14642600485) (lf 6415394811697168) (lf 14642600485) (lf 14642600485)) (node (lf 8177645701663880) (lf 8880226900676638) (lf 8177645701663880) (lf 8177645701663880)) (node (lf 123505) (lf 27674057786) (lf 123505) (lf 123505)) (node (lf 215375) (lf 9023986704902164) (lf 215375) (lf 215375)))) (node (node (node (lf 45162637) (lf 32250060816) (lf 17617452562470) (lf 45162637)) (node (lf 7126927893) (lf 11565298372632) (lf 7126927893) (lf 7126927893)) (node (lf 108115) (lf 8883526777761832) (lf 108115) (lf 108115)) (node (lf 6777925769845846072) (lf 17482429022286) (lf 6777925769845846072) (lf 6777925769845846072))) (node (node (lf 78361) (lf 24473267246) (lf 16243326221360) (lf 78361)) (node (lf 5660817894048293914) (lf 8457463871340568) (lf 5660817894048293914) (lf 5660817894048293914)) (node (lf 113363) (lf 7261198164197422) (lf 113363) (lf 113363)) (node (lf 17346916961) (lf 17623895038035) (lf 17346916961) (lf 17346916961))) (node (node (lf 10351222039006726) (lf 66649184) (lf 10351222039006726) (lf 10351222039006726)) (node (lf 33849919) (lf 8878440194268190) (lf 33849919) (lf 33849919)) (node (lf 33349030600) (lf 13218583966774) (lf 33349030600) (lf 33349030600)) (node (lf 216367) (lf 12938336291854) (lf 216367) (lf 216367))) (node (node (lf 6589011495) (lf 8738113142679568) (lf 6589011495) (lf 6589011495)) (node (lf 5984022775292528652) (lf 8951420279105566) (lf 5984022775292528652) (lf 5984022775292528652)) (node (lf 6633810030940430384) (lf 13769690353728) (lf 6633810030940430384) (lf 6633810030940430384)) (node (lf 218459) (lf 32779555876) (lf 218459) (lf 218459)))) (node (node (node (lf 27690344591) (lf 32252157976) (lf 27938284586) (lf 27690344591)) (node (lf 49375892) (lf 6345164579691544) (lf 49375892) (lf 49375892)) (node (lf 45651) (lf 7049404466883628) (lf 45651) (lf 45651)) (node (lf 66976507) (lf 17488603052128) (lf 66976507) (lf 66976507))) (node (node (lf 30235) (lf 26890768436) (lf 13081949796402) (lf 30235)) (node (lf 32801341) (lf 8458425944022040) (lf 32801341) (lf 32801341)) (node (lf 24422989) (lf 8951422426589230) (lf 24422989) (lf 24422989)) (node (lf 34560406209) (lf 13074970465288) (lf 34560406209) (lf 34560406209))) (node (node (lf 14107824677) (lf 7258445358575632) (lf 14107824677) (lf 14107824677)) (node (lf 38467) (lf 7190140077239326) (lf 38467) (lf 38467)) (node (lf 16806894125) (lf 13768348176438) (lf 16806894125) (lf 16806894125)) (node (lf 205113) (lf 16787446974484) (lf 205113) (lf 205113))) (node (node (lf 5444222897855681574) (lf 17336668025872) (lf 5444222897855681574) (lf 5444222897855681574)) (node (lf 14918915655) (lf 11979762719784) (lf 14918915655) (lf 14918915655)) (node (lf 30729779) (lf 8951012525644864) (lf 30729779) (lf 30729779)) (node (lf 199021) (lf 34393318436) (lf 199021) (lf 199021))))) (node (node (node (node (lf 18619911) (lf 213919) (lf 17623895037988) (lf 18619911)) (node (lf 15179471401) (lf 17061789089808) (lf 15179471401) (lf 15179471401)) (node (lf 15187877453) (lf 17065010295848) (lf 15187877453) (lf 15187877453)) (node (lf 34022484661) (lf 14183080959048) (lf 34022484661) (lf 34022484661))) (node (node (lf 27955371144) (lf 34132786206) (lf 17620136927274) (lf 27955371144)) (node (lf 64581270) (lf 12389932099608) (lf 64581270) (lf 64581270)) (node (lf 108183) (lf 14591639726124) (lf 108183) (lf 108183)) (node (lf 130687) (lf 55337002) (lf 130687) (lf 130687))) (node (node (lf 8139281) (lf 65073210) (lf 16380765699128) (lf 8139281)) (node (lf 17062723103) (lf 11566093717534) (lf 17062723103) (lf 17062723103)) (node (lf 54885) (lf 17478939341876) (lf 54885) (lf 54885)) (node (lf 211229) (lf 16786373232652) (lf 211229) (lf 211229))) (node (node (lf 6588487205) (lf 8947707548285968) (lf 6588487205) (lf 6588487205)) (node (lf 5912387943877872708) (lf 7472302250819614) (lf 5912387943877872708) (lf 5912387943877872708)) (node (lf 17074804271) (lf 14182002491450) (lf 17074804271) (lf 17074804271)) (node (lf 214345) (lf 16237689070612) (lf 214345) (lf 214345)))) (node (node (node (lf 3938827) (lf 22586347536) (lf 34393318438) (lf 3938827)) (node (lf 15450533427) (lf 7047752515075096) (lf 15450533427) (lf 15450533427)) (node (lf 28105874065) (lf 14178785991720) (lf 28105874065) (lf 28105874065)) (node (lf 34156441270) (lf 17069842153548) (lf 34156441270) (lf 34156441270))) (node (node (lf 55652501) (lf 24204306476) (lf 31703724080) (lf 55652501)) (node (lf 16255314473) (lf 14039194301464) (lf 16255314473) (lf 16255314473)) (node (lf 56994505) (lf 12530313882670) (lf 56994505) (lf 56994505)) (node (lf 131713) (lf 25254721584) (lf 131713) (lf 131713))) (node (node (lf 7125357093) (lf 54050894) (lf 8388199738548286) (lf 7125357093)) (node (lf 34276212383) (lf 8456090287101982) (lf 34276212383) (lf 34276212383)) (node (lf 16267922985) (lf 8740316997789748) (lf 16267922985) (lf 16267922985)) (node (lf 204071) (lf 12938067862540) (lf 204071) (lf 204071))) (node (node (lf 8199096845) (lf 8456088408053776) (lf 8199096845) (lf 8199096845)) (node (lf 5948486421909898250) (lf 8739764289181726) (lf 5948486421909898250) (lf 5948486421909898250)) (node (lf 15195230801) (lf 33317503034) (lf 15195230801) (lf 15195230801)) (node (lf 214357) (lf 25248680996) (lf 214357) (lf 214357)))) (node (node (node (lf 53565581) (lf 21246262296) (lf 17623358165030) (lf 53565581)) (node (lf 15719494197) (lf 6345027140737048) (lf 15719494197) (lf 15719494197)) (node (lf 109267) (lf 7048854711065644) (lf 109267) (lf 109267)) (node (lf 17625670871272) (lf 17483234328660) (lf 17625670871272) (lf 17625670871272))) (node (node (lf 14955017) (lf 27426068526) (lf 17620136927280) (lf 14955017)) (node (lf 8740173365) (lf 13764321644568) (lf 8740173365) (lf 8740173365)) (node (lf 128735) (lf 8738941802938414) (lf 128735) (lf 128735)) (node (lf 17346904641) (lf 18268309512) (lf 17346904641) (lf 17346904641))) (node (node (lf 5513169417) (lf 33887942776) (lf 5513169417) (lf 5513169417)) (node (lf 17068593) (lf 7049265148880926) (lf 17068593) (lf 17068593)) (node (lf 17074703667368) (lf 17341768299574) (lf 17074703667368) (lf 17074703667368)) (node (lf 208177) (lf 19072049166) (lf 208177) (lf 208177))) (node (node (lf 8468586023) (lf 6767925729979408) (lf 8468586023) (lf 8468586023)) (node (lf 28105345677) (lf 17475986571294) (lf 28105345677) (lf 28105345677)) (node (lf 34557255401) (lf 8950600208781376) (lf 34557255401) (lf 34557255401)) (node (lf 213345) (lf 25248686116) (lf 213345) (lf 213345)))) (node (node (node (lf 74257) (lf 22590017566) (lf 25517649962) (lf 74257)) (node (lf 32798501524) (lf 7048852026711064) (lf 32798501524) (lf 32798501524)) (node (lf 45591) (lf 8456779360922668) (lf 45591) (lf 45591)) (node (lf 6849983639570143292) (lf 8954181137791096) (lf 6849983639570143292) (lf 6849983639570143292))) (node (node (lf 31253) (lf 33333243956) (lf 17617452562482) (lf 31253)) (node (lf 32799277) (lf 14588955371544) (lf 32799277) (lf 32799277)) (node (lf 47693) (lf 17478134054958) (lf 47693) (lf 47693)) (node (lf 17695063007424) (lf 17610473235464) (lf 17695063007424) (lf 17695063007424))) (node (node (lf 14105727497) (lf 8876926486720528) (lf 14105727497) (lf 14105727497)) (node (lf 5840189336935760900) (lf 8456777481874462) (lf 5840189336935760900) (lf 5840189336935760900)) (node (lf 6561189211801688108) (lf 8950873744513078) (lf 6561189211801688108) (lf 6561189211801688108)) (node (lf 217403) (lf 19877352468) (lf 217403) (lf 217403))) (node (node (lf 49897102) (lf 13213492084752) (lf 49897102) (lf 49897102)) (node (lf 6020121941324106766) (lf 12392069621800) (lf 6020121941324106766) (lf 6020121941324106766)) (node (lf 16271074901) (lf 8881056097806400) (lf 16271074901) (lf 16271074901)) (node (lf 213361) (lf 31165804580) (lf 213361) (lf 213361)))))) (node (node (node (node (node (lf 5639) (lf 203659) (lf 14318905096228) (lf 5639)) (node (lf 8737021485) (lf 7191375148781584) (lf 8737021485) (lf 8737021485)) (node (lf 32132931215) (lf 8738116363905064) (lf 32132931215) (lf 32132931215)) (node (lf 16808995413) (lf 17480549974080) (lf 16808995413) (lf 16808995413))) (node (node (lf 12853773) (lf 41448478) (lf 13081949796394) (lf 12853773)) (node (lf 8470687271) (lf 8456226920750104) (lf 8470687271) (lf 8470687271)) (node (lf 48663) (lf 23110644780) (lf 48663) (lf 48663)) (node (lf 34560407277) (lf 28357186574) (lf 34560407277) (lf 34560407277))) (node (node (lf 25677346447) (lf 28501911606) (lf 17623895038002) (lf 25677346447)) (node (lf 25819441324) (lf 17337741787160) (lf 25819441324) (lf 25819441324)) (node (lf 49759) (lf 8953896327770158) (lf 49759) (lf 49759)) (node (lf 206083) (lf 8175711867140104) (lf 206083) (lf 206083))) (node (node (lf 86664) (lf 6344063994313744) (lf 86664) (lf 86664)) (node (lf 55679173) (lf 13765120652318) (lf 55679173) (lf 55679173)) (node (lf 33885903564) (lf 8951423500331062) (lf 33885903564) (lf 33885903564)) (node (lf 213313) (lf 17612083844116) (lf 213313) (lf 213313)))) (node (node (node (lf 4757210232804084740) (lf 210303) (lf 27938280486) (lf 4757210232804084740)) (node (lf 15183667753) (lf 8953342545420304) (lf 15183667753) (lf 15183667753)) (node (lf 13040392777) (lf 13216713310248) (lf 13040392777) (lf 13040392777)) (node (lf 33350330548) (lf 8881057171548232) (lf 33350330548) (lf 33350330548))) (node (node (lf 76309) (lf 44069928) (lf 25248687152) (lf 76309)) (node (lf 16255315509) (lf 12527361092632) (lf 16255315509) (lf 16255315509)) (node (lf 111193) (lf 17340426141740) (lf 111193) (lf 111193)) (node (lf 6885977045520137278) (lf 29979867178) (lf 6885977045520137278) (lf 6885977045520137278))) (node (node (lf 25461279) (lf 27699223616) (lf 8386962519522364) (lf 25461279)) (node (lf 17062196783) (lf 8455815409192990) (lf 17062196783) (lf 17062196783)) (node (lf 30726757) (lf 13218323922996) (lf 30726757) (lf 30726757)) (node (lf 210207) (lf 18805183500) (lf 210207) (lf 210207))) (node (node (lf 6051088909) (lf 6766963657297936) (lf 6051088909) (lf 6051088909)) (node (lf 28104297097) (lf 8950045889560606) (lf 28104297097) (lf 28104297097)) (node (lf 32409231023) (lf 17343110479930) (lf 32409231023) (lf 32409231023)) (node (lf 209227) (lf 16787446984724) (lf 209227) (lf 209227)))) (node (node (node (lf 4463115) (lf 37778448) (lf 31972683814) (lf 4463115)) (node (lf 8202250803) (lf 8455127409114136) (lf 8202250803) (lf 8202250803)) (node (lf 28105347729) (lf 16515252404264) (lf 28105347729) (lf 28105347729)) (node (lf 16271069753) (lf 8458845508642894) (lf 16271069753) (lf 16271069753))) (node (node (lf 14429715) (lf 28499290156) (lf 13494268229680) (lf 14429715)) (node (lf 5624718865320142872) (lf 17337741767704) (lf 5624718865320142872) (lf 5624718865320142872)) (node (lf 65385113) (lf 12530323844142) (lf 65385113) (lf 65385113)) (node (lf 17347441265) (lf 25523158066) (lf 17347441265) (lf 17347441265))) (node (node (lf 10280715588487684) (lf 33878505556) (lf 9023585662327912) (lf 10280715588487684)) (node (lf 17480567057582) (lf 11978410581022) (lf 17480567057582) (lf 17480567057582)) (node (lf 16267907625) (lf 17478939361332) (lf 16267907625) (lf 16267907625)) (node (lf 199979) (lf 8316449893414924) (lf 199979) (lf 199979))) (node (node (lf 31859235469) (lf 6767375974161424) (lf 31859235469) (lf 31859235469)) (node (lf 10891859469) (lf 8458426749328414) (lf 10891859469) (lf 10891859469)) (node (lf 17343762993) (lf 17486992433210) (lf 17343762993) (lf 17343762993)) (node (lf 213335) (lf 13128740) (lf 213335) (lf 213335)))) (node (node (node (lf 10615537167) (lf 24199063576) (lf 27938283562) (lf 10615537167)) (node (lf 15719492133) (lf 7259820821862424) (lf 15719492133) (lf 15719492133)) (node (lf 6128983214411523092) (lf 7049267027929132) (lf 6128983214411523092) (lf 6128983214411523092)) (node (lf 128635) (lf 8953901428043860) (lf 128635) (lf 128635))) (node (node (lf 14863981684872) (lf 32257925166) (lf 25248690226) (lf 14863981684872)) (node (lf 16793237045) (lf 7262019845134360) (lf 16793237045) (lf 16793237045)) (node (lf 104091) (lf 7473266470984750) (lf 104091) (lf 104091)) (node (lf 34560932601) (lf 18268310536) (lf 34560932601) (lf 34560932601))) (node (node (lf 7661178377) (lf 6132545443344400) (lf 7661178377) (lf 7661178377)) (node (lf 50691260) (lf 8456640042919966) (lf 50691260) (lf 50691260)) (node (lf 32298539) (lf 7472305472045110) (lf 32298539) (lf 32298539)) (node (lf 210231) (lf 19875252244) (lf 210231) (lf 210231))) (node (node (lf 6319525391) (lf 8738250581634064) (lf 6319525391) (lf 6319525391)) (node (lf 7754883078391948) (lf 8953894180286494) (lf 7754883078391948) (lf 7754883078391948)) (node (lf 34557254353) (lf 8880506341988416) (lf 34557254353) (lf 34557254353)) (node (lf 197987) (lf 32779558948) (lf 197987) (lf 197987))))) (node (node (node (node (lf 18092549) (lf 215971) (lf 16792815695908) (lf 18092549)) (node (lf 6589010449) (lf 8950593766330384) (lf 6589010449) (lf 6589010449)) (node (lf 7825252091006094) (lf 7049403930012712) (lf 7825252091006094) (lf 7825252091006094)) (node (lf 16271059509) (lf 8883529998987328) (lf 16271059509) (lf 16271059509))) (node (node (lf 21258769) (lf 27690310686) (lf 16380497262634) (lf 21258769)) (node (lf 5588619561984091158) (lf 6415945641256984) (lf 5588619561984091158) (lf 5588619561984091158)) (node (lf 6165082517612825622) (lf 13767005999148) (lf 6165082517612825622) (lf 6165082517612825622)) (node (lf 34021431997) (lf 55333924) (lf 34021431997) (lf 34021431997))) (node (node (lf 15281266963598) (lf 34139077686) (lf 15968178829368) (lf 15281266963598)) (node (lf 97855) (lf 8953343619162136) (lf 97855) (lf 97855)) (node (lf 114383) (lf 12531129150516) (lf 114383) (lf 114383)) (node (lf 203021) (lf 18801510412) (lf 203021) (lf 203021))) (node (node (lf 60904072) (lf 7047751441333264) (lf 60904072) (lf 60904072)) (node (lf 54366919) (lf 21231596574) (lf 54366919) (lf 54366919)) (node (lf 33885100204) (lf 17479207796790) (lf 33885100204) (lf 33885100204)) (node (lf 222127) (lf 16237689069588) (lf 222127) (lf 222127)))) (node (node (node (lf 27017945737) (lf 217471) (lf 25248686118) (lf 27017945737)) (node (lf 5480322201191733288) (lf 5921852599843864) (lf 5480322201191733288) (lf 5480322201191733288)) (node (lf 15187876369) (lf 8950047231737896) (lf 15187876369) (lf 15187876369)) (node (lf 33354359) (lf 17344184238152) (lf 33354359) (lf 33354359))) (node (node (lf 22295061) (lf 28498241576) (lf 31972680752) (lf 22295061)) (node (lf 7664849433) (lf 7260508016634904) (lf 7664849433) (lf 7664849433)) (node (lf 23374361) (lf 8953896059334700) (lf 23374361) (lf 23374361)) (node (lf 34291441343) (lf 31193878570) (lf 34291441343) (lf 34291441343))) (node (node (lf 33297) (lf 33336389696) (lf 8177093236006972) (lf 33297)) (node (lf 17062194719) (lf 6133921711937566) (lf 17062194719) (lf 17062194719)) (node (lf 26511909) (lf 7472854959427636) (lf 26511909) (lf 26511909)) (node (lf 199973) (lf 17611010102284) (lf 199973) (lf 199973))) (node (node (lf 14641550861) (lf 8737288508952592) (lf 14641550861) (lf 14641550861)) (node (lf 7614145052117128) (lf 13765126950942) (lf 7614145052117128) (lf 7614145052117128)) (node (lf 32275012782) (lf 16519547359290) (lf 32275012782) (lf 32275012782)) (node (lf 218445) (lf 9020138414176276) (lf 218445) (lf 218445)))) (node (node (node (lf 20208141) (lf 28491950096) (lf 14318905096230) (lf 20208141)) (node (lf 8201201189) (lf 6133646028722200) (lf 8201201189) (lf 8201201189)) (node (lf 16520780028048) (lf 8742239532539944) (lf 16520780028048) (lf 16520780028048)) (node (lf 6777925770117427256) (lf 16520352677966) (lf 6777925770117427256) (lf 6777925770117427256))) (node (node (lf 48050839) (lf 33868019756) (lf 16380497262640) (lf 48050839)) (node (lf 16524273195) (lf 7261195211407384) (lf 16524273195) (lf 16524273195)) (node (lf 63003) (lf 17065815602222) (lf 63003) (lf 63003)) (node (lf 17347437121) (lf 17617452574268) (lf 17347437121) (lf 17347437121))) (node (node (lf 10347922430381574) (lf 65073248) (lf 10347922430381574) (lf 10347922430381574)) (node (lf 17071677) (lf 11978420542494) (lf 17071677) (lf 17071677)) (node (lf 33483510441) (lf 8883528388374580) (lf 33483510441) (lf 33483510441)) (node (lf 216365) (lf 10189554591758) (lf 216365) (lf 216365))) (node (node (lf 31724755596) (lf 8948807059921936) (lf 31724755596) (lf 31724755596)) (node (lf 10891856397) (lf 8458839066191902) (lf 10891856397) (lf 10891856397)) (node (lf 6633810031209926704) (lf 7191381591232576) (lf 6633810031209926704) (lf 6633810031209926704)) (node (lf 210267) (lf 27938280484) (lf 210267) (lf 210267)))) (node (node (node (lf 27829019279) (lf 27688737816) (lf 34393317418) (lf 27829019279)) (node (lf 5552520258781471764) (lf 8737564460603416) (lf 5552520258781471764) (lf 5552520258781471764)) (node (lf 8600134121530516) (lf 8456641921968172) (lf 8600134121530516) (lf 8600134121530516)) (node (lf 33355323) (lf 17486992433248) (lf 33355323) (lf 33355323))) (node (node (lf 29031213192) (lf 24474840116) (lf 31703724082) (lf 29031213192)) (node (lf 17070645) (lf 8880500973279256) (lf 17070645) (lf 17070645)) (node (lf 25475661) (lf 8458841213675566) (lf 25475661) (lf 25475661)) (node (lf 34560930497) (lf 18266215432) (lf 34560930497) (lf 34560930497))) (node (node (lf 6587435529) (lf 6765864145661968) (lf 6587435529) (lf 6587435529)) (node (lf 67207870) (lf 12528166399006) (lf 67207870) (lf 67207870)) (node (lf 16805844525) (lf 8879680366084150) (lf 16805844525) (lf 16805844525)) (node (lf 220471) (lf 12939141597204) (lf 220471) (lf 220471))) (node (node (lf 14914706983) (lf 19352548368) (lf 14914706983) (lf 14914706983)) (node (lf 8318658068973708) (lf 11979752758312) (lf 8318658068973708) (lf 8318658068973708)) (node (lf 17624595028176) (lf 8458431312731200) (lf 17624595028176) (lf 17624595028176)) (node (lf 201065) (lf 27938284580) (lf 201065) (lf 201065))))) (node (node (node (node (lf 18106885) (lf 201607) (lf 16245742149668) (lf 18106885)) (node (lf 15179472401) (lf 14175564766224) (lf 15179472401) (lf 15179472401)) (node (lf 107089) (lf 13766462829608) (lf 107089) (lf 107089)) (node (lf 6705586425683814452) (lf 14045642004552) (lf 6705586425683814452) (lf 6705586425683814452))) (node (node (lf 28089588361) (lf 32253730846) (lf 16380765699114) (lf 28089588361)) (node (lf 49901206) (lf 7190001832978456) (lf 49901206) (lf 49901206)) (node (lf 111255) (lf 8458291189422124) (lf 111255) (lf 111255)) (node (lf 9024618898766012) (lf 29979867172) (lf 9024618898766012) (lf 9024618898766012))) (node (node (lf 15889) (lf 55617594) (lf 17617452562488) (lf 15889)) (node (lf 8740695599) (lf 6133646834028574) (lf 8740695599) (lf 8740695599)) (node (lf 33866321) (lf 24184386612) (lf 33866321) (lf 33866321)) (node (lf 213273) (lf 12938067855372) (lf 213273) (lf 213273))) (node (node (lf 14376787499) (lf 8455126335372304) (lf 14376787499) (lf 14376787499)) (node (lf 10890807817) (lf 17475986551838) (lf 10890807817) (lf 10890807817)) (node (lf 17075330607) (lf 8954172279420982) (lf 17075330607) (lf 17075330607)) (node (lf 206149) (lf 12939141604372) (lf 206149) (lf 206149)))) (node (node (node (lf 26887659657) (lf 49219) (lf 34393317414) (lf 26887659657)) (node (lf 7933291059) (lf 6414433812757528) (lf 7933291059) (lf 7933291059)) (node (lf 15192072721) (lf 8458015774642216) (lf 15192072721) (lf 15192072721)) (node (lf 66974455) (lf 14183617829964) (lf 66974455) (lf 66974455))) (node (node (lf 22309397) (lf 33866971176) (lf 25517649968) (lf 22309397)) (node (lf 8739121689) (lf 8949357889481752) (lf 8739121689) (lf 8739121689)) (node (lf 31765065) (lf 6767792317556782) (lf 31765065) (lf 31765065)) (node (lf 9024756338244798) (lf 34415116330) (lf 9024756338244798) (lf 9024756338244798))) (node (node (lf 25440785) (lf 33338486856) (lf 9023442317793340) (lf 25440785)) (node (lf 34276212407) (lf 7048715393062942) (lf 34276212407) (lf 34276212407)) (node (lf 27037223) (lf 14042957649972) (lf 27037223) (lf 27037223)) (node (lf 208165) (lf 13075507339276) (lf 208165) (lf 208165))) (node (node (lf 8200149517) (lf 7048713514014736) (lf 8200149517) (lf 8200149517)) (node (lf 8177645701662856) (lf 8950595645378590) (lf 8177645701662856) (lf 8177645701662856)) (node (lf 15195755089) (lf 16520352668730) (lf 15195755089) (lf 15195755089)) (node (lf 216399) (lf 11029540) (lf 216399) (lf 216399)))) (node (node (node (lf 53551245) (lf 33323806736) (lf 15968447265830) (lf 53551245)) (node (lf 15717393957) (lf 8878027072098328) (lf 15717393957) (lf 15717393957)) (node (lf 43603) (lf 8953895522463784) (lf 43603) (lf 43603)) (node (lf 33485089513) (lf 16521157984340) (lf 33485089513) (lf 33485089513))) (node (node (lf 6564361) (lf 45642798) (lf 16793084132400) (lf 6564361)) (node (lf 5660817894048289818) (lf 8738938850148376) (lf 5660817894048289818) (lf 5660817894048289818)) (node (lf 113355) (lf 7472304398303278) (lf 113355) (lf 113355)) (node (lf 17346916929) (lf 10188747188232) (lf 17346916929) (lf 17346916929))) (node (node (lf 86569) (lf 33348972656) (lf 86569) (lf 86569)) (node (lf 17070649) (lf 8948808938970142) (lf 17070649) (lf 17070649)) (node (lf 33349030568) (lf 13768341877814) (lf 33349030568) (lf 33349030568)) (node (lf 198961) (lf 12938336293902) (lf 198961) (lf 198961))) (node (node (lf 8468586027) (lf 8878850632083472) (lf 8468586027) (lf 8468586027)) (node (lf 5984586550283113484) (lf 16513910226974) (lf 5984586550283113484) (lf 5984586550283113484)) (node (lf 32409246441) (lf 8458018995867712) (lf 32409246441) (lf 32409246441)) (node (lf 221531) (lf 34393314340) (lf 221531) (lf 221531)))) (node (node (node (lf 27694538895) (lf 33325903896) (lf 31703721002) (lf 27694538895)) (node (lf 64059573) (lf 6415533324393496) (lf 64059573) (lf 64059573)) (node (lf 48729) (lf 7190141956287532) (lf 48729) (lf 48729)) (node (lf 129661) (lf 8883536441438320) (lf 129661) (lf 129661))) (node (node (lf 15482395) (lf 27696077876) (lf 14318905096242) (lf 15482395)) (node (lf 16017965) (lf 8739900922829848) (lf 16017965) (lf 16017965)) (node (lf 32815701) (lf 16516057710638) (lf 32815701) (lf 32815701)) (node (lf 34560402113) (lf 18268315656) (lf 34560402113) (lf 34560402113))) (node (node (lf 14103628297) (lf 10464712994832) (lf 14103628297) (lf 14103628297)) (node (lf 100933) (lf 7260508821941278) (lf 100933) (lf 100933)) (node (lf 15195216429) (lf 8950598866604086) (lf 15195216429) (lf 15195216429)) (node (lf 210235) (lf 17612083841044) (lf 210235) (lf 210235))) (node (node (lf 5444222897855681550) (lf 17474107503632) (lf 5444222897855681550) (lf 5444222897855681550)) (node (lf 10622897679) (lf 8456229068233768) (lf 10622897679) (lf 10622897679)) (node (lf 6669628066400871474) (lf 14594324080704) (lf 6669628066400871474) (lf 6669628066400871474)) (node (lf 200045) (lf 25248690212) (lf 200045) (lf 200045))))) (node (node (node (node (lf 70153) (lf 215421) (lf 17624968783908) (lf 70153)) (node (lf 8737020433) (lf 17336668045328) (lf 8737020433) (lf 8737020433)) (node (lf 13040393801) (lf 17477328729128) (lf 13040393801) (lf 13040393801)) (node (lf 33484548789) (lf 8458432386473032) (lf 33484548789) (lf 33484548789))) (node (node (lf 27955370120) (lf 23129511976) (lf 16799258171434) (lf 27955370120)) (node (lf 33067462294) (lf 8456639237613592) (lf 33067462294) (lf 33067462294)) (node (lf 126663) (lf 8740315924047916) (lf 126663) (lf 126663)) (node (lf 6886012574028586078) (lf 58482730) (lf 6886012574028586078) (lf 6886012574028586078))) (node (node (lf 17055257) (lf 66123834) (lf 15969252575288) (lf 17055257)) (node (lf 8471211567) (lf 6766965536346142) (lf 8471211567) (lf 8471211567)) (node (lf 54887) (lf 7050092735397940) (lf 54887) (lf 54887)) (node (lf 212253) (lf 17611010099212) (lf 212253) (lf 212253))) (node (node (lf 8200149547) (lf 6133644954980368) (lf 8200149547) (lf 8200149547)) (node (lf 5911824443228325896) (lf 13215371132958) (lf 5911824443228325896) (lf 5911824443228325896)) (node (lf 17074802255) (lf 14594320924730) (lf 17074802255) (lf 17074802255)) (node (lf 216393) (lf 16787446981652) (lf 216393) (lf 216393)))) (node (node (node (lf 11279883) (lf 23123220496) (lf 25248690214) (lf 11279883)) (node (lf 10774259678341171) (lf 7188490004479000) (lf 10774259678341171) (lf 10774259678341171)) (node (lf 32401366729) (lf 14591102855208) (lf 32401366729) (lf 32401366729)) (node (lf 127609) (lf 17344721109068) (lf 127609) (lf 127609))) (node (node (lf 55666837) (lf 24472742956) (lf 31972683824) (lf 55666837)) (node (lf 16255314457) (lf 14176633779224) (lf 16255314457) (lf 16255314457)) (node (lf 65385173) (lf 6767929756511278) (lf 65385173) (lf 65385173)) (node (lf 17347443321) (lf 28369254448) (lf 17347443321) (lf 17347443321))) (node (node (lf 10277415978813956) (lf 55623764) (lf 9021518440865854) (lf 10277415978813956)) (node (lf 25683648159) (lf 8737565265909790) (lf 25683648159) (lf 25683648159)) (node (lf 16270021221) (lf 8951423231895604) (lf 16270021221) (lf 16270021221)) (node (lf 208167) (lf 17611010106380) (lf 208167) (lf 208167))) (node (node (lf 14645746213) (lf 8737563386861584) (lf 14645746213) (lf 14645746213)) (node (lf 54368971) (lf 8880501778585630) (lf 54368971) (lf 54368971)) (node (lf 17343765073) (lf 33855422522) (lf 17343765073) (lf 17343765073)) (node (lf 217429) (lf 27938278436) (lf 217429) (lf 217429)))) (node (node (node (lf 73231) (lf 10878095997976) (lf 13131818) (lf 73231)) (node (lf 7664323093) (lf 6415395885439000) (lf 7664323093) (lf 7664323093)) (node (lf 109141) (lf 11980299590700) (lf 109141) (lf 109141)) (node (lf 17625670871256) (lf 8742245438120020) (lf 17625670871256) (lf 17625670871256))) (node (node (lf 5047131659050690568) (lf 27694505006) (lf 16248963387440) (lf 5047131659050690568)) (node (lf 17070651) (lf 8458013627158552) (lf 17070651) (lf 17070651)) (node (lf 108235) (lf 8879679292342318) (lf 108235) (lf 108235)) (node (lf 17345864289) (lf 12937530984456) (lf 17345864289) (lf 17345864289))) (node (node (lf 14103629349) (lf 34156379256) (lf 14103629349) (lf 14103629349)) (node (lf 33849913) (lf 7190002638284830) (lf 33849913) (lf 33849913)) (node (lf 28628555) (lf 17479207777334) (lf 28628555) (lf 28628555)) (node (lf 197939) (lf 12938336296974) (lf 197939) (lf 197939))) (node (node (lf 6589009423) (lf 7049400708787216) (lf 6589009423) (lf 6589009423)) (node (lf 31864494733) (lf 8742238190362654) (lf 31864494733) (lf 31864494733)) (node (lf 32409244369) (lf 7262025213843520) (lf 32409244369) (lf 32409244369)) (node (lf 215393) (lf 25517645860) (lf 215393) (lf 215393)))) (node (node (node (lf 4464141) (lf 23126890526) (lf 27938287658) (lf 4464141)) (node (lf 93751) (lf 7189589516114968) (lf 93751) (lf 93751)) (node (lf 42567) (lf 8738254339730476) (lf 42567) (lf 42567)) (node (lf 6849983639570135100) (lf 55361066) (lf 6849983639570135100) (lf 6849983639570135100))) (node (node (lf 31245) (lf 33870116916) (lf 16243326221362) (lf 31245)) (node (lf 25953659565) (lf 8740313239693336) (lf 25953659565) (lf 25953659565)) (node (lf 64093) (lf 8742240337846318) (lf 64093) (lf 64093)) (node (lf 17695061958848) (lf 12937530994696) (lf 17695061958848) (lf 17695061958848))) (node (node (lf 14107824649) (lf 8947295231422480) (lf 14107824649) (lf 14107824649)) (node (lf 28642218693) (lf 8738252460682270) (lf 28642218693) (lf 28642218693)) (node (lf 34020383437) (lf 14180665039926) (lf 34020383437) (lf 34020383437)) (node (lf 219451) (lf 19878925332) (lf 219451) (lf 219451))) (node (node (lf 62487727) (lf 8457462797598736) (lf 62487727) (lf 62487727)) (node (lf 6020685853485732878) (lf 6767791512250408) (lf 6020685853485732878) (lf 6020685853485732878)) (node (lf 16271074869) (lf 8951424842508352) (lf 16271074869) (lf 16271074869)) (node (lf 216433) (lf 31703724068) (lf 216433) (lf 216433)))))) (node (node (node (node (node (lf 9735) (lf 211321) (lf 15968178829348) (lf 9735)) (node (lf 6589012497) (lf 13763247902736) (lf 6589012497) (lf 6589012497)) (node (lf 32132404935) (lf 8878853853308968) (lf 32132404935) (lf 32132404935)) (node (lf 16808995381) (lf 8742242753765440) (lf 16808995381) (lf 16808995381))) (node (node (lf 21242381) (lf 25811255326) (lf 14318905096234) (lf 21242381)) (node (lf 7664848407) (lf 8737701899557912) (lf 7664848407) (lf 7664848407)) (node (lf 60999) (lf 16515789255724) (lf 60999) (lf 60999)) (node (lf 34560404205) (lf 28358759444) (lf 34560404205) (lf 34560404205))) (node (node (lf 25677344399) (lf 47759414) (lf 17624163474482) (lf 25677344399)) (node (lf 33873296052) (lf 17475181264920) (lf 33873296052) (lf 33873296052)) (node (lf 48719) (lf 8954171205679150) (lf 48719) (lf 48719)) (node (lf 208131) (lf 8386818101245960) (lf 208131) (lf 208131))) (node (node (lf 118953) (lf 6414432739015696) (lf 118953) (lf 118953)) (node (lf 101959) (lf 14039999607838) (lf 101959) (lf 101959)) (node (lf 33885903532) (lf 16517131452470) (lf 33885903532) (lf 33885903532)) (node (lf 215361) (lf 19877355540) (lf 215361) (lf 215361)))) (node (node (node (lf 4758337232222555140) (lf 211867) (lf 34393314342) (lf 4758337232222555140)) (node (lf 15179469329) (lf 8883523556536336) (lf 15179469329) (lf 15179469329)) (node (lf 15187876425) (lf 8457466018824232) (lf 15187876425) (lf 15187876425)) (node (lf 33887201460) (lf 8951425916250184) (lf 33887201460) (lf 33887201460))) (node (node (lf 13904403) (lf 25813876776) (lf 25517646896) (lf 13904403)) (node (lf 8739122729) (lf 6767926803721240) (lf 8739122729) (lf 8739122729)) (node (lf 25473621) (lf 17477865619500) (lf 25473621) (lf 25473621)) (node (lf 34560931567) (lf 28369779754) (lf 34560931567) (lf 34560931567))) (node (node (lf 12817) (lf 28504533056) (lf 8598068753628220) (lf 12817)) (node (lf 17062196767) (lf 8737290388000798) (lf 17062196767) (lf 17062196767)) (node (lf 28625477) (lf 8738942608244788) (lf 28625477) (lf 28625477)) (node (lf 215327) (lf 12938067858444) (lf 215327) (lf 215327))) (node (node (lf 14641550885) (lf 7048438636105744) (lf 14641550885) (lf 14641550885)) (node (lf 31325522569) (lf 7191377027829790) (lf 31325522569) (lf 31325522569)) (node (lf 34288279215) (lf 17480549957690) (lf 34288279215) (lf 34288279215)) (node (lf 212301) (lf 17612083851284) (lf 212301) (lf 212301)))) (node (node (node (lf 4463109) (lf 25807585296) (lf 32779563046) (lf 4463109)) (node (lf 7664330277) (lf 8736602387921944) (lf 7664330277) (lf 7664330277)) (node (lf 32401365649) (lf 17065010315304) (lf 32401365649) (lf 32401365649)) (node (lf 16271061561) (lf 8740320487450702) (lf 16271061561) (lf 16271061561))) (node (node (lf 14433815) (lf 45137964) (lf 14318905096240) (lf 14433815)) (node (lf 5624718865319612440) (lf 17475181245464) (lf 5624718865319612440) (lf 5624718865319612440)) (node (lf 63069) (lf 8738254608165934) (lf 63069) (lf 63069)) (node (lf 17347441249) (lf 28369254456) (lf 17347441249) (lf 17347441249))) (node (node (lf 7394316839) (lf 34146942036) (lf 7394316839) (lf 7394316839)) (node (lf 17480567053470) (lf 7048852832017438) (lf 17480567053470) (lf 17480567053470)) (node (lf 6489413298765219880) (lf 8742241143152692) (lf 6489413298765219880) (lf 6489413298765219880)) (node (lf 207147) (lf 8316587332369420) (lf 207147) (lf 207147))) (node (node (lf 49371788) (lf 11976541494288) (lf 49371788) (lf 49371788)) (node (lf 10354461197) (lf 8739901728136222) (lf 10354461197) (lf 10354461197)) (node (lf 15194169905) (lf 17350626701370) (lf 15194169905) (lf 15194169905)) (node (lf 214359) (lf 14701604) (lf 214359) (lf 214359)))) (node (node (node (lf 4866635141830415366) (lf 24467500056) (lf 31165800490) (lf 4866635141830415366)) (node (lf 15719492117) (lf 7470927055968280) (lf 15719492117) (lf 15719492117)) (node (lf 32939281045) (lf 7190004517333036) (lf 32939281045) (lf 32939281045)) (node (lf 33356411) (lf 8954176305952852) (lf 33356411) (lf 33356411))) (node (node (lf 29031214228) (lf 33331671086) (lf 25517649970) (lf 29031214228)) (node (lf 16021037) (lf 14039199553560) (lf 16021037) (lf 16021037)) (node (lf 128667) (lf 14179591298094) (lf 128667) (lf 128667)) (node (lf 34560932593) (lf 12937530985480) (lf 34560932593) (lf 34560932593))) (node (node (lf 14107824679) (lf 6343651677450256) (lf 14107824679) (lf 14107824679)) (node (lf 34410429628) (lf 8738115021727774) (lf 34410429628) (lf 34410429628)) (node (lf 28087851) (lf 13218592358454) (lf 28087851) (lf 28087851)) (node (lf 213303) (lf 19876825108) (lf 213303) (lf 213303))) (node (node (lf 14910510631) (lf 8878988071037968) (lf 14910510631) (lf 14910510631)) (node (lf 8317833031813260) (lf 8954169058195486) (lf 8317833031813260) (lf 8317833031813260)) (node (lf 34557252305) (lf 8950875086690368) (lf 34557252305) (lf 34557252305)) (node (lf 202083) (lf 34393317412) (lf 202083) (lf 202083))))) (node (node (node (node (lf 9705989) (lf 217465) (lf 17617452562468) (lf 9705989)) (node (lf 15179472425) (lf 14038125811728) (lf 15179472425) (lf 15179472425)) (node (lf 8389164252632206) (lf 12529518537768) (lf 8389164252632206) (lf 8389164252632206)) (node (lf 16807938645) (lf 8953898743689280) (lf 16807938645) (lf 16807938645))) (node (node (lf 19499129481) (lf 28495620126) (lf 16792815695914) (lf 19499129481)) (node (lf 5588619149531696150) (lf 12389922138136) (lf 5588619149531696150) (lf 5588619149531696150)) (node (lf 111315) (lf 8458016311513132) (lf 111315) (lf 111315)) (node (lf 9024618900871388) (lf 58479652) (lf 9024618900871388) (lf 9024618900871388))) (node (node (lf 15281266961550) (lf 50364474) (lf 16243057784888) (lf 15281266961550)) (node (lf 8740697655) (lf 8883524630278168) (lf 8740697655) (lf 8740697655)) (node (lf 130783) (lf 8738255413472308) (lf 130783) (lf 130783)) (node (lf 206095) (lf 18803083276) (lf 206095) (lf 206095))) (node (node (lf 60904072) (lf 7188488930737168) (lf 60904072) (lf 60904072)) (node (lf 54104263) (lf 16513910207518) (lf 54104263) (lf 54104263)) (node (lf 122479) (lf 8953347645694006) (lf 122479) (lf 122479)) (node (lf 198981) (lf 16787446980628) (lf 198981) (lf 198981)))) (node (node (node (lf 27022140041) (lf 219519) (lf 25517645862) (lf 27022140041)) (node (lf 5480321169996402704) (lf 6062590089247768) (lf 5480321169996402704) (lf 5480321169996402704)) (node (lf 15192072777) (lf 7261747114709032) (lf 15192072777) (lf 15192072777)) (node (lf 31780407) (lf 17481623715912) (lf 31780407) (lf 31780407))) (node (node (lf 11422413333) (lf 44089384) (lf 32779559984) (lf 11422413333)) (node (lf 16255315497) (lf 12527371054104) (lf 16255315497) (lf 16255315497)) (node (lf 25473609) (lf 8954170937243692) (lf 25473609) (lf 25473609)) (node (lf 34290392767) (lf 31730751530) (lf 34290392767) (lf 34290392767))) (node (node (lf 49681) (lf 33873262656) (lf 8388199470112828) (lf 49681)) (node (lf 17062190623) (lf 6345027946043422) (lf 17062190623) (lf 17062190623)) (node (lf 27577895) (lf 13768079740980) (lf 27577895) (lf 27577895)) (node (lf 202021) (lf 18803613708) (lf 202021) (lf 202021))) (node (node (lf 8200149541) (lf 8878025998356496) (lf 8200149541) (lf 8200149541)) (node (lf 8177095005538440) (lf 8458014432464926) (lf 8177095005538440) (lf 8177095005538440)) (node (lf 17487022103726) (lf 17481623703610) (lf 17487022103726) (lf 17487022103726)) (node (lf 210255) (lf 8598063384919060) (lf 210255) (lf 210255)))) (node (node (node (lf 4830535838627795972) (lf 37797904) (lf 15968178829350) (lf 4830535838627795972)) (node (lf 8201201173) (lf 6344752262828056) (lf 8201201173) (lf 8201201173)) (node (lf 16520780026000) (lf 8882977021943848) (lf 16520780026000) (lf 16520780026000)) (node (lf 6777679273082794040) (lf 17070110589006) (lf 6777679273082794040) (lf 6777679273082794040))) (node (node (lf 48053911) (lf 34136456236) (lf 16792815695920) (lf 48053911)) (node (lf 5658706694147429402) (lf 7472301445513240) (lf 5658706694147429402) (lf 5658706694147429402)) (node (lf 6237280849675981850) (lf 7050091930091566) (lf 6237280849675981850) (lf 6237280849675981850)) (node (lf 17347428929) (lf 16245742151248) (lf 17347428929) (lf 17347428929))) (node (node (lf 10351222040580135) (lf 33317503043) (lf 10351222040580135) (lf 10351222040580135)) (node (lf 17071673) (lf 8456227726056478) (lf 17071673) (lf 17071673)) (node (lf 32407655081) (lf 8953897133076532) (lf 32407655081) (lf 32407655081)) (node (lf 219437) (lf 12938336290830) (lf 219437) (lf 219437))) (node (node (lf 31724755596) (lf 12388848396304) (lf 31724755596) (lf 31724755596)) (node (lf 12502469133) (lf 8740314044999710) (lf 12502469133) (lf 12502469133)) (node (lf 6633810031209914416) (lf 7261750335934528) (lf 6633810031209914416) (lf 6633810031209914416)) (node (lf 212315) (lf 31165797412) (lf 212315) (lf 212315)))) (node (node (node (lf 27829026447) (lf 28494047256) (lf 14705706) (lf 27829026447)) (node (lf 5552520258378024980) (lf 8878301950007320) (lf 5552520258378024980) (lf 5552520258378024980)) (node (lf 8599858840176788) (lf 8738116900775980) (lf 8599858840176788) (lf 8599858840176788)) (node (lf 32302651) (lf 17350626701408) (lf 32302651) (lf 32302651))) (node (node (lf 79387) (lf 47215668) (lf 32779563058) (lf 79387)) (node (lf 16794286645) (lf 8950869717981208) (lf 16794286645) (lf 16794286645)) (node (lf 32817757) (lf 8740316192483374) (lf 32817757) (lf 32817757)) (node (lf 34560926401) (lf 18268312584) (lf 34560926401) (lf 34560926401))) (node (node (lf 14105727525) (lf 7047339124469776) (lf 14105727525) (lf 14105727525)) (node (lf 67207868) (lf 6767927609027614) (lf 67207868) (lf 67207868)) (node (lf 16806894181) (lf 8950049110786102) (lf 16806894181) (lf 16806894181)) (node (lf 198969) (lf 14313536374804) (lf 198969) (lf 198969))) (node (node (lf 14910508559) (lf 16512031159312) (lf 14910508559) (lf 14910508559)) (node (lf 106063) (lf 6767379195386920) (lf 106063) (lf 106063)) (node (lf 17624595026128) (lf 8739906291539008) (lf 17624595026128) (lf 17624595026128)) (node (lf 207209) (lf 31703720996) (lf 207209) (lf 207209))))) (node (node (node (node (lf 10228231) (lf 211325) (lf 17623358165028) (lf 10228231)) (node (lf 8737020457) (lf 8880637338491920) (lf 8737020457) (lf 8737020457)) (node (lf 10892384841) (lf 22573773864) (lf 10892384841) (lf 10892384841)) (node (lf 6705727163172169780) (lf 8458294947518536) (lf 6705727163172169780) (lf 6705727163172169780))) (node (node (lf 19498866824) (lf 33327476766) (lf 17617720998954) (lf 19498866824)) (node (lf 64584887) (lf 7260370577680408) (lf 64584887) (lf 64584887)) (node (lf 108231) (lf 14179322862636) (lf 108231) (lf 108231)) (node (lf 8918858818762940) (lf 55333926) (lf 8918858818762940) (lf 8918858818762940))) (node (node (lf 33311) (lf 49210) (lf 15968447265848) (lf 33311)) (node (lf 17062723127) (lf 6344753068134430) (lf 17062723127) (lf 17062723127)) (node (lf 6345578553394901072) (lf 16516862997556) (lf 6345578553394901072) (lf 6345578553394901072)) (node (lf 214297) (lf 13075507333132) (lf 214297) (lf 214297))) (node (node (lf 10492233332577802) (lf 8736601314180112) (lf 10492233332577802) (lf 10492233332577802)) (node (lf 14112033289) (lf 7050089782607902) (lf 14112033289) (lf 14112033289)) (node (lf 15195741743) (lf 13769684058170) (lf 15195741743) (lf 15195741743)) (node (lf 211273) (lf 13076581082132) (lf 211273) (lf 211273)))) (node (node (node (lf 26887663753) (lf 20438855696) (lf 14705702) (lf 26887663753)) (node (lf 15449483827) (lf 10878093638680) (lf 15449483827) (lf 15449483827)) (node (lf 28105874121) (lf 8950596987555880) (lf 28105874121) (lf 28105874121)) (node (lf 65400503) (lf 8458432923343948) (lf 65400503) (lf 65400503))) (node (node (lf 28635902613) (lf 34135407656) (lf 27938287664) (lf 28635902613)) (node (lf 16257413685) (lf 13214557434904) (lf 16257413685) (lf 16257413685)) (node (lf 23368217) (lf 7471479764576302) (lf 23368217) (lf 23368217)) (node (lf 9024755801373886) (lf 21783600) (lf 9024755801373886) (lf 9024755801373886))) (node (node (lf 25461273) (lf 28507678796) (lf 9023579756747836) (lf 25461273)) (node (lf 25954180767) (lf 7470927861274654) (lf 25954180767) (lf 25954180767)) (node (lf 119401) (lf 14180396604468) (lf 119401) (lf 119401)) (node (lf 197927) (lf 16236615327756) (lf 197927) (lf 197927))) (node (node (lf 14645748269) (lf 7189451003418640) (lf 14645748269) (lf 14645748269)) (node (lf 104011) (lf 14040004859934) (lf 104011) (lf 104011)) (node (lf 15195755057) (lf 28479367226) (lf 15195755057) (lf 15195755057)) (node (lf 211285) (lf 12602404) (lf 211285) (lf 211285)))) (node (node (node (lf 27425579149) (lf 33860679696) (lf 16380765699110) (lf 27425579149)) (node (lf 15717393941) (lf 8948395816800280) (lf 15717393941) (lf 15717393941)) (node (lf 58963) (lf 8954170400372776) (lf 58963) (lf 58963)) (node (lf 34559355625) (lf 17070915895380) (lf 34559355625) (lf 34559355625))) (node (node (lf 14955029) (lf 25815449646) (lf 17617720998960) (lf 14955029)) (node (lf 5660817756472759322) (lf 8879676339552280) (lf 5660817756472759322) (lf 5660817756472759322)) (node (lf 128733) (lf 13217518616622) (lf 128733) (lf 128733)) (node (lf 17346912865) (lf 18263590920) (lf 17346912865) (lf 17346912865))) (node (node (lf 6587436581) (lf 33885845616) (lf 6587436581) (lf 6587436581)) (node (lf 17070641) (lf 6415946446563358) (lf 17070641) (lf 17070641)) (node (lf 32273436840) (lf 24452822070) (lf 32273436840) (lf 32273436840)) (node (lf 201009) (lf 13075775771662) (lf 201009) (lf 201009))) (node (node (lf 6589011471) (lf 8949219376785424) (lf 6589011471) (lf 6589011471)) (node (lf 5984586550283110412) (lf 17063668138014) (lf 5984586550283110412) (lf 5984586550283110412)) (node (lf 34557255405) (lf 8739493974675520) (lf 34557255405) (lf 34557255405)) (node (lf 207763) (lf 13131812) (lf 207763) (lf 207763)))) (node (node (node (lf 14179607584911) (lf 33862776856) (lf 34393318442) (lf 14179607584911)) (node (lf 32798501524) (lf 11977605274648) (lf 32798501524) (lf 32798501524)) (node (lf 45639) (lf 7471616935095340) (lf 45639) (lf 45639)) (node (lf 17346914925) (lf 8953905186140272) (lf 17346914925) (lf 17346914925))) (node (node (lf 81051) (lf 47235124) (lf 16380497262642) (lf 81051)) (node (lf 16793233965) (lf 8880638412233752) (lf 16793233965) (lf 16793233965)) (node (lf 47701) (lf 17065815621678) (lf 47701) (lf 47701)) (node (lf 34559353537) (lf 12937530990600) (lf 34559353537) (lf 34559353537))) (node (node (lf 7663276553) (lf 8454714018508816) (lf 7663276553) (lf 7663276553)) (node (lf 11428729413) (lf 7471615056047134) (lf 11428729413) (lf 11428729413)) (node (lf 16805829165) (lf 7262023871666230) (lf 16805829165) (lf 16805829165)) (node (lf 212283) (lf 19877350420) (lf 212283) (lf 212283))) (node (node (lf 5444222897855679502) (lf 7050087903559696) (lf 5444222897855679502) (lf 5444222897855679502)) (node (lf 14918915599) (lf 8878441536445480) (lf 14918915599) (lf 14918915599)) (node (lf 125557) (lf 8458843629594688) (lf 125557) (lf 125557)) (node (lf 205711) (lf 25517649956) (lf 205711) (lf 205711))))) (node (node (node (node (lf 9808646661) (lf 217469) (lf 12604454) (lf 9808646661)) (node (lf 15183667757) (lf 17474107523088) (lf 15183667757) (lf 15183667757)) (node (lf 15187877449) (lf 7050091124785192) (lf 15187877449) (lf 15187877449)) (node (lf 34021419701) (lf 14595397822536) (lf 34021419701) (lf 34021419701))) (node (node (lf 13381139) (lf 23397948456) (lf 17623895037994) (lf 13381139)) (node (lf 8739122741) (lf 8738114216421400) (lf 8739122741) (lf 8739122741)) (node (lf 102039) (lf 8951422158153772) (lf 102039) (lf 102039)) (node (lf 6886012574028577854) (lf 55338026) (lf 6886012574028577854) (lf 6886012574028577854))) (node (node (lf 25443865) (lf 66649146) (lf 17623358165048) (lf 25443865)) (node (lf 8471211551) (lf 7048440515153950) (lf 8471211551) (lf 8471211551)) (node (lf 58983) (lf 7190830224801844) (lf 58983) (lf 58983)) (node (lf 215325) (lf 18803084300) (lf 215325) (lf 215325))) (node (node (lf 6588487181) (lf 6344751189086224) (lf 6588487181) (lf 6588487181)) (node (lf 5912387943877872648) (lf 8457464676646942) (lf 5912387943877872648) (lf 5912387943877872648)) (node (lf 17074789935) (lf 25795002426) (lf 17074789935) (lf 17074789935)) (node (lf 197963) (lf 17612083848212) (lf 197963) (lf 197963)))) (node (node (node (lf 19668491) (lf 23391656976) (lf 25517649958) (lf 19668491)) (node (lf 10774259140945426) (lf 7258858749180952) (lf 10774259140945426) (lf 10774259140945426)) (node (lf 28105872017) (lf 8458840408369192) (lf 28105872017) (lf 28105872017)) (node (lf 16271600185) (lf 17482160586828) (lf 16271600185) (lf 16271600185))) (node (node (lf 28501422229) (lf 45118508) (lf 32779563056) (lf 28501422229)) (node (lf 16257413673) (lf 20426290200) (lf 16257413673) (lf 16257413673)) (node (lf 56994457) (lf 7190142224722990) (lf 56994457) (lf 56994457)) (node (lf 17347443313) (lf 29979867184) (lf 17347443313) (lf 17347443313))) (node (node (lf 10280715588489253) (lf 28479367235) (lf 8601230118017086) (lf 10280715588489253)) (node (lf 34275683999) (lf 8948671500015646) (lf 34275683999) (lf 34275683999)) (node (lf 16270021193) (lf 16516863017012) (lf 16270021193) (lf 16270021193)) (node (lf 214313) (lf 12938067865612) (lf 214313) (lf 214313))) (node (node (lf 14641547789) (lf 8948669620967440) (lf 14641547789) (lf 14641547789)) (node (lf 105037) (lf 8950870523287582) (lf 105037) (lf 105037)) (node (lf 17343765041) (lf 34124382266) (lf 17343765041) (lf 17343765041)) (node (lf 218453) (lf 31165795364) (lf 218453) (lf 218453)))) (node (node (node (lf 10607664647) (lf 22588444696) (lf 14704682) (lf 10607664647)) (node (lf 15718443557) (lf 11840166320152) (lf 15718443557) (lf 15718443557)) (node (lf 15726848581) (lf 8456229605104684) (lf 15726848581) (lf 15726848581)) (node (lf 17144231350488) (lf 8882982927523924) (lf 17144231350488) (lf 17144231350488))) (node (node (lf 20574972553) (lf 28499814446) (lf 17623358165040) (lf 20574972553)) (node (lf 16794286651) (lf 8739488605966360) (lf 16794286651) (lf 16794286651)) (node (lf 128723) (lf 8950048037044270) (lf 128723) (lf 128723)) (node (lf 17345864257) (lf 15961199495176) (lf 17345864257) (lf 17345864257))) (node (node (lf 7663276583) (lf 34157427836) (lf 7663276583) (lf 7663276583)) (node (lf 33849905) (lf 7260371382986782) (lf 33849905) (lf 33849905)) (node (lf 28628523) (lf 7050093003833398) (lf 28628523) (lf 28628523)) (node (lf 212277) (lf 12938336297998) (lf 212277) (lf 212277))) (node (node (lf 14911036967) (lf 7190138198191120) (lf 14911036967) (lf 14911036967)) (node (lf 31863442061) (lf 8882975679766558) (lf 31863442061) (lf 31863442061)) (node (lf 34557255377) (lf 14044568262720) (lf 34557255377) (lf 34557255377)) (node (lf 217441) (lf 27938283556) (lf 217441) (lf 217441)))) (node (node (node (lf 21242383) (lf 23395327006) (lf 31165804586) (lf 21242383)) (node (lf 8470687283) (lf 7259958260816920) (lf 8470687283) (lf 8470687283)) (node (lf 61011) (lf 8949360573836332) (lf 61011) (lf 61011)) (node (lf 6849983639568037948) (lf 28355613704) (lf 6849983639568037948) (lf 6849983639568037948))) (node (node (lf 9998691924977676) (lf 34138553396) (lf 16380765699122) (lf 9998691924977676)) (node (lf 34007775925) (lf 8881050729097240) (lf 34007775925) (lf 34007775925)) (node (lf 58043085) (lf 8882977827250222) (lf 58043085) (lf 58043085)) (node (lf 17694793523392) (lf 13074970472456) (lf 17694793523392) (lf 17694793523392))) (node (node (lf 5334235587691431944) (lf 5921851526102032) (lf 5334235587691431944) (lf 5334235587691431944)) (node (lf 28507738309) (lf 8878989950086174) (lf 28507738309) (lf 28507738309)) (node (lf 34020383405) (lf 14592981903414) (lf 34020383405) (lf 34020383405)) (node (lf 220475) (lf 12939141600276) (lf 220475) (lf 220475))) (node (node (lf 62480014) (lf 8738937776406544) (lf 62480014) (lf 62480014)) (node (lf 6020685853485730830) (lf 7049266491058216) (lf 6020685853485730830) (lf 6020685853485730830)) (node (lf 16807945813) (lf 16518473629760) (lf 16807945813) (lf 16807945813)) (node (lf 218023) (lf 32779563044) (lf 218023) (lf 218023)))))) (node (node (node (node (node (lf 9082105902926852) (lf 213369) (lf 16243057784868) (lf 9082105902926852)) (node (lf 15179472429) (lf 8458012553416720) (lf 15179472429) (lf 15179472429)) (node (lf 32132402831) (lf 8949222598010920) (lf 32132402831) (lf 32132402831)) (node (lf 16271067733) (lf 8882980243169344) (lf 16271067733) (lf 16271067733))) (node (node (lf 12853769) (lf 26885001246) (lf 15968178829354) (lf 12853769)) (node (lf 5586648824694721558) (lf 8878439388961816) (lf 5586648824694721558) (lf 5586648824694721558)) (node (lf 36375) (lf 17065547166764) (lf 36375) (lf 36375)) (node (lf 34560404157) (lf 28358763540) (lf 34560404157) (lf 34560404157))) (node (node (lf 15277104901262) (lf 32260022326) (lf 17624968783922) (lf 15277104901262)) (node (lf 33873296044) (lf 8742237385056280) (lf 33873296044) (lf 33873296044)) (node (lf 65119) (lf 12531119189044) (lf 65119) (lf 65119)) (node (lf 209815) (lf 9020136803563528) (lf 209815) (lf 209815))) (node (node (lf 60904072) (lf 10877019896848) (lf 60904072) (lf 60904072)) (node (lf 20746823) (lf 14177439085598) (lf 20746823) (lf 20746823)) (node (lf 32274487468) (lf 17066889363510) (lf 32274487468) (lf 32274487468)) (node (lf 217409) (lf 19878928404) (lf 217409) (lf 217409)))) (node (node (node (lf 4758337233296296964) (lf 213375) (lf 13131814) (lf 4758337233296296964)) (node (lf 15183667729) (lf 8953892301238288) (lf 15183667729) (lf 15183667729)) (node (lf 15192072781) (lf 8738940997632040) (lf 15192072781) (lf 15192072781)) (node (lf 17350658468020) (lf 16519547371592) (lf 17350658468020) (lf 17350658468020))) (node (node (lf 22293011) (lf 26887622696) (lf 27938284592) (lf 22293011)) (node (lf 8739122713) (lf 7049401782529048) (lf 8739122713) (lf 8739122713)) (node (lf 23374409) (lf 8742240069410860) (lf 23374409) (lf 23374409)) (node (lf 34560931519) (lf 28371355690) (lf 34560931519) (lf 34560931519))) (node (node (lf 33305) (lf 50380864) (lf 9020281221839932) (lf 33305)) (node (lf 8470158879) (lf 8878027877404702) (lf 8470158879) (lf 8470158879)) (node (lf 28625445) (lf 8879680097648692) (lf 28625445) (lf 28625445)) (node (lf 218399) (lf 13075507336204) (lf 218399) (lf 218399))) (node (node (lf 8199099917) (lf 11564224630800) (lf 8199099917) (lf 8199099917)) (node (lf 31327621769) (lf 7261745772531742) (lf 31327621769) (lf 31327621769)) (node (lf 34154340046) (lf 14183076237370) (lf 34154340046) (lf 34154340046)) (node (lf 215373) (lf 7331288541329428) (lf 215373) (lf 215373)))) (node (node (node (lf 11805197) (lf 27418204176) (lf 34393321510) (lf 11805197)) (node (lf 7664330261) (lf 8877339877325848) (lf 7664330261) (lf 7664330261)) (node (lf 32401363601) (lf 17339889270824) (lf 32401363601) (lf 32401363601)) (node (lf 6777925770117435480) (lf 8881057976854606) (lf 6777925770117435480) (lf 6777925770117435480))) (node (node (lf 14429703) (lf 32257400876) (lf 15968178829360) (lf 14429703)) (node (lf 8202774059) (lf 7050088977301528) (lf 8202774059) (lf 8202774059)) (node (lf 47643) (lf 14179586569262) (lf 47643) (lf 47643)) (node (lf 17347441217) (lf 34393335352) (lf 17347441217) (lf 17347441217))) (node (node (lf 7394315783) (lf 62972000) (lf 7394315783) (lf 7394315783)) (node (lf 17480430476446) (lf 7259959066123294) (lf 17480430476446) (lf 17480430476446)) (node (lf 6489131342348980264) (lf 8882978632556596) (lf 6489131342348980264) (lf 6489131342348980264)) (node (lf 208171) (lf 9023160997433356) (lf 208171) (lf 208171))) (node (node (lf 61962413) (lf 8456225847008272) (lf 61962413) (lf 61962413)) (node (lf 14649955853) (lf 8951007962242078) (lf 14649955853) (lf 14649955853)) (node (lf 17343750705) (lf 17488066179130) (lf 17343750705) (lf 17343750705)) (node (lf 217431) (lf 25248683044) (lf 217431) (lf 217431)))) (node (node (node (lf 23529857679) (lf 39875608) (lf 31703719978) (lf 23529857679)) (node (lf 15717386773) (lf 11840176281624) (lf 15717386773) (lf 15717386773)) (node (lf 8600134121530564) (lf 7471479496140844) (lf 8600134121530564) (lf 8600134121530564)) (node (lf 32831083) (lf 17074673999968) (lf 32831083) (lf 32831083))) (node (node (lf 14863981684872) (lf 33868544046) (lf 27938287666) (lf 14863981684872)) (node (lf 16793237037) (lf 8458288505067544) (lf 16793237037) (lf 16793237037)) (node (lf 8811378329097370) (lf 8880641365023790) (lf 8811378329097370) (lf 8811378329097370)) (node (lf 34560932545) (lf 13074970463240) (lf 34560932545) (lf 34560932545))) (node (node (lf 14103629321) (lf 6414020422152208) (lf 14103629321) (lf 14103629321)) (node (lf 34410429628) (lf 8878852511131678) (lf 34410429628) (lf 34410429628)) (node (lf 121453) (lf 8457467897872438) (lf 121453) (lf 121453)) (node (lf 214327) (lf 19877349396) (lf 214327) (lf 214327))) (node (node (lf 14914706987) (lf 8949356815739920) (lf 14914706987) (lf 14914706987)) (node (lf 8318658068976780) (lf 8737566608087080) (lf 8318658068976780) (lf 8318658068976780)) (node (lf 17624595028200) (lf 7473268886903872) (lf 17624595028200) (lf 17624595028200)) (node (lf 207203) (lf 14705700) (lf 207203) (lf 207203))))) (node (node (node (node (lf 18094597) (lf 219513) (lf 16243326221348) (lf 18094597)) (node (lf 8737021457) (lf 8458287431325712) (lf 8737021457) (lf 8737021457)) (node (lf 8389164252630158) (lf 8949360036965416) (lf 8389164252630158) (lf 8389164252630158)) (node (lf 16807930421) (lf 8954173621598272) (lf 16807930421) (lf 16807930421))) (node (node (lf 28089589389) (lf 41467934) (lf 17617452562474) (lf 28089589389)) (node (lf 5588619561984085014) (lf 6767789364766744) (lf 5588619561984085014) (lf 5588619561984085014)) (node (lf 111303) (lf 8739491290320940) (lf 111303) (lf 111303)) (node (lf 9024618900871356) (lf 58482724) (lf 9024618900871356) (lf 9024618900871356))) (node (node (lf 7824008685366414) (lf 53516346) (lf 16380497262648) (lf 7824008685366414)) (node (lf 8740697647) (lf 8953893374980120) (lf 8740697647) (lf 8740697647)) (node (lf 114335) (lf 8949361647578164) (lf 114335) (lf 114335)) (node (lf 214291) (lf 18803607564) (lf 214291) (lf 214291))) (node (node (lf 7931189803) (lf 7258857675439120) (lf 7931189803) (lf 7931189803)) (node (lf 102985) (lf 17063668118558) (lf 102985) (lf 102985)) (node (lf 15195754031) (lf 8883528656810038) (lf 15195754031) (lf 15195754031)) (node (lf 200005) (lf 17612083847188) (lf 200005) (lf 200005)))) (node (node (node (lf 27022144137) (lf 221567) (lf 27938283558) (lf 27022144137)) (node (lf 5480322201191731216) (lf 6132958833949720) (lf 5480322201191731216) (lf 5480322201191731216)) (node (lf 13040390673) (lf 7472853348814888) (lf 13040390673) (lf 13040390673)) (node (lf 33353319) (lf 8742243827507272) (lf 33353319) (lf 33353319))) (node (node (lf 13904389) (lf 32256352296) (lf 34393318448) (lf 13904389)) (node (lf 16255315481) (lf 8738251655375896) (lf 16255315481) (lf 16255315481)) (node (lf 31769177) (lf 6415948594047022) (lf 31769177) (lf 31769177)) (node (lf 9024756340350174) (lf 31999188010) (lf 9024756340350174) (lf 9024756340350174))) (node (node (lf 49729) (lf 34141699136) (lf 8599305704218684) (lf 49729)) (node (lf 25954184879) (lf 6415396690745374) (lf 25954184879) (lf 25954184879)) (node (lf 29150759) (lf 8458017385254964) (lf 29150759) (lf 29150759)) (node (lf 204069) (lf 18805186572) (lf 204069) (lf 204069))) (node (node (lf 6588484109) (lf 8948394743058448) (lf 6588484109) (lf 6588484109)) (node (lf 8177644761352328) (lf 8739489411272734) (lf 8177644761352328) (lf 8177644761352328)) (node (lf 34154060974) (lf 27405621306) (lf 34154060974) (lf 34154060974)) (node (lf 213327) (lf 9020688169994260) (lf 213327) (lf 213327)))) (node (node (node (lf 27560059533) (lf 19352552976) (lf 16380497262630) (lf 27560059533)) (node (lf 15719492147) (lf 11565288411160) (lf 15719492147) (lf 15719492147)) (node (lf 16520779501712) (lf 8953345766645800) (lf 16520779501712) (lf 16520779501712)) (node (lf 6777925770114281528) (lf 17344989544526) (lf 6777925770114281528) (lf 6777925770114281528))) (node (node (lf 24469123223) (lf 24204830766) (lf 17617452562480) (lf 24469123223)) (node (lf 5660817894048293930) (lf 13214565826584) (lf 5660817894048293930) (lf 5660817894048293930)) (node (lf 114397) (lf 7190829419495470) (lf 114397) (lf 114397)) (node (lf 17346916977) (lf 17620136928848) (lf 17346916977) (lf 17346916977))) (node (node (lf 10351220965264902) (lf 66123872) (lf 10351220965264902) (lf 10351220965264902)) (node (lf 17071665) (lf 8737702704864286) (lf 17071665) (lf 17071665)) (node (lf 33481396905) (lf 8954172010985524) (lf 33481396905) (lf 33481396905)) (node (lf 210223) (lf 19073616910) (lf 210223) (lf 210223))) (node (node (lf 89647) (lf 12388858357776) (lf 89647) (lf 89647)) (node (lf 14649952781) (lf 8881051534403614) (lf 14649952781) (lf 14649952781)) (node (lf 6633810031208865840) (lf 7472856570040384) (lf 6633810031208865840) (lf 6633810031208865840)) (node (lf 215387) (lf 31703716900) (lf 215387) (lf 215387)))) (node (node (node (lf 23395377295) (lf 39895064) (lf 25248687146) (lf 23395377295)) (node (lf 32932981397) (lf 8948670694709272) (lf 32932981397) (lf 32932981397)) (node (lf 8600133718083732) (lf 8949223134881836) (lf 8600133718083732) (lf 8600133718083732)) (node (lf 32298555) (lf 17488066179168) (lf 32298555) (lf 32298555))) (node (node (lf 15899) (lf 25817022516) (lf 34393321522) (lf 15899)) (node (lf 17070637) (lf 14176638508056) (lf 17070637) (lf 17070637)) (node (lf 49757) (lf 8881053681887278) (lf 49757) (lf 49757)) (node (lf 34560406257) (lf 12937530987528) (lf 34560406257) (lf 34560406257))) (node (node (lf 7661177353) (lf 7188076613873680) (lf 7661177353) (lf 7661177353)) (node (lf 35395) (lf 7049402587835422) (lf 35395) (lf 35395)) (node (lf 16806894157) (lf 7191380249055286) (lf 16806894157) (lf 16806894157)) (node (lf 201017) (lf 16237689063444) (lf 201017) (lf 201017))) (node (node (lf 5442533085787212814) (lf 17061789070352) (lf 5442533085787212814) (lf 5442533085787212814)) (node (lf 14919441995) (lf 7259960408300584) (lf 14919441995) (lf 14919441995)) (node (lf 17624594501840) (lf 8880643780942912) (lf 17624594501840) (lf 17624594501840)) (node (lf 209257) (lf 32779559972) (lf 209257) (lf 209257))))) (node (node (node (node (lf 10231303) (lf 212349) (lf 16799258171428) (lf 10231303)) (node (lf 6588486161) (lf 16512031178768) (lf 6588486161) (lf 6588486161)) (node (lf 13040393805) (lf 16515252384808) (lf 13040393805) (lf 13040393805)) (node (lf 34022484693) (lf 7473269960645704) (lf 34022484693) (lf 34022484693))) (node (node (lf 27955371148) (lf 33864349726) (lf 16245742149674) (lf 27955371148)) (node (lf 33067462294) (lf 7471476811786264) (lf 33067462294) (lf 33067462294)) (node (lf 126675) (lf 8458428628376620) (lf 126675) (lf 126675)) (node (lf 9024618093459644) (lf 28369254438) (lf 9024618093459644) (lf 9024618093459644))) (node (node (lf 49695) (lf 62971962) (lf 16243326221368) (lf 49695)) (node (lf 17062723119) (lf 6415121812836382) (lf 17062723119) (lf 17062723119)) (node (lf 52837) (lf 17341499864116) (lf 52837) (lf 52837)) (node (lf 218393) (lf 16236615321612) (lf 218393) (lf 218393))) (node (node (lf 88621) (lf 8877338803584016) (lf 88621) (lf 88621)) (node (lf 14114132489) (lf 7190827272011806) (lf 14114132489) (lf 14114132489)) (node (lf 17074804303) (lf 14044563013690) (lf 17074804303) (lf 17074804303)) (node (lf 213321) (lf 14313536381972) (lf 213321) (lf 213321)))) (node (node (node (lf 13766483845257) (lf 21244165136) (lf 25248687142) (lf 13766483845257)) (node (lf 7933290003) (lf 6766277536267288) (lf 7933290003) (lf 7933290003)) (node (lf 32401366733) (lf 14041347037224) (lf 32401366733) (lf 32401366733)) (node (lf 66973367) (lf 16520084242508) (lf 66973367) (lf 66973367))) (node (node (lf 47263893) (lf 23398997036) (lf 31165804592) (lf 47263893)) (node (lf 7664325145) (lf 13764315345944) (lf 7664325145) (lf 7664325145)) (node (lf 31765017) (lf 12392884889646) (lf 31765017) (lf 31765017)) (node (lf 8989227831901374) (lf 24929328) (lf 8989227831901374) (lf 8989227831901374))) (node (node (lf 25461265) (lf 53526604) (lf 9023992073611324) (lf 25461265)) (node (lf 34276212399) (lf 11840981587998) (lf 34276212399) (lf 34276212399)) (node (lf 16270021223) (lf 14592713467956) (lf 16270021223) (lf 16270021223)) (node (lf 200999) (lf 17611010105356) (lf 200999) (lf 200999))) (node (node (lf 14642600461) (lf 11839102539792) (lf 14642600461) (lf 14642600461)) (node (lf 20748875) (lf 8458289310373918) (lf 20748875) (lf 20748875)) (node (lf 17343766097) (lf 32241664058) (lf 17343766097) (lf 17343766097)) (node (lf 212309) (lf 14699556) (lf 212309) (lf 212309)))) (node (node (node (lf 27425579149) (lf 34129116176) (lf 17620136927270) (lf 27425579149)) (node (lf 8202250789) (lf 6133920906631192) (lf 8202250789) (lf 8202250789)) (node (lf 42515) (lf 11980289629228) (lf 42515) (lf 42515)) (node (lf 33484559065) (lf 17345794850900) (lf 33484559065) (lf 33484559065))) (node (node (lf 7656974857) (lf 26889195566) (lf 15969252575280) (lf 7656974857)) (node (lf 96829) (lf 8950045084254232) (lf 96829) (lf 96829)) (node (lf 113307) (lf 8457466824130606) (lf 113307) (lf 113307)) (node (lf 17346912833) (lf 18266212360) (lf 17346912833) (lf 17346912833))) (node (node (lf 7661178405) (lf 34154282096) (lf 7661178405) (lf 7661178405)) (node (lf 33849917) (lf 12390727444510) (lf 33849917) (lf 33849917)) (node (lf 33347178664) (lf 17066889344054) (lf 33347178664) (lf 33347178664)) (node (lf 203057) (lf 17611278537742) (lf 203057) (lf 203057))) (node (node (lf 14911036971) (lf 12526287350800) (lf 14911036971) (lf 14911036971)) (node (lf 31863445133) (lf 17338547093534) (lf 31863445133) (lf 31863445133)) (node (lf 32409246417) (lf 8880231464079424) (lf 32409246417) (lf 32409246417)) (node (lf 211297) (lf 14704676) (lf 211297) (lf 211297)))) (node (node (node (lf 27694546063) (lf 34131213336) (lf 25248690218) (lf 27694546063)) (node (lf 64055956) (lf 6767377047903256) (lf 64055956) (lf 64055956)) (node (lf 61017) (lf 12530055408684) (lf 61017) (lf 61017)) (node (lf 6849983639570143324) (lf 8954180064049264) (lf 6849983639570143324) (lf 6849983639570143324))) (node (node (lf 10765) (lf 32259498036) (lf 16792815695922) (lf 10765)) (node (lf 32799285) (lf 8951007156935704) (lf 32799285) (lf 32799285)) (node (lf 32815693) (lf 17340694577198) (lf 32815693) (lf 32815693)) (node (lf 17695063011568) (lf 13074970468360) (lf 17695063011568) (lf 17695063011568))) (node (node (lf 14107828777) (lf 8736188997316624) (lf 14107828777) (lf 14107828777)) (node (lf 5840188786643076100) (lf 12528176360478) (lf 5840188786643076100) (lf 5840188786643076100)) (node (lf 6561611630829422636) (lf 14043226085430) (lf 6561611630829422636) (lf 6561611630829422636)) (node (lf 215355) (lf 19876828180) (lf 215355) (lf 215355))) (node (node (lf 32128196239) (lf 7190825392963600) (lf 32128196239) (lf 32128196239)) (node (lf 6020685853485732934) (lf 8948810281147432) (lf 6020685853485732934) (lf 6020685853485732934)) (node (lf 16808995443) (lf 8740318608402496) (lf 16808995443) (lf 16808995443)) (node (lf 211313) (lf 27938287652) (lf 211313) (lf 211313))))) (node (node (node (node (lf 9808650761) (lf 219517) (lf 14701606) (lf 9808650761)) (node (lf 15179471377) (lf 8742236311314448) (lf 15179471377) (lf 15179471377)) (node (lf 15192072783) (lf 7190828614189096) (lf 15192072783) (lf 15192072783)) (node (lf 33888004820) (lf 8458844703336520) (lf 33888004820) (lf 33888004820))) (node (node (lf 13383187) (lf 24203257896) (lf 17624968783914) (lf 13383187)) (node (lf 7664855593) (lf 8878851705825304) (lf 7664855593) (lf 7664855593)) (node (lf 126615) (lf 16515789275180) (lf 126615) (lf 126615)) (node (lf 6886012574026480702) (lf 55341098) (lf 6886012574026480702) (lf 6886012574026480702))) (node (node (lf 17055249) (lf 26893914176) (lf 17623895038008) (lf 17055249)) (node (lf 17062196791) (lf 7189178004557854) (lf 17062196791) (lf 17062196791)) (node (lf 12463115993663554) (lf 7261198969503796) (lf 12463115993663554) (lf 12463115993663554)) (node (lf 218397) (lf 18803086348) (lf 218397) (lf 218397))) (node (node (lf 14642600491) (lf 6415119933788176) (lf 14642600491) (lf 14642600491)) (node (lf 5912387943877871624) (lf 8738939655454750) (lf 5912387943877871624) (lf 5912387943877871624)) (node (lf 34288819919) (lf 16518473613370) (lf 34288819919) (lf 34288819919)) (node (lf 203083) (lf 14313536385044) (lf 203083) (lf 203083)))) (node (node (node (lf 19682827) (lf 24196966416) (lf 27938287654) (lf 19682827)) (node (lf 10774259677816338) (lf 7469964983286808) (lf 10774259677816338) (lf 10774259677816338)) (node (lf 32401366673) (lf 8881052876580904) (lf 32401366673) (lf 32401366673)) (node (lf 17345866345) (lf 8953350598484044) (lf 17345866345) (lf 17345866345))) (node (node (lf 77335) (lf 25814925356) (lf 34393321520) (lf 77335)) (node (lf 16255308313) (lf 16513104901144) (lf 16255308313) (lf 16255308313)) (node (lf 65385161) (lf 7260510969424942) (lf 65385161) (lf 65385161)) (node (lf 17347443297) (lf 25523158064) (lf 17347443297) (lf 17347443297))) (node (node (lf 10280714513697284) (lf 32267886676) (lf 9023580025183294) (lf 10280714513697284)) (node (lf 34275679903) (lf 6345165384997918) (lf 34275679903) (lf 34275679903)) (node (lf 16270021161) (lf 17066620928052) (lf 16270021161) (lf 16270021161)) (node (lf 216361) (lf 16236615331852) (lf 216361) (lf 216361))) (node (node (lf 14645746189) (lf 6415532250651664) (lf 14645746189) (lf 14645746189)) (node (lf 10891859525) (lf 7473264323501086) (lf 10891859525) (lf 10891859525)) (node (lf 15195218481) (lf 17074673999930) (lf 15195218481) (lf 15195218481)) (node (lf 221525) (lf 34393312292) (lf 221525) (lf 221525)))) (node (node (node (lf 6316367371) (lf 23125317656) (lf 25248686122) (lf 6316367371)) (node (lf 15718443541) (lf 7048714587756568) (lf 15718443541) (lf 15718443541)) (node (lf 6128983214411523140) (lf 8737704583912492) (lf 6128983214411523140) (lf 6128983214411523140)) (node (lf 17625670865112) (lf 8953351672225876) (lf 17625670865112) (lf 17625670865112))) (node (node (lf 29165431433) (lf 45662254) (lf 16799258171440) (lf 29165431433)) (node (lf 8202775085) (lf 8880226095370264) (lf 8202775085) (lf 8202775085)) (node (lf 108187) (lf 13767274434606) (lf 108187) (lf 108187)) (node (lf 17345856065) (lf 18264640520) (lf 17345856065) (lf 17345856065))) (node (node (lf 6587436553) (lf 5569595485728784) (lf 6587436553) (lf 6587436553)) (node (lf 5769115597764849712) (lf 7471477617092638) (lf 5769115597764849712) (lf 5769115597764849712)) (node (lf 29152843) (lf 7190830493237302) (lf 29152843) (lf 29152843)) (node (lf 214325) (lf 12938336301070) (lf 214325) (lf 214325))) (node (node (lf 14911036943) (lf 7260506942893072) (lf 14911036943) (lf 14911036943)) (node (lf 31867640461) (lf 8953344424468510) (lf 31867640461) (lf 31867640461)) (node (lf 34557254377) (lf 8458293873776704) (lf 34557254377) (lf 34557254377)) (node (lf 218465) (lf 31165800484) (lf 218465) (lf 218465)))) (node (node (node (lf 4463113) (lf 24200636446) (lf 31703724074) (lf 4463113)) (node (lf 7664854567) (lf 7471064494922776) (lf 7664854567) (lf 7664854567)) (node (lf 42519) (lf 13766999700524) (lf 42519) (lf 42519)) (node (lf 6849877879488034876) (lf 28356662284) (lf 6849877879488034876) (lf 6849877879488034876))) (node (node (lf 81439) (lf 47739958) (lf 17618526308402) (lf 81439)) (node (lf 34007775917) (lf 16513104920600) (lf 34007775917) (lf 34007775917)) (node (lf 66435797) (lf 8953346571952174) (lf 66435797) (lf 66435797)) (node (lf 201987) (lf 15961199505416) (lf 201987) (lf 201987))) (node (node (lf 5335924988247821348) (lf 6062589015505936) (lf 5335924988247821348) (lf 5335924988247821348)) (node (lf 53579973) (lf 8949358694788126) (lf 53579973) (lf 53579973)) (node (lf 32408705709) (lf 8740317266225206) (lf 32408705709) (lf 32408705709)) (node (lf 209815) (lf 14313536377876) (lf 209815) (lf 209815))) (node (node (lf 31993716366) (lf 8879675265810448) (lf 31993716366) (lf 31993716366)) (node (lf 6020685853350202382) (lf 12392079583272) (lf 6020685853350202382) (lf 6020685853350202382)) (node (lf 15733664309) (lf 17068231540800) (lf 15733664309) (lf 15733664309)) (node (lf 210291) (lf 34393321508) (lf 210291) (lf 210291)))))))
set_option maxRecDepth 524288 in
private def part0 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x942cd0a1f56507060851d940c93e07264ff285871625064fb00d8cba29a873d8cec6e62b387d53decc1e8ce4f7301588c3064a2b51eac94e22989f62b786ea93e88c23de8f723f0901640f8f4e33e81f61ea64fb27d81f207b8cfa1ea903e3d5cfc23d5633b22989f617ba33993de48240f633b33d81668ce632f8cb873193cc55a3168c958f4cc5635d8cca27d85ee302a44233d502f4038c8d3dbcc5635d8cca2548c06325900e40c8f6e40ba3d193bc16a909649f20da49d93ae2be1af64e72168b9d938c28a81564df8c286bd936c9ae2728d293ccd0163cc4e433c58e41935c19201581c5919cce219fa465934d17e933c25e46264cb0a2a051931cc9e40290474128a0e4118d39930cc6a30c8cb592fc466851631b3358a0e18f8c6234e4eeb8c68ee992eccd618fa3cd92dcc3232c64b32868b3e3578d6624d8c6e1a080d620763a3287871621ea3a192bc55a92acc5a32748d725e88d539aca1e19e8e69929ca1e2cf80d23578936207629f28780da8a764a322988c1646ca7e2a19919927c70e1ce63bb25da3b9926cdc6925cc6632d64931ba8731381c00e3ea8e05235cc3a235648f015888e04c648b229814623163ab1c5a3a9921c05602c8135920cfc23de4f5b4128f594dcc446110937191eca0e315a47991fc6529135dbf0109dbd91ecb262e78d428d68fed919ca1a91964773b18f018eec8b28ee647323c88ee147646f22989520598c1627a88c5233c8b22334e8322c8e8191ac25e91464673728b423594ff73fe8ff5918c92624f8cb5917ca1a3718c6635863bb30ba3b9916cdde2f56457104a05b0a2a059914c24e53348d722c89fe235644f0a2851d912d0563a8cffa3a8644722c88d5910cc9614ac52a40b643f9058c9590ecde61b2452b40c900d149c52624f852990dce3e3f0903d90cccd2302a42f1718cf590acdda1b363df31ba3dd909c196908c97a07263df2868dce8f7641f2298c06231639720180e98dbc0b68e5499f26b899e8db641b015a2b5905e2ae403641337986d9903cc568c8640b079a401901ccd2900c5168ffc5a28fececa8fdd0323ba63f3332a3493b1d04a3b163ef8d690098fac70e3e0d04a3e089153c4cf163c463e74158f673fe8f658f8caf622287cd8f7cce2358629331685468a463db17e86d98f5c9528f4c9f62298c0633d81f2231447f144851e04e847d8f3c46607548d705a88d58f2c96629e8c9d8deca0e196a3798f1c95a2168a298f0c0d28a8481f21f881d8efcc6a32d62f78bd90451f2c8a62528a2a23088261b987c98eec9fe23563b7035a2a18ecc67614b63af1319fe13b3d0163b34e2b4058e298c2e30a41163ab2cf88118e9ca1a19c8d6227282118e8c0d2205639f22c89fa235639b22c88d5233c6f6233639702081298e4c8b22334fbf3f08fbd8e3ca1a19f8b4235a638b33485ba33d638719c86cd8e0c466878637f26181c98decb2634f637715085158dcca1e198a36f06682118dac9868c44ed73c58ed58d9c97e2a48cbd8d8e31a3db635f3eba35b41290458d5ca922f763532808af634962ff178a2fd8d3ca0e318862a34e634b2838c621958d398d1cc6218aa3218d0c7161d8633f40c902d8ced0368c988c58cdcf7233d901640d633311984d58cbcf6e40c8f2d8cac9868c563274058f718c8ca0e3328d828bf8d3a8c7d02e8c6d032413631706481c98aae2aa40b631306581c9393cfc23934e3740c8e358c3cfbe3f0901d8c2d04a3c06307065a30331b852d8bfcd828beccca33d62f74128e318bccc668bbcc368bac97632d4e87009827d3a0c9fa1bd88d139acc6e3584e2f3f08e2d320cd162c54c2326181cd2b0cc823084a372b083d201d832928cc02e0f18a320a78a2e28d827a3a0a2e928cce6a39b90224098e523a1827a28ca2eb01d83c60ca62e725f8a9e32e4e833a08e513c9cfaa3c962e31eb87be27362df25c89418b6c8ca05d4cc32e98aa932cccb22488cc1001c29e001832911dc4fe11d4ea739a90223a98451082c20a03762d71ee87053add0223ad62d3354868534bc9c21f34d1f34789aa34b50033fa90013f8d02239a4fd33f88af1383ca3e3838fd1115c4568b3ce6a4088ea58b2d0263a14fcb3548df53a0d0223a049a724985351f5c7d626987c93c8d0063c84e5b4018e59380ce023f28a3d8b1caf28b0ce824088fe177bc3862c44e474128e45778c02a296829d5f3d7ce2a0991d773d89a6258c0661e5dbf7739dbe77583b27785dcf77b9dce0e99dc177bc3c20e89ded8afd0124058f09592d64a58e975e29f97593cdcffa3cd564b8af964a29e96458afca822a197b51d9ca168a7475b1d9891e1d662bb26081cd8adc98207462b33eca2af40c8f6d8aad0323ec62a71db87a18a8ca161c5877621a88158a7c716207629b26181d1075c1e217085a1070c1d624981c12bbcaba2bb629714e861a8a4c466145628f11985b2135628b25b855e325454f8a2854e6b48542692628b569955e14e9539153c5661539a19) (ReplayFast.packedGroup 6 0x6e48d8a6dd5e4b35d8da26de434f0d39e4a9c1a0be0dc9e3d792c3320d7835a79267070d08346798434f9c19fb2786834e7e067079c19e160d99f8d844c3320d8835a844670b0d0834a86467070ce8336789597365c865a19196d565cd68219299719c0e6fa18f86565a166ff29e8fcd9bec64e18d86525c955f325795f19bdcafa0e366f303581319bbcc62557651f1c3a51d9bae3ee327635f350a35e28a66e73619b6d57cc95225b95f19b8cb4e0fe66df27488c58ccc5be8cc66db252895625395b157dd5f62589ca9905e41623166d79af9a9a3649a899b4c4664f066cf36d97bd3a1c3323a166930d0835a83563af9a4a6ce8eba1f19b3c49e129a0199a4e0369a4a26d9b2caf69b1cafa02a66c331890474118a299afe6be36d8d8a6a466bf69e8d866a166bb2878a1a1a366b73158c5a4f366b31baa4a19abe4f68be66ab302a50f332a50e34e66a73ef8a299a8cc969a7e30e28a669b3158c5a55966973158c5a6c56693125a20d3b5ced64174ec39208ec19a3c63e8a4668b171a33157ecc1630295f99a1e3ee8c66683910a43199fc182145c46618f8c6292ea3fa14562cb8b28ea98b0c05e065a2b52bccaf28b0832999ecb4235a6677332864a778a31e34e4d672d08d6599ccc6a98f50474118fad99bce3e3bd666b96887f9999cc06325666319786c9997cb263504b1f2af8b1e3e5665b3328f79995ccd61918d39994c86e2f5664f3e2a289992c86e2065913214885e644664735f9955990c6e61f1663f37aa36598ecb3e2046637307a42d894c6ea8946633191a56998bcc563256497375a49590bccd290b662b2a78cbd532e62a532896264c662b255894a53366270599f553d4c9e28a98f5222f660f9058c8d1cecf323d1873a05fa60d988c18a8fc8c623d19051987c5a2986cefa41066172bd86fd984c546325660f00d81d1982c87a981c716204660306581d197fc9921e965fb01781c197dc05607065f32cf8d5d97bc76e3bf65eb2bd888a2f765e7261a50297765e31c39025977c986976ca9632f65d7014831994ac9d225288461baa529974ca9632c65cf2a1a4ad972c0d204c657b95e8d293f4ca3e3f465c72ad8efd970cdd23198cbd96fc05207065bb3718ce296dcc6635765b3051803607065af01481d1382cc62948400f382800d96aca9a0c664cb105a4c9969c93e07465a33d98fb9967c192074659b20b9025956caf622086f6956659719e8211964e43e231658f93d8ced962c93e0846587279815a30788c5960c19a95fcc6e19e852d95ec9c21f4657731b867a35b65732a786fd95bcd9e332a55f315a55d922cbea922656b2c98d3d959ccca34d65632448c95957cb2234d655b02887d5955c99234d6553413a33e778654f25b85768f4654b3328c5634d65473358c563628d3992ac55e92a65431c5881594fc70e1fc650b23386f694262b38ac88bd94ec05a25f8a9e94465378f987ed3d4cf523dd65333b1a29191ec9d2305a47994bc67e917652b928a2ae3ec8a298cbc9e21baa32e928636f1fca36e1e96527315a5233328d39947cf464148d4592ccbea2b38cfd929cb2a1fe647f2748da2301a47b28aa2b223163ab3388d65381ce063e562ff3358d398a3cc6e3585de327d8cd21748cf5412d04a323537329e873d412c90a1cc50333388d5d409c76e1fb502329a8319405c6fe8e450132648cf9401c7762054fff2c986523504ffb2c887ed3faccca8de4fe731a8cb91f2ca061f24fdf929a4b13f3cd8691e4fc7318a47d3f0c53a8a34fab21da3a93e9c42a4dc481f285881d3a1ca563a14fa327da2fd3c5c2ce77846ef1b786ed1bcc6de1bc47f328287f1231c8a623148bf22988bd28aca0628a4d3b2838d39080ca120804d3f2838d3d34dca0e34d4d472838d451ffca0a1ff47fb28287f91fbca0a1fb47f728287f53becf163be4f8f3f08f8d3d0cfc23d04e3f3f08e3d37fd00637f4f1f4098f1d395d0263954f9f4098fe53d4cffa3d44e973fe8e9539fcffa39f4f474058f45050d0160504e7b4058e793e2d0164044ebf4058ebd3e1d0323e14f4b40c8f493aed0323ae4be74128be53bfd04a3e24ee74128ee53a7d04a3a74e0b3bf8e093e6cefe3f74f3f3ea8f3d386cfaa3864e133ea8e113b8cfea3b84a3f4088a3d1dcd0221dc4be73ff8be528fcfc628f4f973f38a3d266cfa62664f933e789993e3cfa22664f8b3e589993e1cf9a26649173e389153d1cf8a2454f433e489153cecf8624547733ce87713cfcf421dc4e1f3cf8771382cf461dc41433878141003ce0a0034dff37f800d946ca5a0a863c7281a3c5233c97227e88cd945c1920844d432838d418a2cc5a8a264d7260a4d5237c8b223748d322c88d1236c8b223648172858815206ca1620648132858811208ca162084d6f2868d6d357ca1a3574d672868d65086ca1e086420f287820d084ca1e0844d632868d6135aca1a35a645f338a45d8f7c6668f7421f287821d944c71621e8761085ca1e085650f8fb8c95)) (q (ReplayFast.packedGroup 6 0x167cd828d3459b16789961664cf333c898a340647f257a47da54c252516668708b92fd751cd721b65d2725ba68692a5d1f1c087c1746dd1e7499d460d69d19749c336749694f75e966da52c25259b694708b9d7b08894cd74dccaa2ab5d1f75e9d1e0d09d35a50c2424b5693f08b9739a4ecd865e9574708b9745a4dc25a4af68cfa3398a9a4cdcce739a92f35f9ce9749c332749692b08a97b1a49c24e0979481a48d9463669959a47c4de32d691b0258c7f2598c7da45cbb20c2691373b8d9a734690f094948da42c22e58169075eba9030889605a3fc74e01968fb08b971da3dc65e1b168efa3b9735a3cc22208b959da24cd22a248d29a3bc25251b68b3a2c9745a3ac64a6a868e72b383910cacaba0ca68e309495a9a37d9fe35f8d7a67968db094945da35cd7667a68d366a8d7e66e68cfa338d7e35d9889a33d8a2362988d2b1cac62b2a71a33f68cb6228d7e62968c718586c5a30c95a6e768bf09782564c868bb195863e5c068b75cf822e6ff68b318e9b49a2bc0820e468ab0969735a29cdc23658dae73868a300a82a1a27cdbe3699ce1a26c63e192962da25c1b201168932be8df5a23d63661182424d1688b0889311a21c7224fa688358d822e611687f3629cd1073cc360735843611984220b983da1ecf9a39d68770949455a1cc22e58c62cb01d83aa8b28451a1bc01a09d686b29f841a156a16da19c98632f451308b9671143c512244850d63cd8f2156994d09fc332004827d8b3c01a09f62cb8b28329116c02e29683b6116a2ce0a76863150a67d9d0c66a9d0685f0d58cfd873cb3a34f5fd71c388361fc5f3f3158d8634d5c5f257895a7175edb7b69f3e7fb84a28735c6b04680a570ddc3670a883671a5f2f12d848e7ea5edb7b69f2e12d9fd57b6c48a1239ed9708c84e7085c2720c883a7095c2320f885a7085c3720b884670d685b25d89fe30ba391949cd76949474b1d28701073c98605aa39e07388d9a15c95a20d8a2998cc95a2768a29663ccd698c597f65fa31a663685306686620864c9b3168a8632665a320f8b2223a8d3623b890a28aa5a21fb48eb415905a3d98fbe1fb88ea28a684f256885a411684b7989fb20dea19111dcbe211d41cf31a819632e81cea11c74a1bf684329f8a7a618683f0a2865281e683b0949465a0dc252524683309494858ccddfe832e3325ea5dff08b9dd30949489770c5426c35dbb7709ff27de82c676e5dc377082ae0b79dd1770ddfe0aca08176bcff63ee5dab27f8a021c157fb28080b131fc84631f42f36008a7a5fe42cf0b382da0b082f276a42cf0b382e60ad9dc10b3c2ce76b5f9b7e6a10e80283328635f9b83283360d69f99832dfbe0d0a0c9829d8ee09494b5646c6360a2a0a55f3d13664697ce653682f641a82b09494b9a09c95e213a819a08c2b60b09fb1a07d34e09294a1a06cdb69a8681708b9711a04c3467eb680f857a17e1229fc9a02e142859859282e6807096937d9dec31e9de602f7e8a02e0cf9fc5a00c27215c9ffd9ffe7fe9d2e74a55667ff09682524b3602384aa1aa0cca0219fec40e830669f9a78c9d9fdd39e08996c19fcc22e9fbc25a4c367eb4f582265c542cf0b39f699dec4027e0615309c84027da60e75b2a77a5bd5fdb69f9b721199b0d7e1df86839a1520cc9fd9839c33e0d29fa97e1e0e682d83627e167e709494e59f8d18a9f7c25242f67db62d825252b67d74e2824a54067d309693619f3cdce1b567cb09c853e7f367c39f0a7ca7f784be7b367cb12e84b67cd67c38769f221339fcd787e7c2787833279667c708b96759f0c3460ce9fa9790de4282d835e7e167bf9ce80d22d566ef27c809607e669b34ca69a9bb67bb5608c0a5615a976a58d7e6a662ff315a2fd9edc9d628a67b3275884e28a67af2fa88cd9ead6ca31696a99e9c16e9e8cc428e6679f26487ed9e6c21a271893a208679705ba3999e4c09e0e54e8325c8e818e1cdda8e165372ce870e1dba53635167679d9851d9e3ccd233d4f5321d8b3e2f64f4f016813131fc6ea1c389d23d4a2a63d38f4a3cc8fb21cc8c7e28a4f2f1c3a32e1cc8f2e3d281ee8a9678b33590451d7c92624e875d9e1c3627e4678316fa1e59a3e31a3b5a68d9dfcd7e587677b119971d9ddc88e04d677307985c6334a73d9c8c63a062a7220798ed239382019dbcc9614a8d018ccc2225804ec32318ec28cc676b09294319d9c3ba3516763580825a4bb675f11996ed9c4e46e05985c2119a7119d6d56211995853f6ca8e0128e123f6675792e8eea8c6675320188959d3c76e1fd674b09282524f0674750b8d8650e4ffb212876e1c38ff99d0c0ce08547ab21287a99cfc46618ea3fe9c859e37248b2a678673b19a80ce086673724889268e9673319c8d619cbc66a08663eb282a3e99caccd22b78cf99c9c0da0856723062863a8a4671f36889da9a0671b3e3903d9c5c6360c7a1299c4cec213561c3870835e80d4e173968e159c3caea33e6683302a6819c1cc0a3019a6d792de4a) (ReplayFast.packedGroup 6 0x62864e91357f768d97f69739a11ad2cc0a984500721c9005ad1c0b604b5c3f29e8a866125b6709495696d5c54615c98196d3db4e21688366d95b4f6d3883e6d55c2f70b885a20d9c8570bdc3e20f9c2dad0c666a896b3f3e28c8dacec05204d66433efa48228a88be209a641324c5723246b372119b9dacce5268d8a41dacbe2aaa156b2b19986d5929c70e9296b271738cf986cc88686c6b2309c9fe5ac7d03eac6cfbe8f16667254a665ac5c88e1d565cf259a5cdac4c88a04d6b0f30f84edac2c7021f16b0701483058e2cc068e26b03222812dabfcf8e3bd633b8ce8cf1a74c77621c87cd3e9cade55c443b3e9a9d210e93510a1ce520a16afb0168135abdc08204b65e320aa5e1abcc146907c9e69074c932a18c91abbc83a2e76aeb93a8c91ab9c4221af6ae30278135ab7c97aa2e66a3276895e9a8656323ca56138ecebe38e6adb2238bddaacc8f2aac4f772128f751d6c6e61d66abb15caab9a3ac656a3a6ad729f8a7a60e69e31baa9e1ab4daba1569839ab3dace15698493ddc9e21ba8a7a3dd69e325489e222f6707a78a7066a06acb2b38bd5ab1dcb22359a85ab0c4426216abf15e85526064f772598f753f7cdca3f7676f316a76da73c71621ea9cd8aec05e8ae69e3120a7063059cad924e9e2323504b212a4913ddc8be3dda2ae3cd900e4126abb29f8c91aadcf321cc6ab33e2a561aabc3328064c9731685523256aab0168aa1a3cc76ea3c69f727ba9f5aa9eaa667984465f86aa710484226216aa33018cf5aa7d7e21019135a7fccd227ba9fdaa6c40285f476721e8765aa5ca7a2128b9daa4c76e3d68efeaa3c8f64096a8b04d880604a6a87987a42d646d13e46791da64691d5aa0caa20c26a7f1569a15964c9529646a7b6c5864e67c69ef1c2a9eda9de7726be667b19ba679a9cc0569dd4f933d18f91a9bcae62e86a6b21ea6f1a99c05a0c56a632aca2299bacc56a708a7e9ba6a5fa97864a18e9b15a97db7a1959aa9349cdce3496a5b248892614c6a571b686c61998deda94cb6229f82f11d0c7421bf641f254a41da93ea4e550855e6876a4f15d85465594cef3328ced8a3c6668a36a4b3168c566075b1b3169b19a91ccd23329835a86ea1a54c85725286a4331b8d69a8fccd23329b7933bccee9496a3b54c85c655e6a37254896670e6a331db882e2ce88ea35060af0a2a0ada8bc82e9ed65ab016a5a9a8acdda1b66a2737686d5a88cace0e56a1fa87864a1969991a87db7a19099f19aacc569aa6a1b15d857e5ff664f9939035a85c87e2066a133e2a28a2fa84e9a83e11e835835a7e94d273388d25a82cb4603588198b7ca161c5a2dd8fcd02a8d6a3f1a81c95e2758c168ac65f3376a5f1a7fe9f6173831ea7f6a031919045a7dccd2a7d49a724889a5a7fe61a16969fb192a2fd90ac66690a69f7173a70d6c6cc566c666a7211a6a5a7cc6720348215a7bc0b62086613316a6118acc8461baa2b228a540f211940da7ac66e9f369e70c785a5a78cace2fa8d29a77c52a32469db29e8a7e4d269d71768c0a33d674f2caa74da74cfa610d913510ec44610e913597fc98a97f69ab3028ade33c65037f0997283361bf3168c566b6613784d8c0a3019a4184dda4e3059bf10c4caa20c4602f275a3c51ace02e1ac83620cca1351ace1be0d2a0d11aac92294046a7065a9aa074469f1a786a61aca19d1a7e17e1aaa2251a5c6961a9869a1aca1811a5c69685986aa88446971a7869685869cf1c18755a72d04e8fd85a1a3cc8a62788f85328c16a96f4c9332488ee32868bb065a5ad76ec95276e673f0658535950c0d621ea5419acc19a19d821909bc9e29ac424709b823e09192e509bd48209b92bd326c55a326445b0b08459968cd92968672b27ba7299c2c1e69cf647b257a4798cbc94e8cb670308aa8f192ac62aa2e5c377089c35709c83e7094fff17d86d111dc49211d42d73188ffd09fc2d609f59730cca70957dd5f257d4feb65c8d329c04be735e8fe922bc96e92a414322b814122ac8aa2f94f3f1b88f3d1dcc6e21dc4e1f1b88e1da71cd8ea7169b717ea9b58d3c9d28d3459f332859d965c19a9656587255a5853eaca1a3ea69c73358622a70cc5634e69bf8f1885a3ee8ff62e862df22ca2dd90fcc0690f88bd1fbc8361c387ed910cc56910a2f97f5c76e7f569bb16ea729a6dcde2a6ccc3234769af37a86d9a6ac92214c69a70148aa9a68e6a640f633725289e63018da28cd88c533bd04e8cf8ceda67d04e8cfa2f9a66c5f61b6699718586d5a64cc66375a865a63cdd6a62c66e1b55dbb3019db9a61c98692541bb06e8941a60e7c27d1848a7b8591b29f9919a5fcc5a151a827275a8251d7c75e8ad697b17f86d9a5de17283f836282e61730cc834a85c697339081f9a5bc0562608755234c976234696b199a305a59c97e98a696330c8986926695f88784fe827695b2b8831ea55c40e833658f374a5b58d3c94a28a5dbb279a58e2314d037efa16e12ba18d0b3c2ce76e48cb2328701))) (q (q (ReplayFast.packedGroup 6 0x328e1a3a2428329082813a3c2ae0a0400739d8e8e0016d03360ac39921c75e921672719aa7259f3c6729f36cff3eba35a6636cfb0c7840e82f666f99b81f9b3dc0660706cf3b3c92e6095959db3cc25a09792d5a50db9e0979c397cedf3a12d84a28775f3b7d2848a7ce66d34f5a6d24e74247091946ea50959d4e3d38e110844a66b538f4e384464e16c2bb0aacf23658dc27376cf37338d9a73a6cefb389c123629bf9b38cd8e36e8dbe7356c2bb0a9bfdadac4660a2a06dac5e9723df58976258db636898999c8c22e5e658976258daa628451706285158ebd7c635f97c158bc22e58b475f8eb8056ada83061c18056260a2b61d7893aac58aa58ebc0560c1ace29c881c223086a605aace6b3aa3ae17f822e44090f244b9106316855a9c76ceb08b90fd8ebc38e2be8c4208b90f244b82ce3688bbe8eb6ce708b9129b34cda2b346723b38a48e02d80564a581c223086a605a911e48291ea9c89229b38c0560c1ace24568aa60b36ce301588c201583062a982ce08b90f1b37c9f227d9c759a7c95e9a76cdb3688c0a316a6a1a6acd9e17b8c0aa6a6cd73e2abb1b34cc0a9a85b0b3688d9e6c26ccf36d97b9b32c68e1b56cc708b96f5aa7ea9e104842a62d6cc33688d763679cd58e9cc563169a1d646d1ea8e9acbe47c86729ef9919b2ec25a9ce907d646c92206481d2b2e91eeb2a81929ce80522a999199efc672a89630f2578a7a8f1a30e32363a7064a3a6376867208489ca35b91ea9efacb9b2fc1923758c668e96cbb096907db2dc40280e6cb3156acaf0a284028146a5309693a96a7c8b205d5a5f3628da26a742f3a9482f22a19a5db2ac6621496ca7277a84d911c1e6062863a08043733388dca39a43670dc8365888c97a91161db62d822e59544af8889fde87b84ae8766223b29a016122a221b29c4861259ff99e0c4669e06ca3119853e81a6c9f14f828a119a0691fecf5a8d687f9b10c6621b343eb0a283e9a12c0de2065ed32618cb5234cc4a2348c417a1c02e0ed829d798dfae7fc82c27db437f7b484aa7fe43730df83720d6835e7a143730df9e6a0dca8490dfc3760de836279843670d9ac42786837ea126c430daac410d9dfc278b83668036c9b318851da6cc602a6c6c9728289d697b6c9327f8ce23465f637d8a24212da035b23c62e9975a13316855a68447e323d87e23e147fb1fe87f6242a555b22c93a08363e72d1abfd1ffcd428f987fdb21c1920866b3f3198dd2977671f257a71d924ca7a9244cef276895e3158d9e949904633b90522dcab3db20d9b636a99ad6b3dada3649acdb1fd202b1ec196b1dcc6a14c6c538a8886a0fb8535b08ec2236cac51b1cc9da36aab259d3c8329d369bb36ba9b9326c9663264d6719b8d659b7c94a9b76bef252abeda8dc95ea8d426f253826db1bc11a019473b25987391f2c9d21f24ac72ae8ac5405c9fe4056c6b0149165b19c052456684f364a84da06c95ea06653720aa5352c7c6e22c76623283a621a6ec9eea6e667b3198dd699e6c6330b88cdb17c9763788c2e8ef6c5b4fe8dc250f6c57b158d9a3709445b15d40236493f5b07ec1e588456715985426b56c537058d9a73c6c4f2c6abfdb12e3c65636c472a0a9bdb10c36e7896c3f0cf8cf9b0eccca33e6c372d2abfdb0cca960c26c2f7058daa7026c2b7068d927026c27b099c1e36a9c11b09cd9235f9c0db08dc1a35f9c156a4d43e36a94496a3da8e6a78daa6a45a8f3648d7e6a36c1f3648d7e5844fc71558fc5af3d61e364960da4bebce36aa92daf3dce63649cf1ae3ebceae39ba5af3c85aaf34d673768d65b06cae233e6c1725da39db04ca4a3814f972fe8c1a3e56c0f37a86c9304cc1238153731ba9371b02c9da90c6c07260a4fd3f5cb3e3f553ebb0193ea2199ba52e4ca7a2e46c07217885a4fd6c03276a2f9affc0d6afec872afdc7762064d2b2c08d29984cc169846bf38aa8cf9afbc9d222f6b273348ae2ac9664b1dd886e1f34fd71dda649204c7b61eb88113c7cf1e3f56a6f10faa6dafac31eaf9c40e8356be32b8843e2e86bdf3018c8d21ac77621aa605af6c7763ea663b21fa639ad9c716ad963e3280a3e1af5c27210c9fbdae3c85aae36bd329ea9bdae4eb92413660f98388c5af3c83e6e66bcb05d81c13ddcc163dd6bc703583fd3f3c41a3f36bc3179a6edaefca8615c8c9da8cc9d6a8c641725789d2305a416aae6bbb335a4c5aedc5ca45f6bb329fa4adaebcbeaa096bab17281f9ae9cce2372a351ae8c1562316b9f02081353f7cce23f76b9b016ab69ae5c85a2139b95ae4e3f61696b8f20d9bd5ae2c84666643e73a883e5ae1c14606d6b830468389adfe4ea8f26b7b316a3c9969c9229696b770658531939ca7a9396b73027812d931cc569316b6f280809e2c0a9d104dc12a04d80b620987f1abac44629faae9adac886ab86b670358b462076b632bf8399ad7cc4223369abaae900e8cfa9a9ad6c5728f46b571c3882a1cd6b53065a419ad3c22a913c22e4935a13) (ReplayFast.packedGroup 6 0x65499466528d7a64f8d725328cb22a4a5d2918a92245f8e2e01b990538bcd72b7d917d01bd4ce645896a44d804263b855618f8e2e19aa73a01b9df938bd136155818262d8fc63b48e2eae184ed532dd7a65189f608e994a33294cea48917e6548d722faa946092966e4db86d61b6861619a866216b990618498b663b81e230d84de31894ca64caba20558f6a3b9a35a169ad8e35183d264a83ae0349e9175edd7a45fa45275e917e08e8d9aa1263bb05ba3b975ee94a13d823a75ea7deb826953194863e62b694b829a94ab77adcea546df719886d5a52edde63badce59b671308b965d933cc16151a71108ed18a08ea4cea52917db77c22e462423b08e9195a52e7ceb885d7b35ca3d943dc5fa904423b75e8ce6b8190f6b7d8da2b77823a45f8d729cdc6721b550f775e8db245f8c66b818d7243d8cbe9cd9dbf08ba94943ddd7a36c917e36a8c66b81ae1a35c90beb8d918e45b90f68d98a9619c918201a9dbe44d6e3708b9d79b76e73632f5d7bb8194ceb768d721b5867259bae0675e6e3382082da8146e07b819189b8bc94e2316e2b0b19dc9b89c2264db6e07b898ce6b816e2736c917eb2fae2308b90f5b87c14697d6e1b4628daa36c917eb6f918db85e0567ad83c682f6e1380ea056163a04db83e6163466e0b99198d14ddc25a4dd6487223a485962c672359a38e272a5898ffe3fe1436e0746291923689195b80c21a085893e272a731b79ede64646dff3bbadfb3b3850d981c8769816df753394da36894d5b7cc22e6506def25ca795b7ac24a4db6383186a381902c466902664765294ce63ba862641595b051a689654d952656994a35d9945656cda23629959654d9429919951b79d18a3629199b78c2525356ddf36c8da66506923a488db23609949b76c24e45f684b09a94dd08ec23a59d40cb12480c903ae84a03a6dd766b99e636f8db236699f667ea5ba67f6dd35fa97da36c97e11d0c7b21d04bf725ea3912a2ca5a2a248ab014a29911acc5a2fd846a22a639b2fa89768e66dcf198adcb35c86d5b71cdea1b568e7a398cf9ae7c24a54c657796589ca95d66b3033a6b18a9c70e1dbab9e8a96dc30148129b6fc66ea8968aba2aa34d9b0ccd69b06dbb318adb10bec28a0be6db73b3a471943cc06315a50d9c3c9f617ca70db6ce8562ce8fae3d6a35a955e5561fb6daf191a9e5b6ac97630da495b69c9eaae86c1730dac151d8ca9e1d86da32ce8d4590de43607e672f064a72db67cc368886d9b191ad97413a3f6a796d9325fa4fdaeec9d620babb9b63c6462ce8cd6351657b2808b0295e476325f8761b62c8062d66d873618d8a62168973648d7a623687b03fa8952a2c29ea1e8a89b60cd8e3158d41b5fc9fa1bd87c135be26a84783ca828421f19f80da35b89c2272882224e821d964cc16964640f2798c069036d7b5138d7e50c6d774fc8d7e5006d73017a2b5b5bc34e0e2917db0bec2e3688db67036d6b3058576964694ba529459b58c466150a1c5b57c5faaaccde21b669d7b58ad5d94cc192083498f3348c0a176856a1198c5aaac898ea75a68240a88f294c6ab331685a2900aab23bb56f35b1971a11996f110ec43a45fad6a612843e4d16d6b10b84324fd6d67b5896c9b57ed5e5b36d63b5897c23079799b58cc0a305979db57cc065af6d5b0d59f81b55e1367059bee3079a49b54c1960648681b53c7b677b592f2c98b3a64b600f222874165ce00e844997282f600f7eca00e0cf9f8db52c0d2a1464f73019de293da41db51c08e99b6d43889a01a0aba0a1b4fc2264e26d3b01788c10b1c2de0b19f71b4dcd7a67b44c71319fcd127c49e12b5fd3b4d849212e9fd1b4ddfe6129a1c5b4cd696088950198ac98698a62cf293837a8b350273d6a35a409890a34d6d2f3648c568c36d2b31a852db06c9f617cac19b49cde292d6d2305da369b47e31e9ca6d1b19185ce3baa655b45c5f61b16d1319a86c59edc95a211a9f68aae2aa9ed6d0f19886c59cfcc6a9cf6d0b19786d5b3bc192b38c1768df69cb119a9ca8c66c972fa8ace13a8146a2b81f9a79c1e2172a9e5173ccd2173a9e5b0accd217481e21686c2785f86c2859656b332a569aeecb3a1db88ea87369b32be8ddea6c6bb739aaa87272a595a2fcbea13b671f316a71d987ccd29878cf5171ccd211985c6aa168ab1fe8fad9a8e1f2806848a889630b8c2a319805ccca35e8d357f7c19a0845f53191abb97c9c82e9edac963eb5ee316dabb535acc6635a48df237a39a1ee89721bf5ecfb099bfa7018d7a7005313b0aace2b3b8db63619c05132cafe1f544c313084ca67a8da666a44cb36c8da266c44c368099ee36f99b512acda29a8449b126822a089822e4fc449ba2fa8aa4c4449712684c27c984c61259f35126dece126a01612a9fd1126c49a1329fdd7b3dece7b5849e7b85f271309f261299f51130c4ce13084a287b6d0758296063a2cd765804e1b3688d8a5884a3728d8d8a368945128dd43a35d9435032cbe211e407701d8a36)) (q (ReplayFast.packedGroup 6 0x2b3a7913cae99ab0698b5278c4ea19a867267c84ea19a999244e866266199ee46c8d72a18a3da65b491720a870e22989e21ba8f3a3e089163d28f2a3d9990146cc4ea19a999244e84ea198866a18591b266199ee914ad5e65b51b3335913a13a866219a861666199ea67b8c628c6a452157896e414996e9318f8a17e8a6a1b68de6679a3ca29f99bea9997e144ec4ea44e866a54044eb44e866a19c861646c84ea52b825253a95125388d7eab254af13a91b2281913a19a8672185825253a951254394e233589de078a4ba170aaca3bd8d923628e3e541950a90485fe8ee806e53f88a60598f8e07ea6ee1da80828f894f513ad1b244e866a19c861613a86c217e94f217d825227685ae53a951252b8cd235f8e0a078904e8fda33e46bc5a633e833e0d29fc913ad1ae44e866a53c91b244e866a19c86162769d4609494ea5448cd2382904e38da3f68cf81e21749de21698cfa2fa8ace13a814607e80820d5839652b54f3094950d525d4963628da268254976818d7e68051afaac913a19aa41246ba03e44e866a19c949646c86da35c913a19a86162578c5a277825253a9506335a84e41194f2209883e016a5ca53e51af904aab246b5497094951146bd1b244e866a19c861680f949662b8d8a46b603f0949509525c25252558af257855a09494ea5449506335a6e946cd13a198866a9f951af3688db668290f667f513b62b91b2064a41a44e866219a867218591d246891a646b8c62335894e27a98be411a84e35f91c643d91cd63ccd7694358af44e866219a867247491a2469919e63c91ca25498ad63cd13a636c8b6b3b58af62ba31a8fba61144ec66a46e8192198866a25ea5ae072816a46891a644ea64646751b73bba32623151b362f819219aa41a46c91ae20d91b546cc826064a41a198866a19c8616034820e07689c6205881a2478b1a96b81ca05191d246891a646b91be3188cd621189de35191b204b904e020809e38dabaa08e58bf19a91bd62ecafe2f558b3a18996d62bcd8a46f518f03383f1460c28a81e516f033866a0fc423b9f8913601b81929ce918e08e8dea460916e0a29f7e466c2d2819518344d806e823828a45b423b46381929ce913601ba41a45b828a466823a4648a86460519b156919108ec23a80fa08e8148bb20eba085463d8ae064a73a44d806e463a41a2ac97ce46698ba62d98be62c89da2168c5a635c55a9a7519b44d828a13da08263c841a818518f62b8192b2fa73a466a952064a41a3188cca462918e46089daa1358af064a73a44d806e465a7ce466ab86a5498ae378a41a63698d62aa9c5e2a098feab298c5717e20288e84fe82c58db2aaad2562bd13601b84f663688d690697ce62b993e62e990a65398f27179f5162be952318806e62b8cd68c690523e2ab56650aca66476b57a8da4ad62bd90662b990e63f885a3f358dba54806ead598da257855a6358a7eaeca4c64028cd68d682d662b58d701b98d6ab29909636c06e643aaca6366c1706488a9ae1eb86465a4d2466806eb05a952b21825252eaaca43d94b1b21e95246590f6ad56c174658de638b6ba309494b1ae1d1969348de646681928f6a73a45ca95201baaca45e6b5701b9906634aacb0788cd6170a9c9a90cde6b7d666b2caa8561c3a669a2ac83e2c8a8a9a8cc63e914694b2a58bdd914cc62914a319a48c652a8c684b4158f66978679f29ea4c59dbcc2e348671b1c3883a2c8a79e7cf65db05489eab5a616f0aba16d916cc6a97664533b5a37706084668dd629b05a88d985ac67e83ec0ceb21607f05aac151d8c9361d8605f064805e8a6600f9c6a7297fbc192084820e0338685651c952301a76d640eb5600da2a5637cc62194a535630c19a31aa3b1227c67aa90423b83ea16e0e8a08101bcd7208e806e462889e817898681f9ed29188c6a7fb990263798fa934a5ae44d853e77e828a630a73a65459037fba05e01b8d7281fa46232c898696ba41a2aaa16a817806e35ca07e7b48c6a32c89869189fee4628d9a45fa5ae44da41a65186d6185a452640a85a985a00e916917645e8b1a7dd590363a9902991c53e119aca27f382aa850645335c806e817a07e918a37e22788b605d616b22791717fbdfee41d608b0969095644c25a41d5367644936a211936581aca9281a607f651a05e30b8bea227806e08e919a461917205da32a01b918a81781669b78f6a3b9822e598a4bab1e965d81ac986a19893632c875230b8705817c23ab795fef0969189227dfee934474f1d3889d7fbcd728f699457ddcc62335a4ba3ba8d457a4ee2659b5dfb8229f6e129a069651d9464625de7279ae2d76ccb1aab25d7b75ea16a81f82aa7fb5d7b75e9fba0ae9f7575ec2ae0b4a05d651d946465595308b9679651c23a35f9199536c25a4de54cb3ae84d501bc06e75e823a09494c93f1c1823f154cb5378d7e5364ed37799dc60aa9db138bc66a1b5406f75e823a533a92201b98d2088966e38ba64501bd4ce01b822259b406f08e9d7a) (ReplayFast.packedGroup 6 0x74c410322c874a1c09cfa1c7802a040404f3998f9a3988e120ab88b21419d520ec9d561d2870273e871e004802a06c804d141c8b21ec87050ecc8b28b59d5a2968b722a3871e1c042830ab88b20a08e8e09e80260069d4e73fa2d6756836274c42830ab88b20ec40030ab88b279a800239b8e560a083b32958a4e7539d5a8b59cfea1b835e74c42830008e723b88e6e3959e6a75285060ab88b23a38022742869a16081a205c400379a9d4a14182ae22c83b23ad8e52000a51a0a89d5628b8e8e0098012753874a73e40030ab88b2000802a3a3828273e8a56755874a7535e6b1229d390ecdd4a14182ae79a83b20a65e6b75285060ab8a3a74e847a00282960ecc3b274c5e532ef9e2f7859e2e79aa0627f05e2f786a062b565e1b78f834a7865e17785835e0db833a7e75e1770a9e2e0cc9e5170ac33e0d89e1546cc85e2199c2912ccc7646c84ae3628d7670044af46c8d9a3638d82736449f1279fd212b449f12784b1040c1020126ca3b28841e11399e5b28d38a108942db23ec86567824a4fc6c87093acf13cacf2ab219fae0ce9f89b21c35e0d1a0b9a78e35a952498f301a9e101dc3d201d4903369898d1f8c9021f84cef3328ced8c3cdb68c353732129371905cdb69056aeb36eaae990fc9e690f67c327da7c1957cd869575f7718f9f75962cdda9626c0b19cae01b00cda2b02671f151a71d875cd96b2349d7275a1d5af7c956b69654b35da549af4c9deb376bbf107840a45f46a71a98179990c94a99053732549371983c9529836aeb15eaae9aa4ca0aaa4643f254a43d405c97a4056a6f259abbd215c856a9b6bab36dabd1ad8c09ead868eb35fac0198dc9e698d463318ca8e976bcb9e76ba34dae7cb7a33f6b8759f822e65b6953220a35737aa35585bc22e6a160cf17e91f9818c37a0d1a0cd7dbc24a7db5fbf7ef942e09295fd7efdfbe09692e97efc266a545f7b584825273454f353c99ed7dbc25250d5e63094936d4b2de624e782524b25e63096ab9d0bbccaa0b2c2ee85b9e620ae82ca7ef42ef0bbae320b482e281842ef7db9f6a0bb9f7985bc2aa0ada16dad5cc62a136acb092825250652df572825a4b76a03533a98309692c1a54c25250b69274d7934e35f9359a3bd7925eb8c065ea573f5d09732301973d9c0e702a49a8ed95acdae18ba569087cb4a087689f261a59da04c94a3de671b3d890529c667e72ce862e35063473eb8a29409c5e28d148eb275876e23a902634d8fae23b8a29968c9d61db8cca96867e32c88c6234d65572c8a5559f0c5e2b40679335f87f99bae31e33e66ab315a531984ca6a93165cb064a739954ccd618f904594cc95e3358d8aa80650f0c7a49d92cc672945649f0a2acb58e3e10a831835a7e551c3b6191c18e2e38e8e26453301902d8e3c52a999600f3348a0a1dba00d8bdc0ce94c44cb222809e13262b325ea59d88cc82a1db870e978a2321fc629b156a28b301a66614a9de188cc3da0ef83d280e6203055a4f540bccf68cf902d875c94a8ac60db17ea9ad7c8cdd69cd5c1f15084667c8437f707a7c212484a60df60b311786d582ac66e1b259036409fb67e4833a78a608782a84fe88c607b019a59d131c68e1b144b312b84b21319fd112cc4ae12c9fd180fcdea9774d6b3758d697fedfce85083328365e67174a729797c54a11186bd791ccd62c88d3d78ecc66374a38d788cc36788457f15f84328585e2325ea299707e7c2a60848e1289ff96f8cd7e9d549b326e89b22505a07256a49d640d9020d783468305903799833279358bf096944562cc22e5f158af096944d53fdbe22ca99b952bc25a50051b346cac2273751c36278db662451b3a279c1e3689c05164e0fe164a1d546bcbea139513b2538a7aaf74f2b7979e220cc9e453c5c1fa8bda5253accd769aa4e7735da526301a551389c16a908445f11798bd33accb29748bcf2a48065278c25a4b1445f096866a1179079245de3a79782ae78644eb32ca4b22f3445f198866a19c861613a913a278998666499f23ca845e67a98b26648e7637a8c622838cd6060a99a1b68cea3c58e264138d462c68eb232c8bda30d888e21f888a67499be67299c225589153acc1822a58a925f899be155804225a81b605181563ac84ed3c5c1e227d85ae62d8e368fda33e1698cfe2faa5d25f8855613b814607e833aa044ceb62d8c626648cd62b38cea2ba99c22228bde2f58a922c699be351896a413a2aeb6986b23accc366744e7737a8cd6914a31a65b904e8fda33ea6686da62d85ae27d81e246b445f3ca867219a84ea67c9992335913a198998606091c2278861625b855e35da9c2931a6aa413905265ba3f68cf8f8a38a8ece8a2ac9a3008bee29689f617481e233e85a62b38aba3838e763ac8f1606d814611786c2a84445f29a855e2d880f21a4aada1b699beb09a5ce1174f2b19a84ea67984ea19a9992198998619c99f22788d7a8c6904e8cf913a185a45265b8cd63ca86c227d85d2b06a72a33e98b66708f3b)))) (q (q (q (ReplayFast.packedGroup 6 0x18282961a685d20a089ca2b08466b58a1c615195a52b0e702965954a0949ac922ecac226a8ce20ee814625e8b7218282961a6828222e849aa2d8b8aad39735309c38e45f4b8b30285d208b8da2b00a71e0ec90365b680823e2a8ba58d8c92aae972aa9c973922ec5d2272a5969458d4e355867e22e9256368a71e35b997522edaca66a846622e4ac32dc8ce218282961a685d20a089ca331ad563138b8a965a516353a1ee89b8ac21198da26b24b8ba2dab4e5cc9736059a3352dcc2824774ac369284666b44a8f367a4311a6c2821a69219299c25255f4a6308897151a6c69a48a493309293d524ac2264f5469b0a5869a299825229885ee27d89ca3318c0a368893233da4b224a4a6308b8a61299c22e0949106b2f90cd298c9ca560a4b25c7469b272869a546a4b25ab822e6894a3b08b922926deb1e5c149a3088957924cc5ee27d89ca3318c0a094895e33d822e40d946a3e2a596ad2954524ae96a40d8f8aa3e895ead2891b08b96d513ad02a13a489f0658c6e14c480737586d516ec5429a240073838005159e5969c043af2caa1f90a8c466151a1c90a5c9ca159880692c8566201819227282960a882823389b46170860a20185ba2279ad6119a1ea246867e0eb99b5246c8060a68565201c806338929d22ee1ea0ebe1460eba0dd228c25a4cb4807338871f08b912d159c71e09485661c78ce21e6c2225eb45671c782a20a08ce21e6860a6d185c23389b46272a5966b58566045479b0a885ba1c7825233889ca331867235a9b7673685c207885761e6a742965821253c9b1205f86361ecc466316a4011e6cce27db471f16e82a20a08ce2272958656a879a523867235a960658687b2558871e3b2825a08492f205fa7428a48636543471f33895861e6948e58189ca331a3f61c7a3cd1eccce21e6aa86523479b338a9091d1c22e523471f18d950e9d0870709692f1176ec7a48445bb35585ba35286d516ec5ba355828233889ca56a85da9459741176c282338822e70045bb0948d4a355828233886d6700454f0278b09141c0d2b0242a333889ca14182a25b3a51654f82526a04507338828269386725b382a3338822e6a0428333882820a8825e6a042a3272870615382a2353a5150a8cce21a4860a0a085e216e82a21538506097996e6899a1619f861a893450736b8db23699a7a65b9e3a69f42a31c185ba0a085e23388692182871e14189ca94585da0a88d4e35b471f3698db236b828216e87061788ce21a4860a69e9a1669fab3e5ff828a104a0551c1c282093825e54c469b0949a25176c61e1899a0d16ec9ca965854f0a08507097822a5b044b30e284770d3806d0add0ba2a590e10a0cce21a4860a0a082b611d8506272a5961768cc609784b2153a516355867e67a9b726c39fda14ea3ce87a81aeb7f454f1a4854e871824e560846655744b31768da615a8696353a22511dc2823388692182850607f847612c4507097822a11d971512cc24e272a596176825e0959aaa55e93d614ea516b05867e60a999212bc28a81d44770a085da338869218289ca11ea596093825e11da382945955911dc25e1768d4e11d89ca9658466482447b097911d11de1f21aea1450eec97a9e843b327d81e290d9de10b0c2525bb42b71858ce21a4860a1a5429b272a5150a0c2820a642a33558d4a893429b338825e08a97ad0a0c282338825e6dd428309789ca9658ce2175869218282821199b110a0c9ca9658ce20a09b110a5cd4e08442833388cc614e861a8f3a1e23bb8d5619f8ece87a850e67b81af0f2a0dd04fcee63c0413b14e85ba045c466871410305ea62503fccd2078aafe169404f0b0804d032c30a0b29135000c002745404f2969e85012ca420ad8a5a2a34047049839100bcbc22aa40030009d3d002c4b212bac226ff400374a9e6a0ab88b20a08e6238480022958a4e2948a427539d5a7589d568b5874a73f9cfa006802a03f804a011871e06b88ca742400300084fe74e40030329cfe0a0804e75380263988e123948eb63f880020ab810200b800a73e802aa2882962979d5e0459d060ed9d31045dcfa753811674c9cfa26f830604ea3962018bb62d6a596043933d04edcfa753892a2469d521d587260449349045c0f2047804a1c99d51002c02e74c800a0ed81160469d05002c29a0a58a3a002847a74e411724b89320ed83ba7419d5e039880614c9d52045908100bc39e0a68296297802e75783ee741410324b893214c830a45040cb0a0804e75380263988e5e4008e523ad8fe200082ae07d8f2675080ca758810207b9d09040c4de6a740cb750861673d88a224b893214c9d3a13f80ca2f8847604e800a04f82a20a58a5e299839e0408a6275788ba3d08ef61698cd22b09d661b0a2d1040c6f21e2879a30a8c263348c7a3228f91013ce62384804e73f88b204083b273e87461c043b300682ae00aa879040c04e73f801a0ab9d5273f8e663e68e6238489b622c89a20409d5629683b21c7ab0a1be43b32a38b8a) (ReplayFast.packedGroup 6 0x2768a068ca814645185d20789142455863e8c68c62229894a413905a4118e368aba33e3e18fbe07e8cfa1da87860208ace1f29151619d816451916a4509be244f585b4509732605895e61698669c7913d619d8125fc9836617c5468f4585ba919146a9291420648e26368985a2608f72072814693da089616d85a3019155616c5d22578da22769de240b902a40fa35a3efa4828c68a2a6209a4a61a58175cc997645698164518192b2f86720869162646a71e4505817b2f916245181923898cd2174981607281468cd9155605c1923898ce6b2f989627d867208689826179de2616903e3168fbe605a3c6483585f33998963019dce617a3c63eca33eb1cad1644d585b1748cd225789f6778902e096903e3efa48228a985a61e9866692c722afb585b8c3a9da20f80d261659779ef973342e90f158dc16623155f73be8f7d57ce3f6b0a547f17da0a942ec22e45650031738ae23b9902a33f4fe321e8b553e6c1e21714ccf034812d099ccce9718cf9098c45e945424796c937108dc48a124a03508cc24608d826209982325cd4263091826208d4f4313981793c9cf263d09f920d59e293d0c37a0d29e4d3c9de8a80783468484ee33b88f26856848a7f14f2712e84927ea4ee385e9fae129a14109ac4121af4237091a88a09a82364c84a4b292801e1bb47cf28087cd399ce6666a99e636e99e93b2cdae67b4e8f37091bd39cc9762504e6f0828941399ce6666b8dbe67d4e6736d8dc266c4e6325f8755397ec8236c8dc267e4e5357d95f225289565804b8b36a8b891a6c38e65c806d0a5c296a6381ad026c09a0ad809a06b8296272869a094822e42ca742385c25a41a469b02690de054869a06b809a05b829619b852638544eb08890dd0a5c1ae0a582c319985250a5c09a0a582b70b090c50a5c09a05b82b60a5869a13a90de0548e17707920913ac1e227d8cc626a825213a90e243090ca4368daa18da71e171a39a43944eb0948c1e059a8129b78daa3da95064838ee613a4e1308896ed2ddcb765204d4f18d96952dec25208897a5234c23a82942b706b8dda9cd82b513ac6368f342c309491e90adc8d2026869a0a582b60b084ea088825244744eb13a9482522a71e51944eb8cc822e9dc95590b0c09a35242b70b081ae234809a1a6829625d8d4a99e85d207884ea08882b513ae67a3198dda32f8a962de91010adc2b697042c306b88d2376809a0a5869a17481e227d8cc605e8d4e99e8d4a38482c251f946651782b6059846618da3ce7ca8ee635584e90b0c15270782c1384c22299e85d207882b63768ce23128cb10adcb6233182b643090ca383c53e35bc46631e4d4f3388c4e0df8d4b431822243f4c6f0888b7708b82264b948d3ad081ad159c24a4c8409b23480990eec25a4ca409b0a5869a06b89ca92c809a0ee856608b8b769c78c6e44a4c7b18d828a8ff4c6f37689ca92c8c6699ea5de2ded0f2b2790f92ddc22e272a4b244048d306bab4202643bb47a81ae02689aa272a4b21a6829633888d205181662dd83baad08d492ddcdda319a67a97784da46fac9e45648d306b89ca92c911e02681ae0a5869a1748cc6234a70a18ea3ce3bb8ebe4a58dda319a9869778bea9a2853e45648d306b809a376ab2a4824743a779de1136ec7a482409b06b82961a68cc61598c7a4a38d4e375a9862faa96a35b84da31b8099136e96a35b8ce2a618beaa6489aa33184da05188d2482814617481e227d846618e81ee1688ee640a8cfe2dd8b7a7b687427964d6f272a4b244744dba618bea331809b482807317481e227d846618e82261688eee3bd8ee63af8e3e393902a13684d607ea44633f801a0de853e01c8ade8b38e160264d4f0a5869a06b856631e928e26a89ca92c85d207889f63388cc6a5a8d4e0ee814635b8d9e7f69b0e5ea863a08985a250c8eee3bd8ebe3b38e3e39381fa911808202dadc2622853e14384d20a282aa67a866e8524d6f05185d207889f635b9fda6c397aa18e822616894323bd8ee638f8e4e40a81fa911ab2602080b6650adc21d7988a2ac9c5214f8a828744d6f27d8c0a2a390363af8d6e5bb85469a24d6f9dc9209353cc4e3528c1e0598d4e367a4f5353c5d20789fda6c397aa87b863a089861216894321d78eee714a3267794d4b72aaa765e44c7b27281ae92c822e44982961a681ae159822e272a4b231ea96a440a71e44a4c8b8f196dd31ec29636a869a06b856608b89ca92c8cc6375a9862faa96a778902a3b99102a65a3cd31bc1467ce9ffe1239fe12e2c84e8aaa7292dcc22e5ac48bb0969305159c1ae47a822e272a4b243f429b08b96c50a0dcce483a7725e941af22e85660a0ac7e2dc8566338860a0a5869a17482821198b8a0a68d5619fa1ea81b81ae46a4b8b0a08ac39139109159cac20a089ca2e285665524b8b2b08282272a702094a5966b24ac31a68ac2338860a0a585d20a08b8a30ac2524344b8bb58959d2b0c2822e248bb0a088ba2b08b8b54782526914ac322e8ce2)) (q (ReplayFast.packedGroup 6 0x149a83a5bb44bf31581e20d2a89a590825a4bea87616bab5258e9e2e02084bd7b6c5265bd5ecb216a69d78ccde25c78d121b09eca14996d61519e317b2cd0e3b85ec7094946979bd1a63448dce37886c23798d0e35c85ae78b9e6e0789ec67b2969a7c297b57b2dec6078a7560209d525a796825a58c56096930212f968aad4a8d912fc9de2168a7a8f1a30e9a78fb212f8e3607e5ec708b9de67339d5267a5e6f441822ea878339785ea1e5c551a73448de21b08de634385fe78591a6750c0a278b51a745b91a67b186527509e6e103833e6df854683c5ec714991fd785c6c23448de63438d727859ec619183397b1e75614991a1785e7567859e87149920d785e756149918e3b8843e4205de7079864a0a65d4fa5d9de6a024eeba5d9e327eb435f0c78646830434b15c827210c9fad0a6ccd60a68eea8bf429b7a185a5084c1a637985fa0d2829a084834b7b681a617e96c219286c2344833b7538349084c1a617e8d4a7859eda08b89de0ce952e3358d9208486161919e8aae196aaad486d60d78de28f196ca3eb8c563d6a35a34da5562c6abc65ae421317e81a60ce952e3649eda33589de08b8d4a78581e216b821237896ca315895e7b7a84e411ab860d7883e015aa6a5ae433b08b81a617e9eda8f7a9ea5aaab860c7840e82da0ba13fa039084c22e06985fa7b68d92084998e8c6ab86b4296a9084cd927b68cd6277822e06985fa3529e1607885ae413905a38da3f63efa9e6169a3c6ae1835e01581c2a9a8146084a6ee07e883e5ad833a86c5e179fd88bb08b88b9769cd929ec5a1b5af822e69b552f85b96d12dcd6b608b9a650d7cb72696421369a822e5ae41a77b685ae17ea7ce08481a6769866a54b835e0949a7d0d7deda07885ae17ea7ce08481a6769866a54b845e0c78662185a3a60d79ede7859a1a157a0b90d7e7ce17e835d785e3a60788cd67b7a9e66868eee8fd81821578ece413a765769dda608485fa46392c9769c1a6084a7ce7b685fa16b952e7699e16094996d785c31e191a0c2103825269e9e1337986d5769c5ae17e9eda08481a69f3835e54bd53255094e254e81e23158d8a7b7435f0949a85069c35e17e82127b2817a9f39eda16b91f2185845e198831e06995420c7817a4b2952e069dda606981aa7765da776981b27bd552f3358a0e54c952e54581e2277a9e62298c623bda3f67b78f8e4138d921da8d46b6395362c6952a687c0d2a85435f17e82129f3835e6a18252550435f7b68cd60849eca37885fa16b86d6185845e687831e05e9a6e54c81e2a7989ea0558ef67bb9ec638f835e07e5a1f17e85fe0848de27b2817a1b5845e7b6831e6878d927849eee28992ca831812607b9e3d784c5fa17f82123789eca05e86d61179eda0c79a1e7859ec628992ca7bf835e0499e11785cde21b5845e10085fa17f82127b2817a7b6831e6879e1602881267b983622899f95785cde217e8f2a78581aa345953697494997b9c12602c8a2683da12e06a8af654d5a1f8409fa68359f060d7836210381aa795a13a54d8af602c42139f39eda17e85ae0848de28caa89e05191f2185845e198831e6878cd67c59ee67e9a0d6685835e07889de99ba9e5687da86687aa52014a49e6035f1747c8662117a32a378817630b91ea4758d9292791ee974913d47ccde21b5421317e821247ca7ce83351f347c8d8a47a5a1b6859a1e3629a19084e7ce7b685fa16b821211786627b99a1e6869f0f0789f0b3159edd7b9c45e1b09ee57c0c1e27b75ee70c7a10281284fe83a4213064a7ce7b685fa16b821207691fa47a91f23159edeb2e919d7b7ccd60c78646ae4a6557b6c5fa4765ecb17ea3b97a2c63e19596ad7a1dd420cf9e6f87da22e124a27979ac3320cfa031796c3320d79e550d1dfca835834679b5e1b2e98b510dede1a0dead59657de5a658863e6575e5b1918652683434b0d29fb578ce9767795e2b78c833a7e85de77e2833e7fd5d2b0cc836274a5dcf2af800d759c05e758ca9e0c65d5f7b29d5b7b7833e7b144b775684b67c384a285044b712d848a7c25d5b7eb9f2e7b2434b868834a8305d5778d9fca0ce9fa5745c33274544cf7d884ce12e84be7b944cf7d284ce7ff5d530c786469fe5d43750a165753dd4e80783328485d4f0cfa785752e16688b83627fa5d4386984928525d3f192a02174ec31e1039eed74cc9868ef5d2b83f848a7e15d1774584b67bb834a7c55d1785ca0b9742df027bb83627b15d0718f8e7573fcc5a8c35cfb3758ffe0a55cf705a81c1692cdaab07597735e9151625c64639d51c3470916161eca520088e05619cccaa67a9c134aca0234a581760598664be5837219a9a1090c24259357d7078a61d5f4d8365f497d618f97ed60dd83619186366075837604865260d4297319829635858670969641616cdaa62a5817089822e4d34d572708d56208515727e89768e44fd32218b021f54a472918fd1454e31a1f2c5d2b4747876169816a919732619916a4588d7e0648e26) (ReplayFast.packedGroup 5 0x96f8de617f9d2a129c06e7ce9135123c4a61238af6a54888e379a3da8d48d1e270ad7d129c4623dc8a4e118aa72123809e379888e2bd8bd6ad4a5ea2a6a48e03ba9ea0fb84a60699f860ce8aeea97a75e5c54aef2bb82727798a267e59fba0cfa0252bbe872119962d293c4621238de6ad4a48e8f980d2af6acc9129ee22462448f118888e1238de681a448f92184637a19d1637986922d880f2339a412123806e3f684a60dd82a683a9fe285784623ab8eaa3968f9e2938e8609f8aee87f9df2881805a9854a4f2938a52881a20e2bd8c813f6c5faae89f15129e82e119a0a508dc2367ff84a68904ee33ca8ee2296de1e790448f90481a617e9eda90481a63459f862968eea1239d093b8cee2122849278a4a5b90485fa05b4013004802a2968fd97d8ddea0d09dd57bedf120cc9ef97cec2ba466a17e7cbc2aa823519b0ab91990aedffe7f282ba7df43378e383367ee5973842833286248d3a8388d2aaba19d234e6920cd9fc90ddc8d279a435365c83760d483360da9f9d0d4dfc20d49f810ddd97284483769405f1717e9f157caea5e5bb971618f97b17c5c1a66345f0b119a1dd7c1df667da83367dc435b0d6a0420cca0550d6c35a0d0a0397bfd7a23629799347cde62bd8c463475ef70889531785c1721385d5f785aa1e5a586465ec5d5b282a8f174aceea74a81a5745de1290485fe379a3da1989e6a069816e7bd9d59742dd0a7459d5d7bdcde68f6a41217f816e784866279a81a6345837d7bbc3b68105ee752882225905d2b74a84b57b6c16e0df5d5b12d8eea74adf8674a848e7565e87379a97979bd8d208b965979addbea535e3308ba835779dfa679a9fc96a7c87e205562b26897154add60a384c2225ec41bfa188e11069c5fa06f81a512feb062ab41bf08b91e906ec1be6a781b90a6d62a08b97fd069c5fa06990fd084c29a08b821237392a10a6c2123448dce37886c20a684be4ad5d4f05989eaac5a46d752c25243b44bf12f8546469c52648544bf75392390a6c21237385fa06996d1084c2123448de21b08d0e35c829a12f91a69d5822e1499b0d469cd721b084be08b9b7112fc5ae77984be195854675244bf08b85266aa429b46986c23798d720a6971a9d59e850a6de6e4698d1237886c23438d7216b9e329d58cd60789eda0a684be7b985265bb825a4c2a5be0519eee9579f3e5b98b1aaf15eef25789de35c904e4168e368ab8fbeaf081fa91ba3c628a96e202096ea5b788269425ee7))) (q (q (ReplayFast.packedGroup 4 0x293cbb27ce48cb0e883aa7a7481f2cf83850aec3862d182ba034881e24e819a6a789c61a18215207c3862d180d2083821a27186866a7893614c42bb0e18b3e0ae4387034887e206881e271ac890aecb1a21f80d204b808204cad4a0ae85ae23281929238052083821a18481da27186161b083860279a9e2f7891e24d8aae0729ed20518beaaf481fa38c8e423b990422bb8c8229391f647aa8ea47e4c8348d923aa3a92292bbd212485a8ea4824a4f7dd8466b0a92b9232c16eb5282ba23282b629390de43390ee6f890c9293ca4e0949229293c152707825248248cb43a921247d92360549c1d223d84e6118d8a61544bf36f8d8e624448f0d682aa0ac9f610d0c22e5b243378e383360d099710cdc336801446390482bb379846217f82ba293888e379a5ea2bd84628f69f86069848e3ba84921ac88ca12fa85a05d4a4f379846217f8a4e0ae80b278b42bbac1806e1b5861644d82ba2bb919ab094aef0ae82d27cb4a4f17f8c82118848e37990168f6888e05189c201b84ba17f806e7c598ca633a52a63144bb08da1de7f884ba88349c317f8c8202c8ee2069488f2238af617f8c82270837e06949c322385fe379a3da2bd8c8201b84ce17f9171223c462) (ReplayFast.packedGroup 2 0x85a9ae1a14bb321f80d20e18b462cf888e0ae820e271a3a26a789360868bb214c8686a4586d92ecc06a04c488f0ae80d20648386083821a2719a9e247888e118a5ae1b68dea2ec8c420b2849e44f488f2719a9e24d8b462cf85321a142bb20782b912fd16212f888d2bbd85635f9845)) (q (ReplayFast.packedGroup 1 0x7af42b70e18b462cf888e0ae80d22ec893a0669a9e27182161a18462320816e31084960ad4c8303482ba2ec893a6a789c606683862d18b3e) (ReplayFast.packedGroup 0 0x2bb83b83c6)))))
set_option maxRecDepth 524288 in
private def tab0 : List (Nat × Nat) := [(0,108074),(1,276136600307032579931656231),(2,17488635068545),(3,501291641940709596466180),(4,529875304121149777256457),(11,16317843607720),(17,16245893440137),(18,12674084645129765),(19,20217631886863),(27,45154860),(28,591423155397324925320724),(29,2002345645007969798),(38,66975412),(50,60905516),(58,4294759099380867215),(63,591164467545044962801194),(64,1210884567537011708426293),(69,6618793054858805),(77,6021920475120964678),(78,6623260626939445),(79,164667),(80,14816060118673427),(105,17411981207597),(107,34291417268),(110,4439366594592057993),(111,3284188399789697561),(112,40183944),(115,17139786148505),(117,11056284949047858),(128,10066995192540174),(130,13148813598863),(131,21381065870),(132,17694913296941),(133,25543128206),(134,25543126158),(135,17556538482335),(140,25811300496),(141,17624968751667),(142,3482842190580051500),(144,4545550273246154769),(145,3028026496146069557781),(152,13284240077358),(153,1000368409112365894398933018),(154,2953787186055603052073),(155,23376050819604),(159,10280715185572361),(160,1173363781228781667120693),(161,13658415309015556),(165,17626476936372),(166,12392095836200),(168,6693354090556981),(173,16589224230545),(174,6624428186164775),(176,66945719),(177,12927329653257),(178,118825),(179,60887081),(181,13449243306257967),(187,34559355433),(188,4330504908779606580),(190,2731128867670863398920),(196,17074695000712),(202,10492439491008010),(205,27966611501),(206,31725222957),(208,8738115021750836),(209,17611010105389),(210,8330237205033),(211,49354797),(212,61962285),(214,25244748837),(215,6693766001876525),(217,31724738605),(220,17557486923423),(221,3483194310388687404),(222,18819080237),(223,64038965),(225,16593392058001),(235,4294119651873940527),(236,2310249035252639756),(238,8736601314214430),(249,7659993914521965582),(250,2787442124183280833038),(270,8457466570416177),(277,5318192614606395432),(278,2021310365301481487),(279,25954172462),(280,34020360849),(282,14539545719369269),(285,25278093441),(286,41452062),(287,750980142718555403027507238),(291,12937527054885),(293,32798484533),(294,50412688),(295,64059445),(297,34404913196),(298,2256065247200976952),(299,6618792651939369),(300,49354881),(301,38824496),(302,34423767093),(303,8953898754703912),(304,8883530012099118),(305,8950118650305694),(306,16588959996561),(307,17624974032949),(310,33460371510),(314,39895071),(321,9024750555053713),(323,10911423485731878),(324,8456090287129132),(325,4472477235046943),(329,97463),(330,195449),(339,8882986304217741),(345,10877029858329),(351,3390972002171114009),(356,16232308569656),(358,11052161512006698),(359,26267918565943),(366,2843054472613963510292),(369,605617924223379307260442),(371,5660923447027194394),(374,17350768523318),(396,13218600484383),(421,49903681),(422,31724732988),(423,34409087041),(425,14593138174600),(426,64828052),(428,32811051053),(443,11406618723912196),(444,11406619798702596),(449,8876926486757912),(455,33864349793),(462,521695736133447875720623723078),(464,2310249386378032696),(465,8877339877360152),(466,31328406153),(467,8460289044455561),(470,15970888650821),(471,8739562842305169),(472,8777910330937992),(473,16383071298190),(476,13694015496033802),(481,3483194033490412072),(486,17338547093529),(490,2310249454689884745),(492,295549879262406674904003606),(498,13484427409922619),(499,8917891906114700),(501,16245767637132),(504,7516304312079519258),(507,11759152459977801),(508,11757088458443790),(509,11759150178276366),(510,7444458926201937422),(511,605636407630738981682190),(513,34290893502),(516,8390194910039181),(517,14321487285390),(518,16383207117966),(519,17555867385489),(520,16383071587470),(533,6633810030396463633),(538,31998188233),(551,66940569),(552,8877338803618334),(554,17133872688273),(555,13238136266059289),(558,12390750011956),(559,11970670340647492),(560,27019522696),(561,11970670340647444),(562,9765694758443),(563,32805067465),(564,34409087021),(565,34013014681),(566,16796599290004),(567,8601302889474189),(570,1182883749393692925517),(576,2256061597810978357),(581,18803085836),(582,12528176624694),(586,19352548383),(588,19352548377),(611,11971292707461705),(614,7786519121491432474),(615,29712019103),(616,20426290207),(617,56982711),(620,17281662946454),(621,1801069155167048251241502),(624,8917960085568045),(629,4511584128113225),(632,6132545456725016),(650,12393708111573072),(652,938299795181423119),(653,8954167179932176),(654,29727),(655,13694569016772674),(657,553570364362977528808492),(658,11407237199202829),(659,16593533075497),(662,36725805),(664,21231596569),(665,16513104921146),(674,1108825958292836601350),(675,6849877810361693749),(688,50412608),(689,591367652369285510092314),(699,4582424183068459048),(700,529912306683325514274314),(711,7281835796474140207),(732,14042973902900),(733,10878116216856),(734,32253730841),(738,2255782325351905339),(740,3396511017660887113801),(755,8777501360857225),(761,13449174318341663),(765,16797136160921),(772,150074172724617113996911709188),(776,17131724417160),(777,16243615629356),(778,25809699392),(795,39919647),(798,576683178055931193479706),(799,2183160955518882316),(802,852029931809769918074743838),(804,6777925769837701673),(805,6777925769841639991),(806,13237654550507049),(808,14661586334353),(812,34425137384),(816,16455825723560),(819,14321475986060),(826,9024343216824457),(827,2292234987870929470),(828,13378874294458428),(832,15968178825776),(841,8989432643420860),(842,8918858810620077),(843,8847524773337740),(845,13449243308649582),(846,13449243308649534),(847,13449243308645438),(848,13449243307596862),(849,13449173917031486),(850,24200687668),(851,3140071076980878878),(853,8989291306385038),(855,17626477227246),(856,17626477227198),(857,17557084275375),(858,17556949271230),(859,576683178055931596132890),(895,13972733623274500),(896,13976043993483330),(897,539329297474669240650756),(898,13449243309407287),(899,1126334332071501910554),(900,17475986571289),(901,20438893080),(902,4584534145881129496),(903,13940306100655626),(905,28635902614),(906,215833),(907,34410421919),(909,213789),(910,158493),(911,219933),(912,221981),(913,211743),(915,219935),(916,33341648985),(917,201509),(918,203557),(919,4548085891218063918),(920,8775229331048584),(921,8742242767929902),(922,17626477194911),(923,1163753641890542807228559),(924,4494255868762229910),(925,4477021452532795),(926,215849),(927,217897),(928,28642218644),(930,4472927736800002072),(931,11974532694574),(933,217901),(935,211759),(936,217903),(937,5316502733550800912),(940,2292234984099442741),(941,199475),(942,213813),(943,215861),(944,280906061057060826057562644),(945,211767),(946,4545759385137218094),(947,215863),(948,18268312072),(949,196407),(953,211771),(954,61894701),(958,222011),(959,7444245549811274778),(964,222017),(965,600895647812502336055308),(967,185157),(968,203589),(969,16243334609965),(970,36728877),(971,491976252709082385125956),(972,215881),(973,217929),(974,14112771089005),(975,14256965449455114),(976,16796055842965),(977,7588219999861902358),(978,213837),(979,14320673301134),(980,9024755128704713),(981,219981),(982,211791),(985,217935),(987,8744182524472),(988,27019522705),(989,2310108094966043189),(990,4512205959637557),(992,7444104811786046486),(993,7516303143849202714),(994,215929),(995,7732475925962986522),(996,295536007888346133676176406),(997,7282223098774465090),(998,1182847508248787709493),(1000,26130479638593),(1001,3680293925621625880),(1002,17555867407561),(1007,220001),(1008,5552520602782034452),(1009,10915890115400217),(1010,9059458332065983),(1011,1173551973891829161513),(1012,4564869458144076428),(1013,17555867409038),(1015,8989433311101073),(1016,8460701360544913),(1017,17143959761079),(1018,12530340134463),(1021,217969),(1022,11760322838567497),(1023,17618139966125),(1024,155038031649071067149494934042),(1025,14252498297486),(1028,6849983637684786748),(1032,44372073),(1033,4477020783280695),(1035,310076433066994231655051324),(1036,17626478013678),(1041,605636479971047367548990),(1042,3027305320353377849926),(1070,44060703),(1085,34020360885),(1102,3470298135244044544585),(1108,2310320029590386231),(1109,17143954774724),(1115,25949978257),(1120,6689298835070505),(1123,25547325073),(1129,34141174838),(1131,49375861),(1132,4330647011117537297),(1133,11091061038426644),(1136,8953905197154856),(1148,34022458046),(1197,17475993402464),(1202,24199110708),(1207,14039212136472),(1220,17488096100481),(1241,3681986009454912044),(1244,5912987796862439944),(1245,8737563386888748),(1251,4330223018245905449),(1274,4330505730185798208),(1283,2217217242806245169680),(1311,9024748672868013),(1317,4584540748992791086),(1323,8950044010529344),(1330,7516089696315008020),(1334,8948669620994604),(1340,17340701931566),(1343,2346454230827637464640),(1355,17478947765300),(1404,28672815298098),(1405,174907),(1406,4547097972903799320),(1418,21246296122),(1419,6415121824115752),(1421,11970670340647477),(1426,4476028846138249758),(1468,4329871588737443358),(1484,44121128),(1487,2328764796420014506014),(1489,8950045889577536),(1523,4476028846677742124),(1524,8949360853286440),(1525,1182847508248787973682),(1533,910058463819171422324162612),(1534,34015107213),(1541,22590070824),(1549,6867997210084159505),(1552,3718156921568788520),(1558,2347282045641767043624),(1559,4477021453315637),(1561,1182883855705276709948),(1566,283427971086099635010802694),(1573,4477021452531247),(1579,8953892301238369),(1580,8953894180286561),(1582,9023792647084717),(1583,8953342545420385),(1584,33468276383),(1589,605581067188650989612585),(1590,17135350657621),(1591,2292126543291641391),(1596,2292234984105475128),(1600,25538100269),(1604,23123247660),(1606,4600474594617663028),(1611,4330715459750747692),(1617,605618014860386883366967),(1620,8948671500042796),(1622,2843487138755087724085),(1623,6415948613189172),(1629,4477020376692279),(1631,3527045499701599968302),(1635,13449243306260015),(1656,2346562809799903600212),(1665,11547633910583816),(1668,10915477798539807),(1670,14592729720884),(1671,8495816744976017),(1682,2347284580497508057624),(1687,4584536070026478132),(1699,4584540200042283572),(1700,2328765778280006599184),(1701,2347284863896631951924),(1715,2347066720927114100790),(1730,8456773593002550),(1734,8953347644386928),(1747,8458432382542394),(1749,6415116857799221),(1753,13214566088762),(1784,4477018224487989),(1800,7262026296771153),(1801,14045646463567),(1802,9635369343500),(1803,4330928912239732817),(1805,8458432946422353),(1807,4330222602856731200),(1815,17623358165047),(1818,27417975433),(1853,28635902600),(1854,17556937473197),(1855,2183831385153770039),(1857,4477021452531255),(1862,58554413),(1863,4259153206597489864),(1865,2310319753499799065),(1868,17625670315673),(1869,17693850046632),(1870,5215060301208084),(1871,4618379862278429215),(1872,31720546349),(1873,50690177),(1874,34131213409),(1875,4263158245241868),(1876,6693773252517421),(1877,17611010103844),(1878,14680278366460442),(1879,17478142443583),(1880,33472991880),(1881,33472991897),(1886,54566953),(1897,12393641540890701),(1898,66435781),(1899,1182631125189779562544),(1900,17624587099757),(1902,2310249455769659924),(1903,11840996295212),(1904,4473982645308779033),(1907,524903474355057822534660),(1908,8736602387956254),(1912,26130613856315),(1915,8882986303978125),(1918,32763832870),(1919,17063676538977),(1924,34020360894),(1925,28503534232),(1926,17486887375534),(1928,17139789556377),(1931,61937709),(1932,17475993402465),(1934,17556950048415),(1937,6886012572810378299),(1938,17488603836986),(1940,17693313144877),(1942,9016837174221349),(1943,2953788875111891234345),(1944,11839088898576),(1945,13378874293656123),(1946,23126945836),(1947,12392632707116),(1953,34020360877),(1954,6344061715508788),(1956,11840994197548),(1969,10878103876638),(1970,605581067505792048992824),(1971,8954180081353280),(1972,17625670871193),(1975,1182883605215121791514),(1976,25814923835),(1977,11566118387752),(1979,6618791710315535),(1981,12389932099615),(1982,6624840500136468),(1983,2347211538153364301854),(1984,2310319541435784749),(1985,25244748836),(1986,9016003281317429),(1987,2310319747594214957),(1992,34290893471),(1993,1182792796278001277466),(1994,17479216185407),(1998,67174441),(1999,13449173917819502),(2004,1182883713795790499887),(2011,33860679705),(2013,8742152990261),(2014,17349560301680),(2017,61891629),(2022,31187849261),(2031,32252174448),(2036,25263634485),(2037,11758256690336270),(2039,25549422234),(2043,4582425149175313041),(2046,14705709),(2051,310076349532959159538972186),(2053,13449174319686254),(2059,12393710260361801),(2063,8777846038549145),(2070,6689298699017769),(2071,17138171854489),(2074,2365749661755736429209),(2078,7613590856872592),(2079,17139791915673),(2081,8386952037953075),(2082,28491956820),(2091,4619013174666747433),(2092,34410413614),(2098,17063676538976),(2102,17419511104181),(2105,4473986776815396382),(2110,13080230441617),(2125,4547100729602796096),(2132,3648452317734),(2138,17546996429457),(2159,8950049109503552),(2160,9023984017365517),(2163,6886012574018337839),(2165,13449173378826799),(2166,11980315843628),(2176,4512205824620057),(2184,16797136153241),(2188,22962928652847),(2196,1921998826287517700668),(2210,2310249386641487416),(2211,17626477200055),(2212,5588725115503012374),(2213,5588619768545176086),(2214,1182847685960441556521),(2215,8388202044153503),(2216,27836912270),(2217,809131613017031022560449092),(2219,213845),(2220,28630135432),(2221,27017948296),(2222,13835337804948),(2223,193345),(2224,27025822361),(2225,5390253308685359148),(2226,978832084474884268047),(2229,31865277069),(2230,32935078037),(2231,16933634019990),(2232,4511953607518925965),(2233,17144231334569),(2234,17625670871253),(2235,17625670855349),(2236,17626476948149),(2237,12047289496209),(2238,6849983777411741756),(2239,13449243308358715),(2240,34275421846),(2241,34275421849),(2242,22076165223991),(2243,2183901962205182025),(2244,29039080084),(2245,29032788628),(2246,26268053304887),(2247,196477),(2248,1173624208233972661308),(2249,215893),(2250,33461973652),(2251,1876493624525753364),(2252,33327493240),(2253,2256100635178203156),(2254,1796421422760450411498044),(2255,213885),(2256,8177645703238280),(2257,14504770436902992),(2258,13449243308617247),(2259,24206461151824),(2261,8777501774025409),(2262,211839),(2263,605636407631978352910398),(2264,196437),(2265,17625670869705),(2266,33468265108),(2267,414275385865008536208555676742),(2268,25952075418),(2269,5588619562386745881),(2270,6886012574027243039),(2271,33460399252),(2273,17555863730335),(2274,605618015212230605567544),(2279,16796599294612),(2280,14252096437905),(2281,8949361646300724),(2282,17626478009534),(2283,2347284862384803463710),(2284,16929599078038),(2285,14252499099281),(2286,17419503757464),(2287,17625670332599),(2288,14252499091089),(2289,12393710260369481),(2290,6777925770116633144),(2291,11056284949048885),(2292,4477021453316149),(2293,6857442933015638613),(2295,34291942071),(2296,8918235100029580),(2297,16589230792337),(2298,7444104398663094806),(2299,196473),(2300,13414058937314847),(2301,213819),(2302,161591),(2304,295535712162958065967576086),(2305,302789267080645841015813142),(2306,295535712162958065968365078),(2307,2292234983697579068),(2308,34020360892),(2309,2183724730905022996),(2310,27017948305),(2311,23381431069204),(2312,28628561044),(2313,28636426900),(2314,17555863730359),(2315,6849983638758520373),(2316,6849983639429609013),(2318,17418424777916),(2319,2310249386641492024),(2320,605636534121101682309176),(2321,19661703626254),(2322,196399),(2324,310076433066993405409667644),(2325,6689505798807081),(2326,9024342807637673),(2327,34291970750),(2328,34425137303),(2329,17557486919327),(2330,23125328428),(2331,45665790517),(2332,10913279717174822),(2333,164663),(2334,2310106995455191572),(2335,4406374609231892),(2336,219989),(2337,4476064309826630289),(2338,11979542804607061),(2339,16588411839118),(2340,238632117176413066288210008911945),(2341,17556950855873),(2342,17557489051864),(2343,3785891271721),(2344,11969020535539732),(2345,6020790444393520654),(2346,13215379258935),(2347,6777925768231022121),(2348,17549412349081),(2349,17626208522421),(2350,21594976841269),(2351,6618793054595632),(2352,9024618759286453),(2353,1182883750150548782136),(2354,3855685014033),(2355,8326480686645),(2356,50419756),(2357,13833995626641),(2358,17418838702235),(2359,6904022703862214704),(2360,6618792515886633),(2361,3396511017660884226608),(2362,6795936312805322800),(2363,28636441241),(2364,6777925769841634857),(2365,4512205824620052),(2366,794233480274074833625584196),(2367,8670227180917398),(2369,5588619561984085017),(2371,4061843446313),(2372,8177645567419016),(2373,25543128217),(2375,157513921144741622433232223254),(2376,13449243309435966),(2377,26267918594622),(2378,4510276845343252),(2379,17557489016479),(2380,1173552149334268605999),(2381,1173570162493812407343),(2382,17138985554577),(2383,11757088458445326),(2384,14252096446097),(2385,13449173777284155),(2386,26267918594670),(2387,8744182508057),(2388,605636407174237379393079),(2390,4566136921388308624),(2392,13238136269205527),(2393,13449243309436014),(2394,13449174318350895),(2395,13449174320472655),(2396,17142476016297),(2397,34288004767),(2398,4566241923537394316),(2399,34273574550),(2400,66940575),(2401,23381421615641),(2402,17555863723679),(2403,17557086397166),(2404,1182775521026580179476),(2406,11759152459979334),(2407,29032788616),(2408,4477020381945421),(2409,64828040),(2410,32399250065),(2411,14866129955985),(2413,17626477228782),(2414,34291970798),(2415,22722979985),(2418,13286388871825),(2419,13238136257932841),(2420,17625670345385),(2421,31182893713),(2422,4511930544056857),(2424,22967089928777),(2425,9024342795301524),(2427,3811453721503374023194),(2428,8989227832680129),(2429,27017947281),(2430,27022144148),(2431,11689678545656332),(2432,29039080072),(2433,16593392080073),(2434,16383071589009),(2435,1182775522678407211540),(2436,2151356004411671346232),(2438,195387),(2439,605617924223379442525210),(2440,1182883853432964804127),(2442,9024343474786969),(2443,6777926182836940856),(2444,12393711870976073),(2445,13378874286306869),(2446,8988604112669841),(2447,17144230548161),(2448,1038299168290693831769503829),(2449,7933291049),(2450,8495681052187276),(2451,13414058129649177),(2452,9023792654425805),(2453,13449243307570735),(2454,4512343801244213),(2455,6886012573490379823),(2456,17618139442863),(2457,6777926045398510136),(2458,605506901486605009444366),(2460,17143548969655),(2461,2310320030271698463),(2462,17556950057647),(2463,4472477235046937),(2464,605618015212231006646325),(2465,6062589029406736),(2466,2843054472614098266644),(2467,2310319747458951702),(2469,17479206497888),(2470,8738251657244184),(2471,1182775521852833964088),(2472,17617452562485),(2473,7732687238355524169),(2474,2292092597885236783),(2475,6147422235541944380),(2476,24607800977),(2477,8949356814462480),(2478,29980716206),(2479,8953347378049588),(2480,605636028695670863459895),(2481,8918239395520653),(2482,17418436288653),(2483,2347065521015934468638),(2484,6415944578524688),(2485,4584399462553928244),(2486,26883437141),(2487,23380216818196),(2488,17487013437070),(2489,8453131191238714),(2490,6904026835096483900),(2491,9997661137810452),(2492,14321480180360),(2493,34020358317),(2494,17475970035247),(2495,1173551972241622196271),(2496,50412696),(2497,8881054486424160),(2499,13378874296015405),(2500,6415396702022700),(2501,4618379853150576173),(2502,14786179920862793),(2503,4406374602403381),(2504,8740314045006420),(2505,14250881662618),(2506,6849983638351935547),(2507,13286388871822),(2508,9024756340327071),(2509,34426684063),(2510,13286388870289),(2511,33470115481),(2512,13286388872337),(2513,4584111383660249104),(2514,12527383658550),(2515,11759356201950734),(2516,8460701361315983),(2517,8813154168373),(2518,4546042442127009304),(2520,17062869135384),(2522,17061789089817),(2523,4620604877913041596),(2524,4406369501080095),(2525,16588409739400),(2526,4060769178148),(2527,2347209425097643311640),(2528,3753615057416383021),(2530,605636407174237379394619),(2531,6849983638758520891),(2532,3811544885450420297230),(2533,8600134121515160),(2534,8388131031955086),(2535,605636480077699454630968),(2537,4548369295999330456),(2538,4473986776815134750),(2539,28642218613),(2540,12393710260367437),(2541,2310247731867973165),(2542,4548364609746659864),(2543,34288796319),(2544,26130479634497),(2545,8737565265936940),(2546,3786697890345),(2547,34291942047),(2548,6415394822974508),(2549,11977627844654),(2550,11980314270764),(2551,23125344812),(2552,6886012574027259447),(2553,6886012573481468463),(2554,21244198970),(2555,10877030134814),(2556,21244199482),(2558,6692804331592234),(2559,24467546166),(2560,9016011602025001),(2561,6415532261927982),(2563,34393319984),(2564,4512205961996853),(2565,14589760940090),(2566,1118157804649053200440),(2567,11565310984232),(2568,12933370237479),(2569,2183901962205174328),(2570,11840176550956),(2572,8455127409148446),(2574,6414433824042014),(2575,6693765601058345),(2576,7048435559879264),(2577,31326309001),(2578,26334344288841),(2579,1173570164832963957310),(2580,25952075406),(2581,12393708111568457),(2582,34022468292),(2583,1795654386839407604028941),(2584,8735306836505),(2585,17625670865049),(2586,8171104562339369),(2587,10277415978813965),(2588,11566103950376),(2591,4548081555581497968),(2592,13216729563176),(2593,1848138245660791308304),(2595,6766965557329960),(2596,1201819112116362921736365),(2597,8878023985914408),(2599,33461973640),(2601,17488603832897),(2602,2310319202811289102),(2603,61954573),(2604,4582423495455047223),(2606,14868013200017),(2607,47523957),(2608,3826102565609973824),(2609,50690111),(2610,4584394507905462312),(2611,4584540748187498536),(2612,4582424595385319470),(2613,4473701792985956398),(2615,4584113445245607982),(2616,8879676339569216),(2617,3508002799571949893692),(2618,13378805574976060),(2619,4548368738433679390),(2621,25953398447),(2622,17063668138554),(2623,16039733698697),(2624,17337741787167),(2625,17338554447968),(2627,8877339877360158),(2628,4584540193195876417),(2630,2183160955518882349),(2631,4620463861109451413),(2632,1182883607760434654767),(2633,4584535247408091152),(2634,17475986571329),(2635,4584540757851172961),(2636,4584540757851172976),(2637,5569595503295512),(2638,4329023654955630622),(2639,8457464676663872),(2640,14595422988360),(2641,23125317663),(2642,9024342812893353),(2643,11840996294700),(2644,8777501773238977),(2645,8311291621693994),(2646,8312116929650221),(2647,8386814598475315),(2648,17557489019545),(2649,17625670849193),(2650,34276208281),(2651,7332188635869841),(2652,15241163366213644),(2654,34426159789),(2655,2183831385149828661),(2656,6062176712546328),(2657,17556950844057),(2658,34426684079),(2659,34290893487),(2660,17556947698329),(2661,67207743),(2662,34410425005),(2664,13414054902149200),(2665,8460287823127177),(2666,4406376754604585),(2667,33483489980),(2668,17419511098029),(2669,17419509793461),(2670,13378666515169851),(2671,1182631054821037216304),(2672,13449243308651070),(2673,26267917517371),(2674,605636477998175472085530),(2675,3898583417295807112),(2676,8318657934729868),(2677,2328764795595381860894),(2680,28398222373486),(2681,11056284949044781),(2682,34291942063),(2683,16383071522319),(2684,8986265760117905),(2685,13378874284209709),(2686,13449243308357151),(2687,1182846133996286138906),(2688,11840188864536),(2689,2310106995454415413),(2690,8493755160682129),(2692,3886432712994685480473),(2694,6344752280944697),(2696,25278355565),(2697,34288796350),(2698,34288796348),(2699,12393708110519885),(2700,4512334934207001),(2701,28506649177),(2702,6343649138866712),(2703,34124133984),(2704,17418424774303),(2705,17477328500264),(2706,8949360035687976),(2707,4582073167068590649),(2709,8883536459561143),(2710,111287),(2711,17479199915551),(2712,2291726770735954295864),(2713,31191290513),(2714,14251955397256),(2715,6777925770106137129),(2718,4582072751254175263),(2719,3284962043658266665),(2720,33349013673),(2722,16451776092296),(2723,11759150581194317),(2724,3811454284453059009050),(2725,3396511017660878983728),(2726,9016002876299817),(2727,6133923067232817),(2728,3507191623460580272700),(2729,8456229064049201),(2730,8742248269554313),(2732,34022458044),(2733,7587727005259697220),(2734,6777925769848187433),(2735,6415116857803321),(2736,4329374326269960721),(2737,4584569398563481652),(2738,27418204185),(2739,2217074468475828731961),(2740,1848139587001627213881),(2741,3609646662479565376),(2742,9023792384938641),(2743,14661854769809),(2744,14321211220616),(2745,2953788875111891234863),(2746,2183831380850931753),(2747,3396510735978939060784),(2748,23384653361749),(2749,27955371021),(2750,14320673301132),(2752,16588946611340),(2753,44380817),(2754,3970641080187719820),(2755,17350649801364),(2756,16588946610312),(2758,15102906911209545),(2759,13414057050945609),(2760,6618792651414057),(2761,6849983638355867181),(2762,34426684087),(2763,13414054902144585),(2764,4477021452532756),(2765,1958964513591634729536),(2766,14316374139532),(2767,17556950045337),(2768,34288796343),(2769,27955369999),(2771,98335),(2772,27025814161),(2773,1173569987810915810359),(2774,4477021453314601),(2775,8883532838834868),(2776,16588957899409),(2777,16589229743761),(2778,3388822043952963113),(2779,17413864512145),(2780,14321211220622),(2781,64581273),(2782,6777925769435050039),(2783,310057506561872610496376880),(2784,12942519377545),(2786,1848139300642200256558),(2787,4330717392616596032),(2789,3681987379683697216),(2790,14114515931793),(2791,1795691334583513177421873),(2793,17557486934716),(2794,2183725488440119856),(2795,4417793067936160312),(2796,6777925769438981673),(2797,34426678943),(2798,1182883748497923013679),(2799,13217237851665),(2801,16383068429969),(2802,28501422728),(2803,2347212522903471964696),(2805,8170553598040617),(2807,45664479769),(2808,3396511158397562804753),(2809,9016010526710314),(2810,9016010529857069),(2811,23380216818244),(2812,6363594879812024380),(2813,16383207119502),(2814,16383072346766),(2815,16383072362129),(2816,13378667594151477),(2817,8669814459806358),(2818,17626462240398),(2819,17143546870972),(2820,276150804336105057312836612),(2821,17133874262673),(2822,13378874296033837),(2825,6803588990398512),(2826,21594709194290),(2827,4548370667145577024),(2828,65397417),(2829,17551303466641),(2830,6849983777409644604),(2831,1795682111209819930384939),(2832,17618139442847),(2833,1182631054339324796969),(2834,852030023935403895565615128),(2835,14252492268143),(2836,4438839312873512598),(2837,4584114684210496016),(2838,2291726486094651376144),(2839,17419503764151),(2840,17419503770313),(2841,10533577474088),(2842,8876995343874088),(2843,13766481484425),(2844,13378666520409645),(2845,65367702),(2846,65367705),(2847,17136959651894),(2849,25809723457),(2851,25809723488),(2852,9024756742478037),(2853,1342889341778989358807066),(2854,5588936221332884502),(2855,4061845020201),(2856,8456225842823729),(2858,50687647),(2859,3855685016105),(2860,8322451003945),(2863,17556937457305),(2864,17486993226361),(2865,8738252460704310),(2866,9024679953652894),(2867,2328618776941956481566),(2868,2256065244646371381),(2869,7588573702365670953),(2870,2256063799249366581),(2872,17139651130006),(2873,33327476833),(2874,24200659508),(2875,17139651133081),(2877,13766484109456),(2878,6622435322125869),(2879,12428896515683887),(2881,4584540746040000536),(2882,34410426031),(2883,25953398431),(2884,25953394335),(2885,25953921709),(2886,1182883855491456064026),(2888,17139651930265),(2890,33470115478),(2891,2292093906378340425),(2892,11978435248174),(2893,4545759387020738606),(2894,27022147225),(2895,11976541494303),(2896,17617452562473),(2897,5677776621934225425),(2898,14250883759761),(2899,8882986305288845),(2900,13219820810903),(2903,34022458037),(2905,2328764795595381598750),(2907,25819158592),(2908,27022144150),(2909,4582422533801017360),(2910,4584392858638020624),(2912,13449173780693566),(2914,8953355317894287),(2915,13449173369910831),(2916,8777841881485974),(2917,13484006623174189),(2918,13484358273621549),(2919,17140733536921),(2920,6885977045511994415),(2922,17556942717621),(2923,11056636599492141),(2924,1182883607762180018735),(2925,14818745019035174),(2926,1182882868545022357039),(2927,34288796335),(2929,33483489982),(2930,50691201),(2932,4546395803601886248),(2933,4331842740360110126),(2934,4620675177538224799),(2936,8737564460630572),(2938,11839102539801),(2939,8600133715716248),(2940,17065547159583),(2941,34410426015),(2942,14816888787592230),(2947,2365749697150700327109),(2948,25248423974),(2949,12938336297007),(2951,27017945621),(2953,11839102539807),(2954,6624015869563430),(2955,11970670339854868)]
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check0 : fits4 (runProg 6 (evenMask 217) (s35435,get4 s35435 0) part0).1 tab0 = true := by rfl
set_option maxRecDepth 524288 in
private def after0 : Store4 := carry4 6 s35435 tab0
set_option maxRecDepth 524288 in
private def part1 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x334a9fe9ca9cb764c902a3b9a3ce7f147f31fca9ea65cd97272c47f31fc98cf425825a72d47f363390da72e87f276680d649a9cbe27c85d276598c9766c056a9a5d97729866e2d283fd764d79218e9af9729dcb27129172721eb1e9ca59e3213884a70e47f31fc9c8208b977d1fcc7f2633d8ce72b47f35c4926a1fc80566788d7272f9ca627c85d2632876e2b7a72a803902a40f88f63d68f568db59e3015971249a99e272f89f217498ca7218ade1dba72a803902a23d9d967688f5ab5381351fcd26a5c488926788d7272f926a72989f217498ca1db8ade9caa00e40a88f67649d9a3d69deead187f1678dca65c499e272fe8166da5ca720b883272959e317489f267898cb6329ca5678d9e2721cdaa49d59e3767a00d675d9e26759c862c999c5678d9e272f59d72ce8b22675602341390563e18f66aa35c4317491529caa31e710601f17dad0d5c4c1de07897117fdcc62a485feb026a28d436d0da49d5fe39acad4aa1499d272080b69d35fdb103831e82d5fcb17489f6078ad46173500333490017f1e99a69b5fc319aa4397eec9f617b8c0a40b5fb788683627f95fab11786c57e9cc5672b89f616b8cd6192a9fa99d904e9c1a33e17d8cfa64c8ace0ce5f9731a819a198852d7e4c1e227d9f617e0c65eb4a5f7fb66998d7d9c63e19296e97cbc09e0e25e9f37b86d9730cdd61b65cbb1de874a49d5cb70899791723e33ea888cf9722cc562578cd64119c471858525710db06663998116cdf825a4413f18685b2119813e1af5c2f2b3a8ad6bfc662b71413f04f85a16a7c676064ad29349c67a064a3011d2c74a3495a4f2bf987f0278391349c25e49247873189edd1d2d0da489926a1d2911a19ca3060648672086a7ceb2f878634981e2277825a425a5ca034987e64d895e6768cd24618f7270b8a2a3eb8fb23b9a33eac9920e7af99d5676db0272e919667786360c7a7f964ddafe72d993673099da18d9f6161fc19219c821a0969096034a5ca02da7ceb2f89de6939c2e4a0895e28a8fae3ec8f5a8cf9796b00ad16646579772e99de723a4a6711528370b9cb66769c8a99a9c411e1cdda9cd91191d2d26a48990da349874a1e1911a822acaa4a2a5ca277907225791f24168fbe28a88264a08f7270b52830348b52afd51f38c69f92660507333589de6bf9cb618f8c62a138f7271047878228786b2a91191e1d2261189f8a49a90da1d28d2641c928a48184622228d2607889de18fa31a4138e368fda33e1e181464a185d233e85a607e8ace0208356ace839208e4787349a31a4148f8a413a33e9d58462277a5be93591f21748cf61e18bea13b9a729739a5547cdcc2711a5ce61f507308b9f8a07889de5ba979a5e797a218fa31a174904e4148e368fda33e3e285a633e907205181fa02083565e5966941cd6ea96fa5f61e1a5ce5d4474b822ac7a41c874a34981e227791f2972ac164a09f8a027928a4a185d248197978c6904e8cfa8e54a0d28a481823a172a31a318904e7b7a33e677ab2667551f308b9f8a277979e5e597a25ba863e8c68c62413a84e8cf9752ac99a9d41cd11a2f7dfaa8ca474b822822ea6b85aeb718deab1e90727e28d2627791f2117a89eb05874a481823a0c7a49e7e9474b2228afe132874a2f751f3185888a1a397a25e796ea8f98e0a5df904e416a33e3ef8cfaa158ace8d59751349d1f24a08d2647da7ce08b979636d9799349d28247cacbeb1e8d2678ac22e7df5a23015a9a5349ecbea588d2601ba9ea08b9a1a5a497965ba831e103846682d528347c9e2a688a7ce4a05a2378a90726885e2b47cacbe446c22e44651f37a79e2a45c9f2e08b9f6a19a91f178ade2a41c822e7d95e9f7a79fae7e54f9f17f8ee63e7806d7ebdf2e8ca91727eaed5e05d5e9f7a790724665eff3b9a3cd7a7defe7a7ac7a26181920968a26425888a96b9d7a7e9c78661f5e9f8ca9e9e05d5eff7e8822e7bf5fa3b1e868eb715f9f378ad097e5c22e7da5f93663a6563159cb57e2ccd63349cc97e0d7a266397957dfd79636a979d7dad79636497a1436c2524365f675e88d7e5e75f63ac9a61a1735f2f7cb8db63649cc57cbdcbe3629cb57c5d1ae9e35edb0a2841a8154d2728085fe2c08d2545cd1723648d7e72e5ebf18da9e57a7caf6a6d52834a08da24a15e131979e11790cdeab425e2b972a089787c0c69295df336482d5779caf62809d1f2229d1d74ac85a9bf5d170a2855a8235c1f10b9c1d742c402707c55a8585a9f59a9a4f09690962218056ab85a2308b979e368979965cc22e5e858cf08b979d632c22e5e558c72cea5491fec83e1fe52132ce883e9e4519b4668d7e3629cc147dd1f636a8da272d51f772e8db6730519b7318da2732517372f8daa7325073118a089410c66247c501710ca9bd3f6cc0a99d4f9f0c785993b8c0529674eab17d838d3a1c64a7914d1f34792361789219347c5d216d92592ecd072453885e456488f2ec888d320c34e0e291352ecc5e216d9a2d223da221749a4d) (ReplayFast.packedGroup 6 0x5a4459f178922a5c4859e4a35713064ac75167d20a188ac16167905e3c49e5e4564e0706b8cb709792a120ec1ae27a869237c95f2093825e9c08e0658195fe582957a5c4955a31aa6b2540a56a1088b2641390568cf8ff63e8a72a2fa95ca32c8cb629a891e25f8b9e3f095b220e95dd5c4c25e093859e454904e572a33e9f0ab262b3987e91a467719d9fdd5bacaaa32f56bf065a36a906814627a869237c95f25eb97b25d59d32178894e2fa96695a4c5e226189ea5bb97a6167902618a905e2fa8f1291881d2797805259047638b9805a1d8566b9ab88c557ce8a6a448db23609cd54a2c716a5b4a9b2a6aad9446c22e5ed49b3180a05524fc6029bd43df02d83dd06bc1ae097929511ec83a787421f19f821e036893e08641af4468ffa11e88b6374869206ba58e2d08296b54ace111ec22a11e8dd22618c668d9a962acf869234789b21c68b3e0e1a07926cc1923748c66a199ed226189b29638ba607284de1a6869d4a1c25e437528305c84ed446c25e446527f095942d489c54a14e97fd446d11a481c25642651f716d85e26dd444711384464d3511b097928e097911947cc692175888d46ec83e5b9519bb0589863198cbe461cf722aa511b3fe911a46190711a0d6425a5971618786921a0a4565bb5187b058d263dc91be482915a4988aaa152828a2a0a08145cc22a5a5511b3fea16a436c25e41cc22a447501316d85d65464b1f3cf8b1d401db4e6db9b4e6d49b4e20e9b613fec25e09390dd3fcc0d2afe4fc30349005381c5b617895851fbcb2a1fb4c134838dc236b9b11262c8fe14748331db883227c8b2628381e26638cd68084187006850e1668cda3378186063a56205782920c88c11134c28a91cabb1006c5b60788626119a2968f384d23f0850e1668186063898a3368cde29482920c881fa0068e053fbcfee09792753fbc5b24924f5720c9e662ca8f553f3c0da8a847f72e68fee3fc8f5a8cf90121fd4f57aa490293a6c2aa8014be7015a9cd224ca7e3f347f32a1855a93145b348985b222484621fc4893078889216ca7be2f992763d590da8ca9cba49a8176b718616a6b85ae37a8e2e46e9286a668e9a35f92893d5d2762f990da16c88929ef9cba49a825a425a5ca921907246689f23d58ffa67799826f8996941cd0720969096972919a7e281e227c91ba44686161b0928a481a31a4138e368fda33e7af91724a185d20789de2b258cf945cc1e23a685d2465511b97291ba46686c616b85f64a286463a6507346681e227c86d61b6861611785ae3a6a99a3d58ffb4818c629d59a72695884694c4f577329b06731a71e69d4e9b3a68f561e191853d5db02a7f98e93a6dccaa7f99392f9ecaa2244bdf57c904d2e4c87ea824893446927516cd27e48985b21fcd096096927516cd0da16c81929ce87f22f988923618d9272a99d2410ad5e2c99afa7dd9a6d224d0da2f987f216c81929ce9cba49a8b922138bde22491f241c905a2578fbe76948933358d32064a73a49aab52198ad4a6758b5a22488ea89c86466714b9333581929ce99d23dc86462c9998e6789c3a4139052415a3f63e28f663fda9e67f88ffa64c9afa72085fea5e8c620348de20839caa26b89caa8da4922e44be71fc90da16c9cba49aacaa2f98d7a3649cad2f9cd32064a73a71092851fcc5b243687f29f39cb27eb9cba49a90da1fc85b29f39cb22f79cc6257a7b23eb8fb63d68f8a2f99b06aecab066204be7ad4a852b529c4a02d9fd672447f316c90da1fc8be6b2f917272c4be747d9caa3679cad1fcd0da16c9cba49a89f21fcacbe3dc9cca1749ca51fcd0da16cacaa72e926a49d87f219c9cca7659cc51fcc84e064a73a27c821a02d80d21fc875e4a0895e9ec8fae3ec8f5a8cf9e665e547f307889f264d9d9667645b363398ca72f90da2f987f234c9cba49a89f23358e9a5e49f6a2138f565a485b2191abba416977e3ef9da680b895e5d4a722ad4887a378868e89d4f575e48f569c89f9eb5796ea9d596bd3d5d792335895e31590467229f652f9d8ca72f87f272e926a27c8cd63d58be65e796921748ade35e8cfa8c7998d2f9dcba49a822e33589f26749cae2f985d22b78d7a9ba4f5743687f272e926a27c8f565e785d235e91525baab525d49c865e44f571fc90da72e926a08b9cae35e91526bea8f6065865e7e9ad2a72a47f372f98ca5c487f272e926a3a697925e89692213a3de37396ea3a4a97a59a4e9b08b92753a4c0961728ae60c7840e0e08e923a68ee63d5a5fe7af57136339cbe1fc997263297124369cba49a9a1a35c8dd672d97925e7979a765c5d2764c95e2e25cb7a5a822e72b99d27649afa72a85d23348ade799a9fe40a903a64c8e463b98ff61d7a44616999e270e83d22e45a1b436971272e926a6869e2aaca89f272b99d27649afa1748cd22b78d9e72a89869258bea33f900272d5a1baca971272e926a765822e5e796ea5a485d23348636a7fa72a59a902a3b9a99a8f39a19765dcae6749d926be85d2)) (q (ReplayFast.packedGroup 6 0x69d8dca85f84124565c2b1a48a4e69d97a21829c2a104a16170ad88e5ff89026065b4f09792056c1c9fa8885b0336e8da673452934a4818669e5a9f33783261695a7715a85526855a7327da431110c4424e2841e104934d69bcccab065a575409f0255e418f0a3818d1fecb221fe4187293856a18785b631684668a481868f35a1f027ab11063c18e1475a1b27a89f249a59e32548c0659a426b15e8269677cdbaaeca2be7974c97154a4ea32559db594a8ba5bf59d74bea2c24c259c727a8166964462f108a1d618ba4dd651e2c24be48eb20b88e9636c9e6651538333598d93f4d382b59437b0278fd10dbc37a0db9c2963cc95263c55f357c9ecd3f7c4623f74a4b1e78a49660c11a028413b31d813965cc82a8a9596b18ea409658c9d29905947369a38964ec9e665158eb377a069636c63ea72513b36791394e0cc76a7543db81b9eba0f6a1e9240c61a24052772a1a22947ccbea302a2224c14ffb3a084de2334f3b2ab82c9380c61a189938135bc1923894a4f097813a4a5468b1db98d9158dc2e33e41af0c7994104ec13a06b8ffa436825e09592764268a4e34c868a5e5825e1a4ac16b1e85625e8868694581da47a920a48a91be4568cd635b4a4f0978256426868a5e5825eb05ac7a15897a24a88fe647a929e48a91be45681e23348d6e482468b0978256426825e9ac920a1a49796033a48e8bd89ae2728c12182825e1a297a2293883a6dd9a821aea4bd304cc2ea168ddeb834a4f3608a4d1a2de3a4a8413b06b8139167e61ab0a413b0978ffa49d813a436413f9d5971504eec7a097920a097813a5e5813e06488aa4a3825e48a8d9618aa7565ff413f09782564f0942e4e78d961a2413bb1e825e04e92a25e5825e15886923f991f21828e0285a859e04f920e6c499866aa8c1227d8cd2078861e1af9f623c198ee8cfa9ba33e8f3a6bb413f85a859e5e586923f9860a47c922a07898ea334813e6799a7a35b988563ad9ee6a0ab6a623413f18681e227d8dae33486be04f8f0665ba33e7e4a9ba33e98d23ce9a65380c25e15882564f0942e4e793d65df98ea11181e2334813d04ed79609782561a4ac1650e93c24e78fe64f5977e182813918ac62a3658e0164dc35607e57d727d97d563ad43636b942d5e5c98630d816a81f9e2207086aa5e558db20aa53d308cc3630858cf2caaaed308e46230854cb5328f5d61fe75654c483b20e9b75113c44eab04c2330d816a788a07e308a84632c5797a118cb95e4d20e69ea67e6db57530109b515afcb3aa12a1cd489cb1a687517391da471409db7a67c831e652501368399620a297f13f9c97630ba499381cc6a8bb4e0316d96bd2ade35a9484a0b282a5ed1adc9ae272a891178c2265ea454b17884e50cac602858422b2c6838506bc25e4a590da08a81ae3fe832a0958549158d2266068562685462318b862a661454b6368dde261a4c2188825e15246233778692a6ca4d292d88b6097909a2a481920338a4e08386b62718f2a77980b10cac25e0958ffa0ca81aeb1e854b06486921a1821a15280d2426454b15280e50cace063fe822a097929eb1e82563608cca47d839e28381922d889ea229922a07886228df814629393c28c690264138c1a38da3f68cf8f8607e85a69f08ab601f83560ca878e8b14a4f261a59e033ac660fe8a4e0b24443110841e5f8454bb0592a248291be45692722d78b3a1524dff1e381f91c4c19ab1d468318b862266445d737f8e0206387123d1422b097822a4a3459fb28ac16aa9422b06b90121678fe645c975209788b608a96c2175987e18b8d96108868145ccfe65e5825e45c4fe716798da40446974e793c21a2e7564f546830b5853a937459f09790125e5859e06b89ea1a4822a1a5849a1a2ab069cf86811a5c25626192a23658c321a481928df814646f862e1088b265e493d607885b6335998e4138e368fd81faa7980824db86021a5a1960e486867868fe55e4c9869678d96b1e922a16d9792b1950135e5859e06b88b6633817a093825e404960a540953255e8d9618b84220598cd6663904e417a3f63c481d61af84927c69f1e3439f11633d79616781ae30c824e097960a5408d9618b957a335998e413a3f6a79927e91a5883059815654d57975e59881632e7564835883097928d5e5c25606b97963658dc24a8587fb4896ed5e8c5b61759a255e5d79616d979f09792295e5cffa06b825e08a92a2426ac7a447898683ea59e185ac6648a97935af92095d4c25ea4a527f18084e53e8cc5e29145e392284e1152c54a104a175167c59e06b9752178977e097927e097869237c9d322fa97923e8822a40aa35a95a82564c89a9e4e257930959439178d75206b859e5df95f2178825e49f45e309785e227a8692095849a50e93d64f08192078a31a8df904e0518e368cf81fa9f0ab260208ace0e4936d5dfc25609794355d4c692167ac855afe30a797459f1679693097929d20ee7566a0459f38181ae57c869237c883a097822a16796be) (ReplayFast.packedGroup 6 0x27d81666789b0e9d59b7111fdb7a6a19b169339cdd11cc66a9c980da9e6443727da2f9108c286108819610aacaa5b097ae5ec9d5e0c9ac765ea442b005924d108c016567960a55e960654c9482540864606686620c9ad2a5804407996a63623b8ab640a428748282864a843df582955a61f95790cadaca701a7566ce432730282910bfccd294d42fb19186526a8410304085b10a4c9f6619424f15199c5005c24e005425faa59a65005c25e005426b2fa8c060a441c707a89cd04ecc56997a3eeaec401badb9ca1005d07209780164a181c6006a6b2481401b2939206ac1aabe481ab06481a0fa185801a1778a4e363922aa71905e3c486be10a9159006c26a4818a4e006918a04e8552482413b482a2f626ba0fa18580ce2938d8e34c813a1a4922a335a9c64148f8a0bf82fa18088d61ad8bea98b89523fb42ff83e86163b88946984a5d50beca4ea7190523e28d8e0be988e18aa5ce734a48e71542fb2938c5627d8f6e8c88bea0a4e2223fb428748aa75647a425720e9b11071c01607191be1778a4e3158d8e7c09229071ca4e0058d8e4a182920a186820958f7293baa36ac181c666499be5f88cd62a1857a93141c71a4a4d229381c615e9159071ca4e071826b16d9229071cf723158d8e18b81c6413905e8ab8f1209aac6661d986262181c2687814609b986d095c0164a182560a482861a08a4e36381924e2936e4f585b6a71904e417a2ae3c4826a4d3a4eeb5c9096a8d89ea903854a18094350a1d1be095909aac1869234c8686293aabe188828616d9aaaa0f98290a1cc5636382850a4d1be00682564268a4e0a4856a47a42935e886822938c56363862e07190523e28292014a8ba251902232742932938d8e1a097a2315828718b81c64178f1209a9159071cc56363a9c6b60a7e66db8b1a0e19b61057d8ee6349382641401b48a91ea2938d8e9d59209005c25e00592a24a1a16a4814017097801600692a24a1ab06057418f8ac8fed057e5820638a4eaaf832eaa7a05205791bd063ca4eaaf832eaa7a0b9057c31e6aa828a60a401b0958a4e50e801a4e293d6187831e830867a4f0855282e414b6608305006c40610d9389005d286005a58232d401709792a2052ab0605280160068692057a4d2097aaa6293aabe07885b635b8fee25489ea0639986606920e1878dba29faaea1af8bea3018f063c28f0e6c48e368ab8f8a3cc8ff633886023278d2a2429aee4129ae2935814607ea4a21e787962e8418f186915a25499de4a3415f0978a4e052801a207815e63b981a6bd8d6e6be9a4e27a9aee0618f726b8415f052825e005801a4628a4e207825eaaf81e216d8d6e6939a1a063815e5f899d267099ca0618f7266f418f1ae832a2938da65a441872548a861ba882a3cb415f316881e057841261d98da6238602372869d057c61a1af8f023c18f0a3e2815e1808dca867415f3b18e9e186815e6239cae71d9c9e0a2a5ce756850e71585960f7a48d057cec61868c5a33498da61d926a720828a2628a09052c01616d801a095825e0648a4e4f08e024db8c5a154814ab5c8e265029096636977e24faca250b8dbaadf414b293825609793c2154938a16d934e0a2814a50b8dba6779172797414b095825e4e293c24d3828a1108a4e1548c5a4db85b60648b620529096636977e180a075052c28a29385523168256097909e07885b625e88d605a977e07189f63698cd200d826a31e8f023c18f0a11b84723b18ee638da33e39e818e14785a69e38cfa0c082fa24188fe0c8832629c8f8661e8dfe2914017095825e4f5ab0609799926aa862629385523169906006848260a84120a2814a6db8dba29f8d6e6da895227a99deaec81f2402900e406a60e3b1a2ae39f8c0e2fc847e92883020bf8eb60058285052c25e6649aaa60a828a1048a4e35b9b6a0528da61ab89b26dd414b6649aaa60a828a10486260528dca819414b293895247d9b763018c95006c25e46f81862938dba097928e09791ea6d3979e0618d722938da601b86ba10886a2097920a0149a1e2078a4e0979a765e88692316a4ce119890272b9c8249e9a1a49a8afa1db8a9aa50882a419892240c8b1a9788f5e3d88e363aea3f63d28ece8f3859a006818e1438cde336832207b815e05282921e8ac121e9506705da315240c052687881e25ea316051a1461828afa2a6ac92498927249b8bea532a231108c25e46f8a4e0979a76814920a097828a456418709791be097920a5e7861e6d381924a480520788a4e0979a765e88c5a24081866349a7a10886be3c08f063c28f5a38d8f8a8f29a5a935ab9a0519a6627c81fa020812a02d80d29d39a69061ca4e69d97a2187928e4198186ab94903097979e2409c2a47a41873c08f063c28ec63b98e363ae8f8a0615c2b1198dca857a0720e8a0e9240d20a47a8a4e240929d4a4c25e46fa41a293825e69d97a21879c2a70baaa61af8f023c18f0a3b18ee638d8eba3e2920a1878a4e3169292134a3ca6185c2f293825e))) (q (q (ReplayFast.packedGroup 6 0x45c32e184401b04582220068286b1e90dd091c65e14b41d77ce9731057c226188403302789faa74401b10a8116006994a63494ce6508c56641815ea7e819641390528ab8f8a91b85b225e82264dbab5296b9916a9b9135006c42a04581de07585b227a8032006960269f9cde6dc8166335864a1018226736943217f875e118a8f67149cce67a894e8de904e38da2ae07ea4a2231826e02086e62faa57a71c401b00695326a19a261928e76a7e9a82413905241585fe8ab8f323d982264e7875e118a8f66969a7a65b847a69aab6e6998077091826d006c95227a816691b8c160898f6a8d680760068c56996a9fa983957a6dd875e1189b5229e9b6d006e46e3da8f5a254960a165875e7389c5a17f8462a3d9cd667c8f7611e801a71e40774f5a9fa50e403310a81d616c89ea22981160778a1200583dea97847e1a7851e31589521ad9a166899a820628cd68c6904e414905641682268fd8f863e28f463fd8e4e18885a6911875e1188aca00c87e66969a7a01d9a6a973ab6e8b2825d1adc6b61d7a69627a81660938c169839b166b8829229e9b12118920d1afc22650c46b7093867708993c1075c42a0758115188c69650e41d743791ea0a1897a07585fe188822650c875ea2e8462a3d9c522ac916273386be67a462307585fe19d828625e81de07fa426a3d814675786221d7a8ba1188ab21a0a9fa4138e360e2808202781fa27c926d1a0db5260a8a861ad46230898c5617f81de07f93d6335a9fa41390528fd8f8a1689e8650b8622502a2c21a09815075d29619d828625e8c5608986f61d7a8ba075864aa7e83264149c560ca988d1bdcc5650d8fda4f541d76dd982a0759b5119dc28625e9b7a19d85fe089a602a3d943a015805267c84627168ab26249cd61afca82106a18d19ddcde25e9ce23029a7240d8f8a089a60250e80560149c5a3249891189c22650e437b027ab010cacf8aa9b41d7259ab59045c1d61e8832a04596c26349a861a885fe68586260de81a2889a3ba1579a7d189da1606085fe3789a7e1579a260788cd618fa31a884904e414845e858a3f63b385a60e8ac99045c1d61e8832a068811659b85fe04f8626040ac5e5ea857688946275ec8de25ea86be16c857625b8de604f85fe5c58cd6159a16214997a65ec8616197a4c629a8a7e29e8b6a59097568878972016a5122d6413f04f97b1045c1d61e8832a0688116652862619886761bda24eb7aa6b224099051bdc1d61e8832a045994a18986761988de26508576884990619186f519dc66206681a2410899e650896e15d86be16c8676b7d46f762da6b2b7a4677315821a6418de6343993eb7b991629ea3ca7d48f8a62da71a0369929189c1d61e8832a05781171a885fe0688116378a3ba040411716d85fe88985b604585fe379979209286961b1a162117866a2c9a21e2d680d2232a0ed16dc576770411773785766c585fe0459b790dec1a21e5432b0059a46005917e1e881d65cd89220059c0605481a20ca817a6f986be6ff837a15b85426119aca1899bd2adba53a6ee86fa6e89b3a1ba85b67d78dde6fe462700585426b29c066f986be6ff98c266a9b3a0788cd6191a1ce413a3f68ab85a2124abdd0dec016701832a6f986be6ff81a205e81527d29d123779b3a6feaa326b2819a31a837aadb9bba16dad926e845b7005826e3daa6b28d6998e66a437b31a819a0059bfa7019bd22c89f428ec8b590cac0160ca85761509bfe1c49ac90cac32a066ac760059c0628381526ff896e315837a6ee89f26ce81e233585b66e886269ac99aa995904e4148e363e18e2a07e88fe763808206d8df600da775189c76a1dba3a26f445b733581e227c8c5625b8152005a6b266a86469959f5294d904e29e9bd238d9bfa03481fa21faaf50dec9fe0058b02027ab6e6f49b3a16d9ba21bd837916dcc5625b819a00586261f3876a271867666a820e19185b51f3e3e21f387d26fe88261b9a71a29eaab50cac0160ca492307581a2b23490b2428b262c899a1242dbd62ce99ad1e8c7a247a483b37aa5d11e8c7a210a883a447490737aa459240c6469f6483b7e582851ffcb060e347a715b854260647a3075929e4a8a54e4a5479716c817a0559f551afcc5697646af3328cd26e346271c2870e3f09bd116dc0b6189442319196bd075c422075842a16d862f378a9790fac41a0fa41d7108862e10a861a59b97b21ab85fea3d97b21ab97aa31585fe5b096965c59d5e335a65641390528fd8f8a0759e865e986225d5a2c21a096411adc57288546af5b0813f04f96ed1a8c66217f86c5057d94a64181e2057469f7379b7269fa7566c344d315684d11a0dfd2aae462f1088016567948253385feb4383dd18acc56995a36291b46272ce87fd188c9668f28a7a1248c8d16dd94a59b9906078acaa057442316d8421187c1967e0461bb2a8285177c19ab4a45b710a911e19a85260a145976de9a8615eccd23de456b19a8525147c51e6899a1669f863e154cc060a4451f) (ReplayFast.packedGroup 6 0x5984a6118d9261549bb2fc89b9273cd822734e7bb4f969539cc25a08b93012d7c97e8d08b5d397ca2600599a938ad1ce46a8db246f4e03a25985a6244dff3978eca66a4daf37f8dae370988d37fd84636a9851369d61257f8da25834d87692960635e9609360cd82a4b9cde35e9cd9360cd8636d8d9e7384d573558db63679435355da9250c4c7b31e99ea36a9a0131ecdb636799ed2fccc7a2fc9bfe36b9cd92fccdba2fc4d0f825a10a0f2a2592bbcaee36b8dc24a74aef4938daa496472f4a3925236692ad0b1c2b2b8aa0750acc72e0ac82c67f9472f76d82ae77d47274aa928e36c92510bdc2f61c943d77778d0e78242e30f582e288582ae80247271cb9e010bdc7221c99e050aec2ba81d40131cb80110b9cd562bb8db236098910b8e8220f542df0b7a00a76d82f67f942df0b982de0b89e05363d7da5fb8d9a5f84d5f47491be36691a90b9e2160b99df5265c9965294d5762398aa3669851343c3ca7724cdf22c8e710f3ccde0f3a09e0f0a115337e10689183ca82442332608231336ec6e21d80e50f5e09a7dc82e281d43cf0f583ce8104a8ba088a8932de16281584fe85144a31289f11325c1260c34c8f1b6931131fe10a0e8a09531ecdc2b0b4c0f879a0061289f4d2fccd9e7004bdf4e5939235f938924fd2f64bc8d7e4b9490301b86ba24f840a240493fb5d93fd248c93e24843ab0ea9ea60e89ea10eac3aa7bb4a73612988636c989926eca7226e9cce36c9ce51bbc6ee61186ee6148da26134ba3511944235f942d2dde95e87a49bb36f9b0124bc92e26e8d5d2dacd8a5f24b0706299692b2e8de67e48ff62688fe6214ab730185b128dca36b5e9449262c98a5864a9b67d99e636899f929cec2e6fe4a577009c166fc9bae6f78c7e6f14a4f52599f2a3599ed282d42e50f8d8a51149cfa4cacc2a1f9ced26cd44250b8da250f46ef1bb988a36c98a1265d4a235f94a9262e77e580493f24f944a36f943524fcda636c9431248d3fe4fe8da24fc4903a3499b523fcd7e62746ef3698dbe623404b7eca0560aba161009ca5600986ee3c780491d3cbc21d348cb049a8fd113c44e21491b1113c44e213940d113d41e2169405111c4461139bfa1129845111d42e11193f11f9ca4200447d32cf8d5635747cf86786831a085a51e8dc2670c884a71946a76de9b1618d99f11a7d3164ca8a7a4c946830e8a0a106bdb7206b99e9188c9eeb0e432b0ca8b75186d5d251da9fa55c45b75c8a31a5be45673158cca914456327aa41e3dfa326390903607e8996aa8451f07889f68c6904e38da33e15881f911fe31a63da9fa59743df332894e643990a3158a7a9144327005973a454972d057e31a18f8bdd04fdb366d08c066d1401b006815e045813e6a181a23528016691ad0e1b19a163188016691845e7c09a2508dec4e5e0413f05781520068116068816e7be9ed5045c01a005813e04581a6691413f05781a2006832604f811608483de05e815e0548222068801ab7d82360ca9f9e118ad325e9840e7c743df0c98116006821204fac5e08dc15e068801a088adf65c597aa5ec8c567c0ad0ab4c413f0c9815e05481a2006823605e8116084824a1888222118813e7d2854248386d67c7840e1174237006815e0c981a2045a3ba16d821287782127ff8236345a23e0d8a17d0cac222159411704580190c9c47e006415f05791e90a1c32e0698611057c3de057ac7a0a1415f05783de1478326a2ea5be014897a1a94327057842a0f7851e186a8f6ad492a2006acaa757832662299ea09c84027ec432731583261a784622ac86828bf9f0241499be0ca97e11a7db767c099ed147c61a0f7815e4a8801a1a7ab066d5ab22147461b05783deac1815e10a83de0a1ab52006832e184821211892a22ac86d6197861a7339c526228a82af5461b315a80260a9f025f8451f60a851e60643df057842a4a8801a0f7861a58087a2b439482a3d957a1928cd6540a9e68fd904e663a9ae57f47a355e8cd60f7832e18484627e7904257f95027579482b65a379186d57a33581e23159a569ac865e520864aa7e9d3e0c9904e581a3f608485a68608332800456ba3d9501095c11a0c1415f095856ab1e815d095c01a4a8842a057825650c93d63159f021e59389095c226095415f057825715a87a2b1e825610a87a2378801a186832e18880a20239e767a0848a78d47a310a82864a8801ab2a97aa31597167c096961e5c65e14946b70899435186c61a10a46970788785095c56a09592a21adac7a1a546b7089909a10a801a1ad861b18696c11adc08e0cb861202886b5095c42a4a8801a1e59cda315832e6dd86120959f02a3d99ed1e5c42a4a8801a0cb879669f8c561849a26078ad1a65ba8f60a147974a882864a59c460c946f71948e0915ad2e6089948215a842a7e583dd15ad6024a88c5610a801a0f7856a69546b77899e7a1229e71165cc1e57e961914bd462996948d147c1e24e044bb68e86ea68d447f0cb8605097cde230b84b9)) (q (ReplayFast.packedGroup 6 0x467414b12c80620d88b02052806212c80262868ce20d88b0201b80028b883f219f81e90acc6da3c440630ac86da12c86fe01884460bd830e0468f11111c00a0188b5612c86da1bf844609583a9111ce663c2a53a95ca85a3a399aa667999a669ab968944063018800a00986fe1b6a52e91783ee11181311bfc36212c87b61b6802600286fe225a7522d283aa46a8e8e47146ff12c81260c144a370d9c4e71b882a725444331fa189104c2525694333232833236dac590ccd3f236e943102accc22d5880e39840630c2aaaa0c14027009830a02a40271b684b201880aa0c1805204984a200995f20d8800a02a83322c08a9e1bfa85a78680622d380d60cb82a61cb9e1605b84121ae8b8e30391dd018c6da01843cf0f38ba1018c4b200995f20d880622c080a5018c36202a80260c28b0e1ed830600984a201b844202a8a9e0cd872e018843e2188866b1e8cb66b844a30098c8d104e0567ad9fb282f84a228c43d79af9a8a6a68d9269f40ab1b680aa009800a0d88bf257c82e27868b4e12c80d610440ab00980aa1b68bf10bdc2f62e38b8286340ab02a82e10bde18a2e1a2550b9dc221e840ab0b980260d8800a3308b4e21e86da2fc872e02a8e990b9c6da0098bf20b8836200280262d38cc28a884422fc82c61d38e9a0f580ab2e38049009c6da2048362002802602a88820e240ab2be892d009c92220483620028bae2e982e601b8b6212c9f9a0cd811a9b280aa240877a1eea0567eca1861c880250b9c362002892201b8ba60b78bae7e683360c382e612f8af62d786fe0bd983a61a8d9a618492320489b20d889222bf9c6a12c49b30d889222be800a24bcba60b783160b94923204892266084b1248c06e0d8800a2e982de2d18bae0cd830e0b98af609048532e98309204c3620028ba60c283620028ba60b882e62be806e2bd8bae0cd83aa3638b4609044c32a982e23604447014a701110ca0ab1593f23659439107cd7a6a143d73ad88522bb43cf2b28d92110423f2a58bcd03acd5626c40e30058e01002c23e12c800a03883ce1b680e90f3ca963258bd9038c6da00284b208f80e203ac25610740e300284b2038811e03aab620ccc06e0cd8016289924d03ac0ea005924e4958da249641136e8882a6f440eb12c83622be80b1038c3aa0fe8f61002c6da00280e296e81121c940e3044800a12c836203883320ac87ae1ed83d60ea83ce19c80e90f5c36212c87b62a68b0201b83362db91c5038c112002892e28684b20d8841e26ea3aa338903224d82b28b8881208180e1044c6da044433319b83f5044c00a08f81122a5ab3e0c383d60cc80623d480e50ccc3aa0cc43d70fe9e3a0188f5203841130d884460448af62bf84c2248abbe3cb411311184b208f83629b184c224883aa71a8f2e0c383d62f08112343444708f836212c83fa0c19c6a2bf814910ec44610e400b1b682b200295f212c83622c087b601b83361cb8b6f2db8b8e86542b302984b1002c6da08f82b2b0c80092b2d45236a844129ccaca29c8d92b4d4a7367c8daa6824a0bb15942d232d3f650f8dbe50b433396e8e29000dd2275d8332000423f1b6823d1bbdd2e74882ae762448f092960911debce36d8d8a58544472828d9236d944d110d43a50b8d7a50d443b9d1943108fc23e10e8a722fca5ba360443b12c823e10782c604687260b883622a9a5ba104441f0ea83fa37f44130b882c62328e9a012844610e8b8eb1588522c08eb508fc23e104841eb748f2e1ae9149107c23e1048c8210783622bd8afa01b847696e8d8e0ea811e2f684420cd44773ae9149110c4be0058a92611983e2119839107c476b7486ee0ea8f2e2ec8d0e33683d63c0841e1108db24d6441308f82c63d7848e38a83aa3cb811a104ad6d123c36208f848e0ea8d5e96e8f6346f91aa36f91c93d7c23e0ac8e2a3cb841210590893cbe05682f83ca86542b30d88af62be806e02a834d08fc3620fe82b2320823e035811e3cb91664528db24564f2f2bd8afa01b8336090c016610423f0ac83f63cb82e619fa88e090934e08f9641090cdb209093592ecc8262f68a922ec4f2f0ac8c8211de6ca0d842b30fe82c60acab8204684753a6e18a3a6a0950acc2b20e282c60fe88830d88afe71a42b30d883fa12383f601b834e0acac6e02a888221a8bda0388a9219f8009123caf62be806e0d382b204680a90acc2b21239f713aed15a36f916137fedd63998dfe96e8eba3708d9667c4f1f0949505309c25a4fe469b31a8cdd0d8c6da1a6a266867801680683623094f130ea8f09128e1461289fb13c3c22e4c94f0b00599ad115c0164fd404f0ed845601343ab0eaae153c1c6725cc4ecba33a8ca3688ec93c0c10e4d14ecb35d989134bc32e0284c7b0498a268624a9b31e8a9926ac9aa34b4ebb66e8d9266a4eb771f9bbe3669c6d3a7dbc66ee8da26f04e034fe940236293f136bc01666a825a4e14aef0059bf923fce0223f47272bb8725360c016612984636d984d29ccdae29c4bf3) (ReplayFast.packedGroup 6 0x3b98fbe28a883e14990d61ae86d21bbc0d23f0893a08646d35179ebe51946bb5549ebe53d467f16b86ba19f90e11aec95e439467f27d90ceb1c8b8a40f8fbe28a883e45b9476b0d947914ec22e14e463391180b60fc453b06a90dd141c1aa0b785ae18c867ea628506560960e522950a14e8672aeda716557450727d8da2141957e51a94ea2b8ac0a10380b603495762ca883e1fd45073688506521950619cabb69c5920d141c95e36889f6b1c903e3ef8a2a20f8506a659f91141d45e14194f919fd57a57f96025208d9e19cabb6b02955a033a716540463306a822ea62957a57f96025408d9e164c6427e441ab06a82524a743e7088a7be5eb41ab09481aa088aa2619c911d06ad22a17d86321de8b120b78cd206a867e73383e68cc41ab0788aea16b8d721b0a9f640f8e3e9bb81aa164a22d19fc1e217d877a2c48aea16b867ea7d903e38fa6ee06aa23d19fcd9e2de8672aedac0a6c280ce2a6831e18da12118cd22a18c92950f9ebb6b029b0e02d80ce03499ea06b9c9a1039ebe18d8b2a0f98ef118cd26e18c8d7288085b23fe862118cc22218ca98a4a381e227d86d618586727d8969518ccd9e4a346232a8aa8214ac2ca45642df17d82de188aa010b7c2de9d882de17d852a1de80ae18c86ba376809627c86d2281895e368825a74092d20788cd2a7da7b67c9902a4b6867e4b846d3376809655e832a962abb619c95021b4955918cc2de18c86bb1c1960518cc2de14a85ae18c92ea4b99d924b4463318c82df14a809617d877a02b82de0928dda094832a962abb64f586724e286d24f042df14a809617d877a02b85ae2c4824a03a9fbe0949f6e2b793d6078a9f640f9e7e38f82dd14ac5f614aaa0217d862214ac52a37686ba1bb92f24b992ee4b48da231b92be19ca58aaed92c69c592cd1bbc6ba14a825a0238dda17d957a0ca8672962abb6540955a02886d30c7863679346bb14a824a0948dda50c93d60ca8672962abb64e293c20c7855e18da0f119fc4721da8fa914ac52a17daa0217d86230929e6114adfbe14a85ae188863203a92f24b992ee4b489f62b8895eb1c8cd240f903a3ef8e9628a822e8f1883e4af92da4b88ffa3f3874a4b1a336103831e07b838118cc25a4374623094824a4264553af785b114ecd9e36a960114aeaca4b7424f316824d130d20e6ae8a7a6b444bf2c59e2d01cccd201c44b37bf8f6911cccd20788efd081cd7a081445b318ad8d114c01670544470059bdd110cc06279a66614aa78d108cd760a443d39498e0a6b443c36f2a31a6af420b5c7820a5e643632b88aea5db433734f8d423328cd63189ab10ccccd6169430f3898fed0bdc0164f442e301794150b7c1aa9bb42c733584210afc90a53f42b38c7ac39090c242a2c9ad9090c632090429f5648ffa563427f2c68471095ccd67df424392a96d908ccc5a941420b279ab25081cade18841eb2799669052d3fe1549095044d5ae56a8552566410f279aaa102edb9e6ec9baa6eb89e63018952910404f254856500ac002783a19e82882be1b6801645280028679e0e04380020a9a19e783a0a2013a11e00a800200583a211480ba3ab8a2e396827e80640bb3a9829d013c002234404b12f84623b240278049e9a0f49f8d004c112211882e6e6400b550953e35f9531000c02600280022cf8b420128012039404b00283620008ba60b880262d080122cf8bae2d883aa01293365f897de210a18a7b0a256801833682580ba290804e36f8a89012c36200088520024013009800a0008b420d88ba6012801212c811a0b883aa5f88c7a1b686ba5f6401301280f2009800a0008b3e2d083622eb8ba62d882de05281eab748442081806e7e68a26611aa9e8159fb277a8a4200442072bf824107ac2de2d88af62be806e7e683366108a261ae986e61ca0567ec9dea20a87e5052c02600280020d8804a2e982de3c186d1012c02600280022d083622eb8ba61b684b2052811a01683aa012806e3978335012c3aa03c8b620cb8afe012801602a414b2e9831502ad99eae299a9012e18a7b0a256116a095000c0021b68725000c0021b684c208180aa0d880261b680029178c660028cc225f82322d5804a082a4fe1bb81e9012c14a0ea938e012423300986da02aa52e12640ab02a82071b680020b881e9052c3aa5f997e237097d902ac36200986da00084b29178ce2002814a081811a0fb80aa08ca2d5081c6da0ea82060ac8e8e46a420700086da009a52e08182c6688a701052c12605282c694b820508cddaa9db4207005a88107ad14a4578dc2456414b3f88cc1000c6da0008725018c01670240031bf84b20d880622c0814a00082f60c399820ac40030188a0212c80262868ce20d88b0201b800a1b6814a000a2e21bf83362d58d221eb81ea20382561118aa23998332aefa05682f83c28608d5a082820608ca4fd111ca1a319a45e32b8e6d07ac00a2d580263388a0234886da8a883aa20582b22a8893a24d8b8e30ca16214c91aa468853a)))) (q (q (q (ReplayFast.packedGroup 6 0x96f97ce44d823a15696727b296651bfc5f6644462317dadf207f85f61bf8dda188ab42a62ab06876822e44d806e74598ed1bfc622a5a822e17d806e64198ee18e869e97da5be44d8ab25f3855a88e86c288a469f051816a93d85b1188c22e17dae25158c22e228400f003923606a856200386221a7ab0647386bb03091651a7c1aa158800e85a912d19fc25a5104563003856209690a9188c22e158d29e003c56200392969eface50eec22e0ee4563003923200381aa158867e188822e4a989f6b1c903e3efa3c644a8f72499467f158800e09690a5188cdaa4a94563003929514ec55aaa6426b051816a8cd85b1087c9da60dac7102fc14605a9dba16c400f06a800e02f8dda087826a9efab42a629716368856205a853a16c45635a196d696f9d1658c453b30185ae05184de870856109ae7be9fc9715087c0be376800e27d81aa078821e9efab42a89a98a185826a368853a16c8ca2075453b2578da233485ae301a336aa8814640a903696f8ee63e29732173a4f25a0426ba628cd25bb96967af8eee3e2a32609a85b23288507030973109ad6ee301a41e051a5f696f97563269731087ccd207880be00381aa16bab429ef821e368825a4c2adbe39c9ebe18da9fe3b9931a40a9de20438bea031db0616c40bf06a80c602f922a09a8672064821a3dc8e2603485b2401850691f426b00380c606a80be48a8da227d85ae5c68ae2a5a96d6316826a16c816a328a5f658c964a405970509acda23018cf28c3903e5c1a482abca5f502fc1aa16b8cd209a80be0648e2616ca336141c146ac340bf09a895e3688cd206a80c600389f616b80be14185b205a897a328a5f65cc964a14e8c5a92b902e4038bea8cfa39e0d88cf914ed20e5b78ae210caba9141c95e36885ae301a336aa8814640f903697da5be3ef8f8a5cca4f2322920d09ac1e206a80c627d85ae087a4b285a889e26b826a46f928e48282af18d9001087c00e44740c7031922a03ac25a42140c700389f606a85f616b8cd20318a06368895ea5a821e16c88a6301aaa203a825a40a903e3b984723efa4821da8a2a22f877e0ab9ebe41e42af4c293ba92c80a226b9961087c5ae2578da227d8e26064825a4c9ac722e2903e4c68fbe3fea3c64c54163096930903ac95e3688a0633489f62298c068cdaaa2096814640a903e40d84723efa4823e2876a28a88be20986e603a8c5a93c902e058a4b2064821e02889ae07287c62609c35058c69e97e92f903ad20e4c2883e08793bd031c00e06a85f602f80ea03185b238981921418161031c0c605181620ab85075e99696367843f18d9f91058d20e4f09986028843e023831e78f40eb06a800e02f89f619b816216c816a38986aa06480ea5e993225bbab2640d903a3e28ff6141964297e975629e8862af845079738a7e5d588563fe9769058c66e06a800e02f8cd227d85ae4828c5a03181461aa80eaaa8844240d855a3e281620abc192072898218841635e9964244ea5fa5d540eb35c8d9e35897a6272a4b1031c1e227d85ae93da41e03a8f7e023a97102fe96a06a400f06a8506003822e02faa26185adbead09aaa664818a058814605a80c616c41636649aaa96facb260a40c707785ae9078f6a3df8e4639082029bb80b60319b5e3f59b6102fc22e24a400f08b850607f81aa003adbe02f8ca25cc814f46f80c30c784029dea0ba0aba03902fc50606a800ea898616b6fab4233481de28481fe27d85ae16c88a62548c0602f818a31680c2051a5f696f973205399be326900a11c8f828fa876a1c2a63a672414f7afa3fa68440c33018cd227da41e3da8f7e8c98ee63909036169a85e07e40bf16c8c0633499860c7a9e63bba326907814696f97321008c3e834400f334850637681aaad0adbe19d800e16c816a38986aa24e82264e29ebe3bd8e4e91180b603194261f486d5003c63a3348a1227d85ae2298c06089909e4e2831e7af80fe3bb8ef63b9a326393902a907a44633f814e05880c203180be2ba8ad6003450728e822e33481aa14181fe1ae86fea5a853a48399e619f9ebe16c8eee3288ece684973114ec53a06a46ff3348d723678a9aaca920e7af8eee8c98ece684988696f8ca2051a41e16c46bb06a850607f866ea628d72a5a853a483863a19f85b205a8ca297d97322ac9c4e156927519fcc5a16ba4f61108146156a5be621453b17d853a16c816a328a5f618cd732164cab20b2453b2b8a4f6051a5f696fa8425cc8ab210c8b0a86d450708b892a06a822603a942e14185924e24507334822650bac1a40a8e4619ba96a18c93c10b7c9ee80341ab06a82de17d90bd0b7c25206a85f646241ab06a90ea06a82de141853a19fa7be51a467f437853ab6f867e9ef948919fccd20788dda27d85ae368aa26185866619c945e1b4a9fe3bd8ee651d8fbe40a888a0438cfa16c8ace3fe8bd651c8b3ea15947914ec22e437450706a90e20b781aa1418d7214e90de19f86c216b90e625790ce27d8cd2b1c8b8a40a903e) (ReplayFast.packedGroup 6 0x9a8721044df9265540bb094800e0ab80ba0189c12568aace3db830d02ec2ae0948cd200389ce27685ae228863e318a31aa13904e416a33e3efa72a1d385060448f726eaaad235b80b9044c00e16b95a60a78111228c5ae706985656b8c5a15684420c3cd6e3fb42af094800e0ab806270495a218f819239d830d0abc60e0948cd200389ce37b89da16b925e18fa31a413905a8cf8fbe33ea72a1d38b7e14182ae1a1a1a91d3c9da28aa34e2579bee35b95a5141c00e27385ae21993ea4fe93ee3fe81490abc0ce0ab89462578ee256942af31889da41188263d3812e027ab9506ac25a4f341873348fae3ec8ee68d6a33e8c6ac727af99fd053ec16461400f005850648a81aa06185f6003a986141a98e3758c2216c84de319814e0aba03e98facf50abecbeb1ea9862fa9e9227a81e20ab86b607885ae19d822618e942e40093890abc5ae5eb97a65bb82ae5a5414f06a818617d800ea618506a6384deb2f8dd696f973205384a5141c18600381aab2f85f61d38506210c22e441450799e8c6680facbe37584a608b850643e474f061800e06aacbe1d3a7f21d381aa061800ea618dd630885b2a638beab2f86d607889d217d85ae1858e72096822e4c992fe400932d1d3c1aa061800ea618dd61378c66261a5be97d96e9111c22e096906d061d24e06181aa1118c663749ed2137a32a12a4187061924d1d1c40e10c97d9061c18612ac22e4424413252a8c10c6c22e5c04187960924e06a81860648c66261a37e1378cba0c69186204431b06aac16204418706a818616b9bfe7059ad2702ac2e6d0831a66c863635b9bee229894a2e284aa613841a09693fa3dc9baa2a0841112ac25aac193f90c6e16a30941ab23282c223284aa9ef874623281aa12aa67a9ef85f60c69e6a1d39732210955a9439501210c74e5cc81aa99e8c6698fad320c7840206ce0ba06c806a775474f06aa67a094973208b945e943946512ac4aa1d38747132962912ac4aa232874e17da94e24885f62c288a112ac8ca06a8dd6aca88ca17d892a1d39e6a094874621084a91d3c74e2324937521947a24bcdaa1e8492b2328923a6381a9240eb361d248cb30a924d22fc0b60fa4807216883e201958d220c25a28a92d620f88078f09595188c83e2ca9dad104c1e233489da281885a8f1a9be3eb8fb23ee8ada2b48ee611ca33e3fdac2a169a78e6338b9e2f883222c7431b0c68412199880606a44470619255104e702960831b0c68d72104862206a844622088bd111c1aa17d844622fc4ea44748a3228960657fa95a54048a3b4c831e2de879a2b8a955111ca9635ca2f216c8c6601ba73219c89ca35a8b0a1118b56a7c91be48a909a48290de4a786360559fc9188d24e104c31a10481aab0c8621225c252a4d4883319add9132c252132462318882521d1884336a881f08b9485188c1aa19c8d6a3198d729cc89ca17d806e2c284462d5a9f218890e236a90e9188dfbe36a9f6d111cc669cc89ca9d09d41104c4120c6825256a8daab0c95a1104c186104431b0c6844606a929e207962a1888bea375a2f216c89e616ba78e40fa4824378dd68bc8551207c6222fa8dd68bc85b22798c66a59a6da16ba7323318cf640fa4822318dd68bc85b205590dd111d24e0c6c31a11181aa2079e6a21088570948745210c2521328dd6a62ac3212a481f111874f7c881a9188cdd68bc9281132c22e51a44ab08b945e521843e5194447183831b17d8c29061c01631d800e061924d00fc55a9738a8600f901a39f830107bc1e233489f63d541870058c761d3831a465800e277822e094825a5d095aa4ff8d6e6fc8f726eb84aa289ac2e2079a4e1118a563a7870e07b81868cb872661444ab31d800e08b974209495aa09693fe3dc9bae2279ad63168d6e1d3919627784aa703885a29ea69e156ab0661444ab6eb9bf209693fe08b97422079a4e2959bc607ba5290c6c0160c68c760038ac10c6cc7600384ca6d98c76003874e45f8da227685ae09693d22278d6e6a8813e6cd8c5a12a9822014a5be0c6814629aa60d12acc5a36889da257855a93c993a90f84aa40388261e4a2ae8cf9b2e0278621132cc76003874e45f8252434825a3348da227685ae2108d6e422889e6b18c068cdaaa2051903e9358fbe9209abaafb898e8f186e66af84ca48348430968841214cc5a3348da2276895e4258c068cd8442aa8902e051855a40f81c24d18fbe920805e8d3a886afb484331681923348da216b8e26422924a8cd8442051855a96f9149205c25a0bd481309690891fde64e77847e709693b11f4c88a62e47b722989e63e147a3276ac7220fa9a11d3c32e003860d1cbcbea6c1973d1c9ca6a97546ff2ba809627d8a2a3ec8f4a8cfa5fe9c346232548c068ce88bd003c5f606a800e1889195031cbea30180c5188c5f6464862217d806e1bf8dda46287269efab42a629176595ab0674591351c9e7be09692fd1bfc62227d85f601b918a1bfa96a45d87221a791791c8cc5a01ba5f6)) (q (ReplayFast.packedGroup 6 0x2e800e044acaa0a74113003925d02ec01600380ba044815e098836336a8d7e6e1426309881860ab85f6132979616c894a2468cca2768c6208b966269b902a40fa35a3efa7e234da3c69ec970e2c6970621a9709098d23a48b826247f43270949545098c5f62768242064a89e8ca979605185b2252917a69b902a40fa35a3efa48277ca34e9eca4a2117826220986e608689ae27199821f1921d090cc6233289daa0a9a6e096902a40fa35a3efa7e277c8d368f1825255d8b1a55b92d221e83dd057d21a044c0ba0448242057832608b91250d5c22ea0c43270578d7e17d89da16b83265e585b22528b8a007a712b1c87a240a903e8d68fbe663a3c608b81625b796e25b9a3b65a0401f2768d7e8c6904e8cfac3a2b4ac7218f8cd22528c62411883e219a84e2e28a0608b801e599ae1e4bf43270c9822ea0e432735fa31a413a33eb1c9e69057cd7e17d89da16b815e483a31a18f904e4168e368fda2ae8cf8fbeb0e831a8ca979605185b2252a34e92888261b987922b381e20cc81fa02083561f599250c6c252438415f17d85ae0c6a32a5e5814616c894a2e2815e16c894a8ca8146a2781922618d7e276825a45d9a6e09587a240f845e0988fbe920821a26b89c68f18a2a928998220986e61f19ade6ba8be64ee415f2528b8a35f8cd22768a06318a31a18f9046413883e8cfac3a2b4801f8c6904e8aba4a21b7a3f638d905218f8c6259a8c1a2fe88a633481e205787b607e833211b807e00785d6387431b16b85f60b8825243242e335f8cd22768c628c6863ea13904e8cfa2fab1ca72a2fa825209694c252f92c2221876208e4243090800e36a92ad090c00e090829f08b9131090c00e4ab800e485800e09085f6096898642ba5ca3b891d210f8239090c00e752411302e800e37c95f204482425d1a7020b8829ea4f42e308b96d90a7ccd227685ae318a31aa13904e8cfa2fa2faa46208b972a9068499044c00e57c8df202e9252497811248041ab3cf8f95044c1e233489da16b8c628c6863e0949152413905aa13a3f63ef8332044894a1d28c220a74113276a33eb0e8aba8ab8e36a138a06411883e02f8c22064874a8df87b6051807e38781fa9288f2229240bf564888256340bb02e80be04481aa0abc22e5c641ab00389ce061a8fa17d85ae094822e33289da598946a9fb9a6e09aa5f626d418708b9725044c0be02e831902fc0ba00389ce27685ae04485f602f818606a920e8c6904e094a33e207a2fab0e80c6144822e0d841ab25785f633489da16b8b8a06aa7121e8ac7240a903e8d68fbea7e9f3e8f196e25b98b1a21a96dd06ac95e3158cd2276a31a18f904e4148cee411a33e3e28c06b1cabb216c9e6a44d8ca205a80c697e844d061e7c6b31a31a413a33eb1c911902fd8b202f822e5ef40bf17d82e26548cd20618ae206a80be0ab42e308b96fd0abc95e2769952b1c821e40f90363ef8f8a8f1abb2070973296f82e106ac22e52441870689e31044c00e02e824227389da16ba7025d183d2413a33e8beab4e5b6872e0c940bb00389ce02e811248b85f627685ae094818633281aa315895e0ab8ae2b0e902a40fa35a3ef8d368f18a2a2c688262d9856616c8d6e95b8b260f7d57653aa29e55b42af33289da52e819209a8e2607285b226083de63f41ab560990e6ab9a6e096902a4f7a35a9729df266541872769ab66e3958a316825a06493e6389a41a16c9b5a301a30d044d21a02ec252334800e2738dee27685ae02e920e04485f606181aa0ab830e315895e2e2a7d208792ce4cf93ba29f80c640b42af17d8cd216b916e0ab8c562578b8a110ac721e8902a8d6998e34d997e65e8b1a3fc444317d89da52d98e63dc80c6b4b98e10abd8f6095998906ac9da55998fa6c8981e06a8f722b88432aea9ae5061c5f648385ae0ab81860c38c56257a7d20878e2e7c0937d0c3c25a4f1418733489da16b86d6117998e413905a8cf8fbeb1ca72a8f181850abccd25599b2206a826a96f411327685ae5529ada6b4895e1f98f7235b84c21598fed02ec252334800e2738dee27685ae02e85f604482ae1108c628c6904e8cf830eaa885b21418d6e7ef450731885f616b823a45b8d6e7c08f1d0c3c7220c3916e67d4443585989e73a81926c6855a389844216c42af0aba31a41390528cf8f8ab1c913608e9376257abb10abc2ae2578506536ac720969036b35935d141c95e334823a45bac7240a90363b98f8a7afabb25fb42af27698a6655961e62b84322b88f72b119c61044c9da16b81120ab8c628c6904e8cf85051d3cd6e16c4723096943d141c5ae17d8cd21b5845e0c3aaa216c8d6e7c094d10c3df0265342af334961673a826a96f98bd044c5f633489da16b811218f8c628c6a84e413a33e8beac729ca81864dd895e41188664b080c64da418717d85ae061aaa216c8d6e5308ffa52f41876478f72535411304498ae2578e2e53689da061821e8f192f6b4e9415044ccd207f86d6185845e044abea27694de) (ReplayFast.packedGroup 6 0x525845eb71403b094803a00390ed00ec32e18380ba00e815e094856608b8d7e27685ae519863e8c6904e416a33e3efac3aa7d8ace51d825a4afa3e651ea85651ca9523fe948a39d85b1159c1e208b8d7e16b82525198786517415f00e85ae0578252126c46e45b8e1511bcd7e9a69f02430415f00e80ba16b8dea38b8dea35f8cd209481e2057825a4b387864b1443f18f8646539415f07886d6185845eb6b87868fd904e0cda1ce2c68386555403b02eacaa05784f610f865e094843e078822e1a48d7e33489da16b848242d948a315895e09692be11b85b214d947a1268fae3ec8fb68d6a33e3cca54aa3aac3aa7d8b1a1f88b362cb8bee3008ace51d8a3e2228ffa3b68f1a2f4947229a88369a79a061cc858200e86f114dcb46af1449ba8ba85651d8ffa51c446f2578d7e2768a06229810e40a903e8d68efe3efa54a1da8a2a2e487de51e443f08b8d7e16b82520ffd45e7c39489091cc56b46415f16b8deab7d8e0616c9e42252825208b8dea35f8cd2276815e517adae3bda3f63b98fbe413902a28a8d3eb0e882676c415f185adc502ec0ba4a7815e00380ba4a8415f02e815e091ab4e0059735091c246126427f97da41a137a461079c18a22981e6253870e3d18f9239287ea911424717d815e33280ba0038d7a11b8dee09f82466419b7210f9a6d091cd7a17d85ae091966e650864aa7e842241380c68cf83fd091cd7a332825669b902a8d6a31a14d864aa7e8d3a67a9b0e3148196091453735e9a6e40aa35a8c690363e289f65ea96ee1a7819614da4ee16c45373158d7a16b804e44e8a7e5d5a2ba59045078d6a9fa8cc446f35e85f605780ba09f846e14199065c59aaa8fc9a6d141d79616c85f64628d7a3329a6e40aa35a8c685065bb864a3a1822634f9af64f08b1a0358766aff9ae21ea9aed09fc15e02e962a17d815e09f9e690ffc206648427f02e815e07885f609f8d7a3329a6e40a8e468d6a31a0ff80ba192911d0ffcd3e34e9e462c68912144865e0ca83fe02d80d60809781144d6ee088955909fde6a35e8256b4c415f02e928e05780ba10a415f05780ba00385f635b85b209f8dee38b8d7a14499066649b7269b8b26a789029144c9e635e8cca16b8512ac9aaa2650451335e902a8d6998e46f427f05785f602eacaa09f8512972866a02884da4628b0a18f8f2509fcd7a6419aaa69ba31e09f4513b2a8d6e16c89e617d8d7a141904e8cfab264624507663a31a661415f02e842a057849b02e928d057c15e126427f35e8cca31882d69f8a016664827e6d8449b02e9229057c5f602e800e0578dee1269189057c5f602e918a057849b35e8499057c0ba1b0815e35e9a6e40aa35a8c685de9d2415f35e825602e916e46f40bb05780ba0059259057c15e02e871d057c15e02e85f6465800e1418dee273851273b9b920969452972abea68245130038506273815e02e85f646585ae1449b8273981e23159ede67ea5ca19f45130648e2616c85f648d91960648256096845e08680b6a2a851283e80d267345134e480da50a450702e800e48d851214192b9144c0ba4aa450736480ba17d919609585f6057a89e064845e086998202e9196176863e640415f02e815e7de44c316ba3729ac81da7b794f1057c0ba21580ba17d9196003813e0988d92057849b095a0b1115df6e1c1415f02e800e098813e17d86c205790ea4639f6d057c15e46542630949621057dd5253c413f094958502ec49a098813e05780ba096846e115ab4e13080165ce44c3018a4ee9ac8f0a13080166cf44c3005864639d9be9126c26204f815e02e85ae11bacaa93b85b22528d7e276822e096971a5ed93261a78566ad4a5be592426304f82620948016568426304f8a66003813e7ef80ba0d5a6b2b528b5a17d8f1e198815e35f8646098a27e84a831e64b426302e813e0d5866200385de37b413f02e813e11b826202e815e12680166d9449b17d8cca35f825208b825a52e946a4b4ac1aa14a6b2b52902a02d94ea4849575098c0ba04f826211bc00e8daa73e1379d321b08df1098c15e16b82629c085f679a89da35fac7240f8fbe8f1902a8d6998e3328a0608b81e2094825a51794724af846e23888ee3bf8d361da8b1a2c8a60a51e446f2e28936110e3b651d426302e871204f421fb3fa3c504fc01602e800e0578dee087826293b813e16c844208bacaa5c7413f93b81962769b4204f825ab4b93d29069b29098c0163328d7e27685ae6d985f6098adf679a8ae2b0e843f40aa35aa65a9c1098c252560421f005800e37b815e02e826210f85f693b85b2252acaa0878443301a99633b421f35f89da9f1ac72087903e08b932a3efab528f1975d10fc26205780ba495a4ee0658d7e3fba4f639d814618583df1aa8535098c00e37b815e3328d7e02e85ae09885f6094adf679aa332b1c895e40a8b8a087a35aa7e998e7cf861a24d92beb13945d098c15e02e89da16b8252569822e257946e2e2959209692d69ac88069aa94ed057c016))) (q (q (ReplayFast.packedGroup 6 0x9a822e59885f65c0426b0a480ae00e80ba08b8cca35f89da16b97029fc85d65c78c56257826a96fa5f6a1c97062a1902e031970a21186fd02bc0ae003803a48e44ef155acad02bc01602b8d6e0a4c03a03ac25243340af02b803a03a40af02b803a48685ae276803a35f85b245b82520a48f72b2aab0614d8cca13b86161b08e0a413a33e0439f3a45844efac18f7200e85ae1b584ee74d82ca45145376ab9aa601398110a4d58253a8536301ad4a0a486525514537332958253a957604381138c798c502bc0ba35f811202b83d200e88150f4c5f637a83f614d414b09682524b4411335f803a02b921ab0580ba37a9f3a45140af02e803a6d98dea1b5adf61858dea35f85ae0949546382904e8cfa8ea2fa883a7ce949d00ec01600e814a044403b005814a08b910a173803a052917e02e85ae096867e02b83d24ec93fa35b88510f4c0ae02e814a173803a45f867e0648d7e2768f721aaa0fa8bd80ce18589c60de83d23898b9241684123ef8a2a240801239d9bc11aac5ce3dc80ba00e814a45f80ae19f8192334800e35b8686693841208686aa0349ac6a50874a66998de6f340af02e814a173803a45f867e0968d7e16ba4ee1c89c4602b4723173a4ee02e814a00e917e19f89da6938f729ac84121aa99a6240a6aa6fb46ab35f8cd227686aa28a8fb28aba33e8f592551aac0aa1918e76495467f096819235f8cd216b97968df81465c4867e14793b119fcd7e33485ae6938f721479abe6aea52a6b145cf005814a30a447f28187b61e0a34d04cc5f604c414b00e85f602e800e05285ce65485f601b8cd216b86aa1c4a7c609a867e11f904e8cfa8bea3a467f334826a01ba4ee8c485b2260810e19f902a40fa35a3efa9fa8d3885e4bf471317d806e17546ab17d806e33489da16b85d69f18c56257826a96fa5f644d867e2a1a8be40b467f08b9665175cdea1aa45cf05285f600e80ba00385ce53685f6003acaa63eab0608e45cf17d85ae0d78536173937635b85b2064806e334826a04381ca40a903e260a35a3efa31a8d3936221798e1173c53617d8cd216b86628dc899e27180a24dd8d6e16c819201b826a301810e072903e2608fbe65893668d3453717d8dea0fc8a96129435f17dacaaac1823a45d404f2a1804d052c03a17da7dd04ccc3620e84a502bc14a4fe403b0cb860e04c800e0d783b602b835e04c800e00e98ae0cb8da20fdc0a20d1403b00e80ba02b835ea27823e0fc435f02b835e04c803a334800e16b83f614d85ce1c4a5bd173c03a0d780ae0fd853604c800e1c883f65cc80ae7ce453702e86d6003868e0db83f21aa80525cc85362899d7914dc1222ed83f90fdc00e00e813202b86d6117ab061cb40af04c800e14d83b614d86c20cb80ba02883f600e8d6e16c88a61b0a51627181da26b832e14d819202880ba37a8d720d7813233489da281800e16b80aeb5c867e47498ae0438c0640a903e3b98efe3efa482173a34eafb86361df9af102bc53602e8dea0d780ad14dc6c202e8dea35c835e04c803a33489da00385ae1cc871296fa5f65cc876214d822e5f197665bf85d63168a86635476308b96a694396fd1ccc6c2003a0faac191d21cbc0c245a435f04c800eb2a835e0ed472336898b10d7c03ab2aac7a04c8cd200385ae1c4803a0d786d696f865e1c8471309a98b10edc22e09693310d7c6c204c84f600391a50c3e31a951acc504cc35e35f86c20d1803a0c383b60d7832e04c80a11aac3f22a581d50fce86632c84de1aa41331b08d7e16b87120fc81311c4c36e0fcc052075436f261a5a6a4781c10d7c3b60c3835e34b990218f864a058435f02e803a0d786d637a83b60c3832e16b853604c80560fc8d7e27699020db863e192ac3a5b7ab2e5b943f366083f104ccd7e33489da73d81c216c826a252acc6318863e8c690464168826393813202da44644a43b71e5835f1c4830e02e835e39c86c20378d7e0c79eae83583b6812435f1b580de1cb8e720ce831e0d78baa7aa83be849472f1918e711c4c03aac187110d1c3467969d551c4c03a1c4830e003868e1c8ec7a0658cd216b85321aa826a45880c2472471302e803a0c385263faab061bcd7321b586920ce46df269a8b90c3c03a0cb80ba0c3a5ca177c66a38b84bf02883f70fd8baa78b430f35f803a02e85aeb2a85de18684be1b786f22faa8ea40aa35a8c6a5460c346f335f861a35b85b216b86d6117831e84fa0d6301840a1a593c51b7c63e191a80512fc0ba00e85de186acaa064832e35b86c294589ae27180aeb5c80a212f867fac28bc678b40af00e86c20cb80ba003867e02b990278b97d21a4cbbe0b2467f1b0a51627189be26b819235b832e02e800e19f886e028ab0a31cac0519fc6c206480e6086461b064a37e37aa89e1378ce9177c03a35b8d7e02eab061768c3e33485ae13bc19290684ee2ab826a0b29161176c19216ba37e37aadc61379ed21178c527c045d75d988365e3458337a883a0754567094825a4bd415f) (ReplayFast.packedGroup 6 0x57c00e180813206485fa261a96296797121a1821a66091aa057818a377823e92d418b45f8f2a6409e2e2968d1213e9ace0d1415f00385fa180917e486ac160c7ac7e927914904cc01600e404f2138e9100ec25200385fa434400f003803a4a7400f003804e00e92b9013c016013822e00e912d013c132013803a496404f013819200e80ba17d866a9ce8e2e12f919504cc13200e815e496818a00e9235062c03a17d919616b91ce0628d8a4ac418b0789f021e18c566c7415f04c804e00e80bab2a99b61839b4611489de9aa825a4ff8f726939bae2119bc504cc03a48d803a04c919617d925904cc04e064a37e137803a02e800e0cb860e20e85da1ae815d013c01600ea8e204c804e00ea8e200e885602e803a17d9196094813f5619562543843e3358c627afa3f6413ad8e35195ea2c6825a0e192f1013c04e00ea8e204cc03a215916e00e8455013c03a0138132a38803a215803a17d919604f8d8a31585ae05584c27db41577c0950d04cc03a0949619013c03a013919617da8e1013c03a215832e02e9afe183403b013800e00e92a103fc48e50e404f0138155023c22628d404f0138d7600e81324a5404f17d803a013808e7a4808e013803a9fa808e013813200e80ae03f8c5616b9f0239e818a079a526108904e031a33ea7d81ae089976906bcc565069322031a675062c65e065869e0f740ff00e804e023832902bc6be5ea408f17d803a48a918a02e803a04c804e17d85de02b8d6e16c85f616b808e3158e767c0861618f8526661408f07885ae06b99ea50c86461e1808e6c386620289e4d02bc5f602badea53340af0a480ae19a86d619a85f612f40af07885ae01e8c567b7a7d501ee76a580404f17d813200e80ba06280ae013990659b9942192a9fa1a78e76414a5f696f85b23e2991644da4ee97398ed013c0ba00e813206280ae332800e16b807a6dc971603f804ea97a526108904e031a33e9c39b5d013c9f616bab5293b865e6d485b21b7804d03fc03a00385ae75780fe2ad842101ec0ba00e8132062807a02b85ae1e581e64a5869e06ae8be108407b02e803a04c818a02b85f60039d5e03f807a16c40ff00e800e75780ba93b8ca21a386f101ec1e227d8cca28385ae2298e764a681ae67a97aa03f83327c0a9fe3bda3f63b989123178e4e413902a0808d3e8739de201e8b3206a40af16b916eb2a8f7235bab0616c89e60d780ae6dc9b52013c04e60a40af33280ae67a9d06661418b17d818a79a818a04c803a02e81b258a87960798cca16b89f6078822a141902aa7d8cfa8cc8222a7e8e76572955a41385b28f98ffa8fd95de56c83321c389660cfa62276086c275f422b07889f60798cca16b97aa52096ee949855e413ac268fda33eb0f8331079c63e19296ed06cd62a16b81e28328c567b7ad31062c5f600e918a00e922a02e803a45bacaa33291be02bc64602b413304c815700e842904cc03a48a80ba04c818a00e815618685f637a83f21c48a965cc80a2426842e0238915055d79616c8dea09fa5ca1368156035c0d62d183f9055d11e49892722538155062c5f604c80ba00e81b2062806e0f4418b02e803a04c81b2062979616c89e6229ac7a37a8cca283800e16b861a75781de31882265a5831eb6b9fca03fa3f6051876a413ad8e35197822c6836e979a60601941df19d96ed062d79616c89e6229ac7a3328a0e16b938a4f0adae191831e3188eee3bda3f603f8e4e413876ab638d465098b1a981940a253861a4c8818a911a9ee3d141b302e8dea17dac7a003ab061b5868e11784a60309159055c64a33289e60774133005803a493813235c803a02e85f601b815606c8cca0caa74a38b8c629f58652079824a4f5adae3bba3263b38fc64d3883a2fa8c3615441e733285ae55e92e60c7adae023840a3bca3f63a5904e0e0ad8e3518ace2ba95de2c6a65257241b3055813235c803ab7d8329055c03a079822244781e602eadc6185813217d806e35c8cca00eadf6117815616c8c368bb883a31481b2b6b80c28fd904e351ad8e2c6838661c415727d8cca055922906cdaaa20e84ee60a4157055adc6117adf616b81e20c7adae3bb8ef68fda32638f904eaf781fa2fa808220e8cb214d8a9206c8402606845a61c41e700e90dd077c18a31888a628381e6947413302e81de005803a49385f6a518131077c32e183822a00e80ba07789a208881fe5568c6299d8bea16041df08a81fe02e803a58a864a07781fe37a8cca16bad0ab4c831eb6b9f023bda3f62448e4e413820234f83be835453721f8ccd10dc06a687413317d94ce59badea37a85f627d85ae04cadf664c98ee255815608e966a09acbea20e422b00e80ba0cb860e08a832a09a829324c957909adafe37a81e216ba74a38b87869f5422b00e80ba0cb860e4478dea33285ae1b5adf6185845e02b957a6aa8e0a41390528cf8ece10d8fc62fa883a60a40af16b81e2b6b87868fd904e8738d3e08a9af500ec00e00e80ae061801602b803a)) (q (ReplayFast.packedGroup 5 0xfc83fa3308d19025c25a00385fa422803a00388d6277804e17ea16a3dca0fa9ac841218580964c480be86f923e04780e2486411f85a925d038c00e17e8cd6a13925102fdb427029c1a6ea9ad2216a6c1025c04e00ea2f627181da26b81929ac80ce3dca16a00388d617e860245f85ae486a37e051923e494809635c814e92d4097277a3c63eb8fb28d68e369bb81fa0f08082ac288729b840639ec80bd013c01600385fa12a800e17e881200385fa486800e04c88d6064815e3dc804e018818a18085fa45f85ae06b81b2025820e26b89c6038811e49281e648f40e30038af6747409704c80e200388d60578f72013818a16b85fa180917e01881ae06c831e0258a26047812204d924a079e91a490413700385fa2229202838a0f613fa045048c00e3dc8229047c00e3f781e5025c00e3728fde17e860245f831e2778202025827e20d870ea15a1323eb888a04781223b98f5a6af81362649ebd09fc00e08ac5fa48f4097025882e795811e84c41b300385fa49741af36281b1013c1323dc80e2057800e17e860245f88d606289de3fb804e2299b3e6d09b2a1038a7a36dabaa1888ae66cc9b2e034877608a404f04c815e038800e17e804e0188db6494406300385fa495404f00388d63fb88a6277818a17e860245f819206b8f720138062034820e271923e494822b281840e29e885a8f1abaa3ed8fba2b98ff69398b1a206882221c891e1c29abe3168739018c8a6277800e17e860245f831e2358f7210485aeae3a34e3eb8fb23ed8fba3b9a2ae3e28ff6018820208a920e18d8c5a973859a8fa984a140a5be0148c9e77681461caa4a108ac40e2caa4e5080c00e079c5fa49140633dc800e17eab8e8d38fb63e2860245f88d61049ba66ae9b9a103abb2188872660e404f277831e0189ad26ea804e18d885a8f19bc23eb8ee63d6a9e626487ee6f680d221c8776086881a354a13106bd31237d868608680b60348b5a06b81e66d2a7166b641e724282fa89f41af3c299ba669a8aa66840e3057800e18085fa16b81ae0dc81e652b8dae45f825a0bd80e27c393f9079c00e06b837204c815e17e818a497800e17e81e63629255079cf7200385fa180917e16b921a06cc9de281831e33586460789f020cc88fa3158ef68fd9baa3ef8f8e413a8561da8d3e4899bd906bc132227815e062800e17e8df64c4860245f85ae06b831e06c800e17e860245fabe670441b37c082563159c0906bc00e17e9219062c00e17e91a9) (ReplayFast.packedGroup 2 0xe90d9013c00e17e84aa00ec01600385fa096908a003804e025a46600e89de17e8f7203580be48f80e20339256362925d033e0fa185800e17e88d63dc84129ac80ce28a8fae8d6925e9519219038c83649140cf6f69b427069ad220da6c102fe2f627289ae0338f720038c32b058dde))))) (ReplayFast.packedGroup 0 0xec04e))
set_option maxRecDepth 524288 in
private def tab1 : List (Nat × Nat) := [(0,34409087548),(2,4584536073115559960),(3,66157237),(4,7261750336723520),(5,65),(6,17478939885628),(7,213308431011779540163075536439),(9,8386818893438500),(10,34409091132),(12,8318176898407057),(14,49637985),(15,1182773935182245547025),(18,4584399529667002920),(24,223344575285104141191431122354200),(28,1155015154729837936148),(29,3141860606780909066825),(30,17062869135456),(35,8954181142512159),(42,3681987387866775598),(43,17063674441824),(46,33885878965),(48,7931189801),(49,3699754737050382965),(56,7261187830223424),(58,39895610),(63,17475185998944),(64,1210884657892406610393141),(67,6849983639571442236),(68,13413989948366383),(69,8949842684461116),(78,605636461780104487132713),(79,312544453223406343356554697240),(82,20438893114),(85,312382315067730936720670874136),(88,6414432750300190),(97,17475986571834),(99,21380796500),(106,3265822161467898940),(113,8811378329097374),(117,34403859584),(119,12528188964918),(122,1182883855357919393812),(123,2310248831649084975),(129,13378805574179388),(130,919956728000528828198050334),(135,1182883431840317994543),(140,5588725115100351513),(141,1893949356404425923614),(143,17143557333129),(144,416622742481078341209453623),(145,1182883855697614494234),(147,8812355677749),(149,4512342183009837),(151,8918785927217205),(152,8954168252889185),(154,17143546860149),(161,13288273373229),(164,20438892602),(167,34132786273),(171,16513910227514),(172,6904026972938090556),(174,12938336301103),(175,2347067214201562127936),(177,2310316863661569583),(183,605617869829510706263578),(184,158061838778739101872142244935223),(185,14183645110865),(191,600895593312942516893231),(195,1806234676909817135922235),(198,32252158049),(201,12527371318326),(202,21246320736),(204,5660993815908733978),(205,6890379216546487358),(213,16513920720993),(216,8953340531884602),(222,16588953952910),(234,25270188079),(237,17475991305313),(238,17063674441825),(243,8954180068770320),(245,8953905200300596),(246,8386818893440047),(249,4602554669014761497),(250,2787497856710645404174),(253,17615309307949),(255,307430583466167357689218481176),(257,2310320025828357685),(260,7472856573456960),(263,4581999290003800116),(264,4477021460659260),(266,98400),(269,4348696604222501009),(270,8953905190863376),(271,3284753071891838488),(272,979386917822759160527896),(273,41492577),(275,8458294955917905),(276,17350644529272),(277,17337747044449),(283,307450001837126835445842074136),(284,7444351102927541307),(285,4584399458795831832),(286,11759356200902175),(287,1009907589408291374775966234),(291,17475181264913),(294,157428037657141379462872909503000),(296,8458432946430033),(298,25811272256),(300,12006262995447349),(302,1885177543000644157492),(306,21246296634),(308,1778471352998503454105129),(321,3813725791644737631775),(324,12528191062070),(327,818152285392215093308948),(330,60903520),(331,610150099088172375520590872),(334,4616197940505762345),(338,11975630089400405),(344,17338552350817),(345,17475185998945),(346,3483406170373250072),(350,4512201395435061),(356,17074695000105),(357,2328764793665724115480),(359,26198914135602),(364,55673428),(365,3527874160933524535326),(376,17063668138001),(391,17137101790873),(393,17474107523103),(394,2310319750949661231),(395,34022458029),(396,17074695000222),(413,12526297312287),(416,389333031342942438846812675610),(418,22962928652814),(420,34557254185),(421,2310315555570867757),(422,8776193014328982),(423,1783376802708532294203),(424,17411979696799),(425,8949360842293311),(427,17488065918584),(429,17336668045343),(431,17061789089823),(436,760066493136235190637837336),(443,14252496207505),(445,13449243309403695),(447,2310247733346212397),(465,3464898154619494957),(466,28479629388),(467,13287194178132),(481,1182881564452284291610),(485,50687663),(489,6415113492130329),(493,7516410621380039706),(499,760416076841684450872679962),(500,9023792646281873),(508,605636480075979451559465),(509,2310249386366234137),(510,7444458926609047054),(511,17349573965997),(516,25807602240),(524,2310319200393262639),(528,41468474),(533,17338554447969),(547,17343125158452),(548,2292093695781527081),(549,10878116217374),(559,2788038397518522637865),(570,2310319823034555981),(575,8954180075061800),(576,3826102565608661568),(577,8777499085729449),(587,2255782325352429101),(591,4584534147896455184),(610,4584540746040012824),(613,4584535248481832984),(618,17280318675596),(627,17488635093121),(653,8954181142512144),(659,8954181150376494),(668,8954180076634670),(705,1127379202644706617887),(730,2347281693797779816990),(733,16380497262647),(759,4584535659724954640),(772,4566456059475110600),(800,25277044776),(823,8777843493670038),(839,66158653),(841,34273574553),(843,37820973),(859,28635905689),(865,4584540196284195352),(873,4548370661776875544),(924,11978433151534),(938,31726070445),(963,8455126335406608),(967,8456226920776238),(974,33338511401),(999,999769269241917202485765167),(1000,307630200985695194589463596),(1008,14252498304657),(1012,4548368741397228062),(1017,34291970773),(1019,108628),(1028,3284965695454472231),(1033,8948810818043947),(1040,17419498516127),(1094,8742238190362721),(1126,4620675176713761425),(1134,1903298827029940825118),(1148,532934684745348022092971024),(1183,34021141165),(1186,7332601355383441),(1492,7043479282921993),(1509,33476143769),(1525,2310249035521357362),(1568,8456639237630485),(1586,4329868011163907637),(1594,4566420320913822361),(1596,4477021452532792),(1613,2621404468995741725716),(1617,1857199983999252970512),(1628,1580335181673888581194308),(1649,4511930544058421),(1653,1856749447484100590608),(1654,1201476186677005193334814),(1671,16588953952904),(1672,16523987329673),(1683,32400300689),(1691,13378874565255725),(1703,5660290128466959898),(1727,17143546867359),(1799,3390968359367758353),(1827,1970963938725137887049788),(1840,34290893500),(1858,3390968359368284713),(1866,1173551973409853300783),(1892,2256064901048203323),(1894,14251955401361),(1916,13449172703538735),(1924,17418424774319),(1936,17143546867375),(1959,8954181167710908),(1967,11056284545343021),(1974,6622435321077289),(1989,3508274458108839884859),(1995,27564006033),(2008,605617870180183776713242),(2020,2310248829362658861),(2021,33470901919),(2023,17419498516143),(2024,4584434717402152089),(2026,25953386030),(2029,8316439142359597),(2030,1182847721355413073973),(2032,8918233485762207),(2038,7773232848429),(2042,17626462252724),(2045,2310318100881632815),(2055,13287468391071)]
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check1 : fits4 (runProg 6 (evenMask 217) (after0,get4 after0 0) part1).1 tab1 = true := by rfl
set_option maxRecDepth 524288 in
private def after1 : Store4 := carry4 6 after0 tab1
set_option maxRecDepth 524288 in
private def part2 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x576414f2d6814e562954257b863611983ad053cb26194a08687e413f53895129d594e904ccdee7e590c9035d54254f8ae204f40bf0d7ad120088dee13080be13c835e35c815e04c86c60358616053415f05794d1053c14e07940bf45b80bd13cc4f252e85e654644f317085ca52c40bf52d80be551415f0578f1d139d522570954e9d5956d130c66211cc35e1b14457497924249591aa494884e9aa4377277801656995ae56894ee257acfe01842b37238fb1018e3c6018426300590d1008c252005802243441575688d9256b413f0ac9df1008c00eb448022003813e9bd800e008a3860dd826209480220dd815604f81ae12f845e00389de5618706586ab629aa95d6211a5aa56f413f003802290482520dd919600380228e19622025813d055c1560088456379a999115c3760e1c25243a4157008815645b83760039fc211541570e1837600881560948472465a7ce53744730038472379a7ce118ac4256294aa4bd95661729c1d11cc00ea8a9621055c3860dd8022003825236281564658462a6041573158156379ac421b2845e080949e14e9545055d5861728155100c5ca04843870e1837600884020948672587a0da5884403094838619884720e186620dd8022003a41204f4387008837600383861b28dda379919673c9a026e298a21728402191a18112bd4e655595522ce88e910bc42e513437709f837511bd55e18d95090ddc022003a386094800e0dd812235f85d25624377433825a02589de06b861611784c20dd85d207892ce4bd92ee1e184ee4b0437700380220dd84c2277809606b861611bab6212b895e13b95da0db8bea778a5aa40fa6a657044af33485d2587955e126c51e051831d11bd0ee174849a9f74377008800e8e18252096809633989de13083764bd893e4b492c64bb92ce318863e08084ee11c4377433809600386c6185845e1b68d7213989de174846e0dd84ee52a956615684ad13bccd2a7084df137904d11bc5d200386c6117846e52a9d0a55944e7277961e560955e318a31a080904e0dd84df38da33e09044c300884bf003a9ad129c12217c806d128c67273e4023116802111cc376a60445b19c81ad10bd3de8c693c5102c9f611c42bf2d882bd0fccb62361404b01291c10fac8b616543df335adad0f4cd92a2a423315782310b9c2e612842870038285045c00e04543c335e9a6d0efc6c285843b30039e150e6c00e90a4387003ac0d0e0c00e13c436f00384e50d7c00e184435b00386050d1c00e18240bb02eaa550c9c00ea84432300385490c7c00e13842fb17497d50bdc9fe30442e30d69f05008c27e00841e7079919509fc66a06b427b6e18d8a6df427720b95e1080c1e21729edd05cd3e61729379008c02200384e205c8c3a13941ef2c0838d06cc65204e418b9a68b26560954625786528d7883e213885a55d95728f0956d052cbea2b3a4d9033c45e06b40230529f7a0528022033825206c920e0039616541818a35f8cca382904e8fd81ee55f40cf0948d7205280ce2778279052c11e052802237b8202094950e10992f1080c9de003ad0e1b18616117841a094962255895865298c62335a84e09d95bd052c14a04741ef07885d21a0414b0948dee0528daa00880ce277800eb439faa06b841a18581e6080958a52a8cd2174827e5768b8a07b895a57ba53a570427f36a809eae6839a5708aceafca3c5080cdaa2778202413905a38da33e3efa3c6090949e09d956d090c00e07885d209040230089f7a008800e09f82525858d7e86785d255f427f00880ce2778d72094827b0039616534a01e1b1920e1858e0a55f904e07885d238da33e090e2fab25ac39008c0ce0089196a6680ce0088dee115919680789de00386c6185845e094800e55896225618c62335a84e56f824209dc05a758424355894a60a2ae11008c252008814b025814908ae44a0fa414b05289e21748daa277800e09685664b382d6413a33e7c5402304780ce37b80960948021080cb260cd4023079800e7ea8c7636a89de28181ae185820200885d256282d63328c622c99056416a84e3fd8fbe55b824228a822a20f80d255d424336a894a28885b22e68c362338fa508aca2a9ec8826adc9571008c00e7ea8016120a16208a958a09082a61629fb23b78e56a1b827a09d8a5200883b1090e4e252a422b00382d6413a33e46ba2f9080c016003848255195660788cd2174998e2c99d72858904e86585868fda33e3e18b5a3b6803a6a782061f683221dc41e752d94de52e85d20b841b3003ac4106bc00e1b1418b58586525414003000a19d057d57e1a59615053c2520cb81327e4825609840cf033813737b811f00386d9033c096033800e04786da0cb8a6635c825204cd5860909589047c5ca047812335c8001047c5ca078811e3c787860949615047c11e09586367e48261047c5ca0cb8252035d50e0b89511033c32602fc2524838d8655982565394097003ad0d00ec6460cc400f00385fa00e8429013d25236d9255) (ReplayFast.packedGroup 6 0x188672044a7ce055815ea7c80d226b821a249a7a5057c02201886729f38112053819a07689de057818a08181e609b957e560a7baa5f426f05380220188672044a7ce07885c209b960e9c7961109be7ce43a826b0b788e22e242074839562557954617b9d91076c06219c819a0538022044a7ce055ab5e066814e008806219c81129f389de076820658396129c7957d081c02201886729f3811205389de08195829ee9cfe55b420705380220188672044a7ce27782068f18fae3ed8ee63e2826a5868546ade426b0538466008806219c81129c7ac2a45b846d081d5ba9c795bd079d57657aa71e57941db48395625579546553ab1e2a3415727785b205e815631381660faa3267d19f5a7cd903612184fa9d6a78e551419b018a6b295dad4a2d5418b573957257495d6257a9a22a3415f057884e09d415f573883e57141133758295018c25201840bf0058346048888e17b85c26d1406300590d2094806211880be044818a0578d72008819a5628e2e11881e6078962233495665448e0eb0c8995066cd7200882b611889de2818d7e57aa75a5619562078863e33585c27dda4ba0488b1a2ce8efa0d787d211795d61db9d86266418b02f806211880220948009057c0be01884626bf8252044413f6979a95044ce1a26240bf094916e053802201882b60448462277813e02f962256295660798cd207886369c78e0e171961e09a94a904cc95e61740bf11890ce04f81322ce89de10f8cd67dd833612b9562413905aa04a33e3ef85b290ba8562fa80bd04cd5569d59575044c14e01890ee6bfad4a1188132430815e561a7ba56085ee044a8e9057c0226bf866226784622778cd6191a1ce413905a8aba33e3efa856055815e25ca7a5057d5ba90c95bd055c9de16c8e520fa963504cd4fa57a957604c95e5053c02243140bf23384e5018c25202f8022005951e56b8156053a6b200580be05595ae008951e018814f552a75655a406300580be0539b66066801653b95a205595ae27783766638c6a4168fbe018a3c6252958e566ac628b7959220c9595053c19a00580be56b8156008951e28795aa332a812566956a053869a0dd414f02f8016008951e56a85ee37c95a256b94ee2c98156277956a0d1998e89a905a2d6880a3efa3a2b1240bf094916e07680be008814e54d9616483950655fa4ba7dd815e3bb8b1a2ce84768c995e2034876656da3ba16c988209babfa573414f0538d9243b414f07680be00889de0539566550818a0348206378961ea938c5a09385b227f8216139a2a225c95daaeba795085c85a29ea69d081c02202f81da053958a55085c2559846604fa1f217fa80e10394dd062d58a5509566119813e18d89de2d695ee2ca883e8828de2587895ea938c5a0938a2a9a7a81a16c8fae29e8bea3b18f5a139a292233890e96695d9053c022076813e277814e03482069a6818a10f8cd6a1384e62d48765081c14e00881da04f80be378820643381e210f82566638cd69d585c252d904e17fa3f61f34207378802204f89de545951a6578c620958cd6a1394b2139ab6e21ea53a549949a213a0ad053c022076813e02f89de0858206062a756555814e55742172d6813e37883ae0958216a5e94b10ebcb262779576551883e7fd8c628a09572b6c888613942172c9a75609585c252d85fe89a41db094a372076a6b2b528b5a02f9042198802211d821654d9616541957e578960e17086462ce8c567b7a24617f94d1085e85202da6b2410ad4a19889de43b83ae1018b2689f86460854407a1480b6410ad4a9ac8022277820610185c2085d5820859575101c9de9acad4a410a85202d83ae13086a210144c32c9840e084a195101d4ba531814eb7843af53e950a085c83e1fe895e8d14207538951a54a953a053c83e9aa40d73188652b6840bf094840600880d645b80bd035d616483961235f815d02fc40602f802227783f204f80d6588958a559954207981e21198cd29c7814e171ac2a383961e2fa8ef652a8fbe8f18cb22a784e5035c02210183f204f89de0358216318a7560539df2561904e33285ee8cfa812a13820633d85b2139a7ae55c421704f954610f821504fc13e53940d70fc80222779516538951a54f83ae6578c622c99df20359976335a84e41594b254984e63a8809e221ab9a04b88be526440702fadf504ccc0a17b864610840bf094916e0088dee7e58d7204c8616117821605780be07983ae9d585ee56143af54685d254f40bf0088d7237b80be7e58132185845e08589de0eb9622562954233481e2383a3ce52a8ef63b98fbe40aa3c679984e6ae695d90ebc02235c8dee7e58132185845e08586c22c98b762d680d20ea42172779562551920e55995166638406413905a16ca33e3ef9e66778a3c65548bea233954d079d62217b9541053c65218d958904cc02237b9f9635c8132053815f54d96169d5957d053c02204f89de05380d2085821a271893a8e88fc2139a3c63eb8fb28d6a33e0b596225629e66)) (q (ReplayFast.packedGroup 6 0x7a8c5a05591da151922e48d922220facd107ac022009811ab2f9231079c11ab2a91fd066ca7e3028741055c19204fce26076411b0098672046aa2604f411b00881920098672086811a646825a9f3815605ca71e42a41730088026096acbe4294157096acaa420413f0088026046819219c821a646acbe9f3a5ca055813e05791620a8a71e18d97e9057cf72164413f008acaa009acbe0558f7204f41573dcaa8104fcab20b29141046c45a00940a318d9181011c14690885b100bcd72120a99a0794027096811a00b802601193de36293e5011c25a046802e009acaa04f80460578a36170846604885fe01b80a2296413f4f18d8a4f3404735c800ea66812201b81721728d8a4f7402700b811a35c825a009acaa0088e2e011813e055806e028ac32066845e07a93ae4e693420a2a15107ac18a29680c2119933d066c1568ca8192945821a272817603982f621da55a63a415717fa9ad04fcd7238b8bde04f8156b0ca926b2793e635f93e1055d3ca35f93cd04fd3aa35f93a5011cd72003a0daa668122129806e17293e100bc11a2898026008802e0088026118819ab2a804635c811e04fa5ca52586da16b8156ac18049066de4a6e28d7e6e341570788e0e3348cd64ae40470558da20558d7e6c8402f1188192a27a9ae22a80560d7802e4598d7e45a402f0b29d7a00b8045046c25ab2a8022081819a07a805204641eb066825a009acaa07a846237981ed07ac19a096acaa046819a0818026b2a80220648a1e0ad8f7207a826225e81ca1c68c7206e426331381760df8aae0b2913d07ae32a37aa9ae0519f3a16b81ea0d7419b009802200386da37a8192389819907bdf3a07b42070088192074897a07081760088192074897aa27802600386da066cde607640270968025019c19a9b54027b2a802601980ca10e811907bd33a4d0933e9d5935d032c026008819207b802600882620158ab2b2a8066032920e0b28205098c0220098066032acaa48382063dc8ab20b342070129802627a75660b40cb008819200980ca07bed72036c0520c440cb0328026008875e2ac8206019acaaa5e8d720b2913e45a91469d59141032c0260088f722aca5ca0198206b2a89de0b280ca036804a5f4845e07b980e60798a661aaa4a151821507bc40e095983274a9825036c6d61b182120324067009826e10e89de008acaa081819238985b209882ba01994464f6920e8c6904e8ab894a0c8406700d843a25281920038066b5c86c6185845e0368fae3eda35a3cc842e0b794164dc81ee50840db28a81ee1134067036800e1b1861611780664d793ce513841a04ec28a156a051019c94a10e800e064813a260806605182de413905a09da2ae3ef820e9b79da62728bea34a908d0b7c42e9ada65d09dc94a413905a8ab8fbe9288a2a1b9882603987162a9875104ec43a2ac827621693b64d2813a50442bb09b80a2003834e41d4067072898201942630c1826109dc43a28a8fae8d6842e9ad82ba99782764d742bb4f6a5465114277a1a88924f340db9cb80da02d90ae42883d2424426300881928ad80262ac826e003acaa27786c618582ce4d093524cf935e098934909bc022009acaa27782763dc80522ac81ae18582ca09b42770c18f722ac8f7206b86160b3826f451915e45a914e0989141081c0220818192b5c8026aa04207b2a80262738dee081826e7ce933a4d0933e4d5a71e4d6426f081802637b89ceb2a802209b8052015827601480562ac86da16b82ba05180520158ab20b281eb01481e90aec6d61858192072897a16c8c4e0b284ce60397f26028e7660142772ac835e09da26223497cd09dc27617c85e61729a2d09dd19608e85ee1749a0d09bc02206481d2070897a05d42070098135076cc3e0db411b046907d009c022076802609b820642b8d9242842078caa89e120820509bc026b2a8022076848209b8119009c022a27819200983ce22a88fe68882c9009c1dab2a8026046d0ae421a7564204027b2a80228caa89e051819297288aa046821a1179a222d48276009835e0b281eb451ac6a45a81ea45040270f6802612282b909dc5ee1709235046c022b2a819222aa32aa27814668882ca0469146b1a916a45085ae0d781eb334851d076c1ea35c82766a381da09ee97a079427735c811d09be32aa278207378817630b9a2232c41eb07a8022b2a89de41f81923dc8206086861647e91da47891d647b8263335ab55081e5ca3dc80d246791fa47891d6b6e91e507aed5e27780220648e2616c8206252a32a05190ae42190aa0db85d22fa81e9081c94a0648e26003a89e97288aa3dcad5e1c09a220c88b528ab8fb28d38826046820e26b89c620682e61f1854e1f0411b04682ca32040230948021079c18a01b41db68c8d9268a419b170827a3648db66e3418b0a18401057d3aa36293a1055db263629b1d053cbea8ba4063151acd9008c25a41a825209880629ef8252008806219c81129f3814e3698daa36d9619053c19a0538022) (ReplayFast.packedGroup 6 0x7c01208b894a1748b8a4c6800e27780d24c2a31a137801d034c71628589860658c6ab14a2c225093024be841a75d40bf335822e078800e16c88a600489de28180be3eb8fb23b9a35a3bf8e368cfa31a1b880d25ee920e1749de28daab52a3d826633e8bfa051975a5a6a52a0f78fa299540d38c6822e00489deb1e85b609080d102fc22e16c801244989de2528a2a335822e078800e2298012281a7b221680be4138f861daac7a036a54244340db0038012131401f00485d200740d35beac729c440bf8c6998e02f96e25a0a3b65b740bfad4a8f65a240ab08b801202a905a3ef9126277894a28a822e004883e44540ab335822e00380128c680aa5e1920ea3d969a191a1cd02ae31a08b800e004998e02a968ea3d96e502ac6c61859e45015c012094822e51e401300480260059219013c22a0b54023211a631004c02600889de00581e20048d7201580aa495804e3628da2497925a0dc8afa480a6f616b800e4778466151a4ce492897ab248bea8c5839205180821358e3a07e40ab004802600881922878016261ac7e02a80be47784660348fe6319a52e96e924a05d91aa0599d0e7ba9ef2250828a0f1914a7a5ac1620380e5034c0220058026b1f801202a91de11985c202fac7a015832e35c81e24978d92335a4ba7dd92523bb8ef63be8afa8c98e3e0348c2e27f8d1a272825a7fb9089034c01647790622778a064928176229894a059a6de928899a7ba9f3207e8bfe1e28abe2978a4502ac00e048836e30c8d1d015c35a7b88121004c0260058012204402b05a831d004c0223dc80d2257802a009801601582b6004923e4909246a8b8fae3d6868a97880b62c683fa88c91a9004c02200a80560ad801225e88b203480260648a1e277801622291de48f92461c6a85620d89423ed8c523e2aa6e4528052a2e9a1e480917e0d6a781015c02235b80130088f720348c7600a8026005811a0049a4e0d691de05d8c461254013008802a04682b6034895e00989de005801285a80aa0159ac62409b9e1d29bce69099a6119854628a85c218d8fae3b18ee63d6850e16683ca978405700882b62578026277801601580daa8b8fae3ec81723d68f4a8ab805291b9a3612e9971036c0166af824e68e40ab0268c76005837219ea57639a834604fa136313a24a2eea19a897a11a0e980a9004c11a034802600580126909bf6036a7569ac9ac5004c02200a82b6034895e00989de00580129aca0fa48f80e286f818e185aa069e29a51004c9de00580126e59bb66f2999e20da6a9004c95e27780160048a2a3eca2ae91b9a3668f99660b19a51046c0d200a80260088016003811a492923e1c0820607d81ea4908146a2f89d507deba607d420731d81d907dc88a00592027fb925e26b89c618f8e761f08af6496418f6e59abe6ed9bca20da551046c0d200a80260088192005a6b2227831e05180da14c81ea46a925e3149a4e080917d036c9de0058902669a6aa6fd40d30088f720098016495802200a80260348d6e0ad81922878016b1f91de1c6a7563378c6649740d300a8026005841203480da046818e6ea9bee6b4816615ea75694a84527069bc2ae99a4e0d641eb48fa52a490418fb3b8021046c0da009801647740db0088026046819222a8016452836e7ce9d360b240d30098016008ac7a495402b00a8026005925100ac016009881200a8f7200840570059a3e0939ac100ac0160098812015802200a80d2014818e01580da009895e277801607a8a2a3eca2ae91b91dd07ac026005885a48f40d32578c7600989de0058ab207a80d228a8fb63e29202452a5ce48f40d3034885a7179ab905cc0163ec8fb68ab8f8a91b97f500ac022009805603689de005802aa2ea5be247897a0518fee05cab9691e9a3694a9a3905ce6b23f0ab8e91e99669aa8d26694402b008a6b20098056036802a31d819227780162ac81ea05c81f695fa6b211541f79acab6e9608df62d682be8a141730d681f500acc76005834604f8dfa00a80522ac81ea89840db09681720088f7201580220c7816a3fb814600980da00593ea277895e28a8fb28aba6de07bcbea0db40db0158c7600880da0098016494802200589de00980560c7814631d816a3fb81ea2ac81ee0db8bea9b7a60e8ab8c5a3eca3c66ae41f7005917e7b8874686341ef008800e0158c7600989de005a6b22278df68989ee207d9e8e0278455034c826ae3ab9603487762068fca1bb41ebab59c3e6e941e7200889905cc026005908904fc5c2223405701580260058811015c056046c0260059255015c05604680223719199046c0560098022005925e495ac7e9d591de018cc320db405700880260058346347805600881920098df237e88aa85a83460059252452ac7e7b691a9015c02a0148056494923e4528aaa2a0a261009c0269ef811a009a7ceb2a81e605c813e421922e47f9236219806104fc11a0088026b2fa7ce064813e476417305c81e70468022064802619c821ab2fa7ce03481e6))) (q (q (ReplayFast.packedGroup 6 0xa618bea00b811219b8616014a99216c894a00489de312827609e8166170846623181220658e723e78f6909ecd7209e4277039801e00b809a0148d72a64a28e00481964c240e70148012039810109bc01277440e700b817a014801e16c80120d58daa0e1822e044866e0048252352945e05985c204885fe74e806d00bc052007801200b80e60ab826e0048db6a3e426f004a96208b82675c68daa5c8402f00b8051039c05200480e6040421bb3397c1040c35636da331014c0da08b8102007805216c894a004821a5b1932615e97ba8f7920e09397b6098c196a64421b0408052007821a0988dce16c8012a5e8266373a9ea09b824e119969e59d840e857426f8f78dcea7a9682afa965d099c01259682861b6426307885b20048fd2098932e5f096ce05985c29059d4e91e964e0208826ace42632528012277857a778930640f8fbe9208a2a8f1abee209883e5ac86e64a296b9086c1020078052004a99241b8197688abc9040c05200780120d5810208b85b2004821a016811e8f78252518824e519410308b811219b8dd616c8012016811e06581021708252518410300482520409461065c01217f8252516abea517411f004a90d016c94a004825215e9461014c01e16c805a0c6822e01480124c997b6065811e4838c5a00497ba1a7820b8a2a5be1569731065e3de02e405b08b800e007805a043cdce1b6405b01680e6003801e004810e4ca932e1a784e1043c01227780ba04396fa5f08c5a065875e5d881ee8c34197004800e46585ca06b866eb3e96a1061c3be889410f16c80ba003894a00489de1748cd22e2810e5dc8186027875e5d782b28f1410f33485d22528012277869e043a5be97d903e40d97325928fbe3e2a4ae32241871748b8a33480125bd96765dc820a24b902a5e28ee6b0d9ebe5a7405b08b80e6007801204f805a047cdce047405b16c801202ea90e252801227785d20948cd22e2948a519819651d8c06316903e8a2a30e40ba482156947229aabee515805a2218759039c01e014cdd6047401f004801e01482ae0048d92061405300785b2014822e03981eb0049125039c22e36d8daa3648d72252801227796d25f293325f18166170812217f806e752ac7a5bf84660398bea07a8ec1039d6d291888aa9f29651014c02e007c22e018801e16c805208b826200480e609996d24cc97be059824e91e96fe216ab525d94267039826200489de31582665b193260598c16671a60e15c8a6a9759645099c0e60988012099826e09d9306059824e90599d509dcc56252801227787967668276059824e46ea47909dd6aa5ae9e8a20fa78909bc01209d930609b930109dc0121d7ab523fa830e413a2ae91b967e0959659099c0e609987963158cd600489de09dad2ea138c1618f96a909dd6b209396dd099c01227782665ac968a09be46e8d8998d099ed2e2168c169aa967d039c262252801227796ca4ca97c6039a65aad497c2087865ea3d86d617f821259d426308b9d4a05c811a086826207880120948d4a05985c2753a41691e80825158826abe426300489de0948d4a51c8c16b4b421b0049dfd014c22e01441371cfa1ae0baa235014c05202a40571a381ad014c05600785b2004906e003894a00489de04d80e61318c56335800e1b186160c3a78a4148f8a4498826315a84e20f80527669115014d6de5d3abb29bc805258e40e7335801227797b65bd8c6218fa78aa13883e213975e5e297721d7a3b6039413704d8cd60038012277ab52a3d821a1b186160878c569e282625a6975ab6c88465e1ab6e5db4263a13883e213974eadb9749087d7b65a7821e5d7421b00480e6315821a5a6820259c421b00480e63158cd6277821aa13822b18581ad086d68a0959665039d7b65a7825659d405708b801278c801e00480e604f85b2252822a335801227782520d5821a9a6946618fa78aa13883e2139472110805508ac00ea3d821b00489de09483568cc945e095a6aa79a820720f884e015ab6e51d40e700785b200480e62158012094948a7419465039cdee039419700485d2094810e52240e700381e200489de1b3a8f6a668616094945a521948e7d8945d007c22e06580e600785b225280125c696ae5c9930e9969722378a97a5988de2a038432ac1a871065c0ea039c22e039801e00481964c1933207de756b1e9309065c5b2252801206596d215e97ca378ac7a5bf846687781eb14fab0659441970048196378ac7aa5e81ea63296c507ac01243fa7569c4a80e10cab0658b419716c894a004ac7a063a65a43f418f5b3a7565be40e700780e505cc01204fc2524af40e708b811a0399d49046c012a0c40e716c80e237880e60048252352a97a13c8101039c0e200485fe094945a51882569d5945e7e79465038c94a004825214b401f00780db08b80630049105007c06200740d3213a789007c01e02fc22e02ac01244c401f08b83b200385b200489de02a80be4cb932600793168f18fae8d6a31a663930aa3d8e71) (ReplayFast.packedGroup 6 0x949475017c05e03640e33ef8021017c22e017801244b405f08b805d02ac8f6102405f0178d7e02a405f08b805e004801e2159796b1e80e1017c22e096805d027d462519a756524405f014805e02785d212f8dea078801227790fe03a96feb718466185a61e8778bea14fa5d259440eb004805201784be02790fe6f89101027cdea0078976004a6728ef8bea778903e3ef8252b1e806351d802251c405f01780ee0048062040825203a809d040d20e9d597bd03ac5d2078801203a81025de933209a8b8a5e3895a7669765040c5d20049be25b8930a9688b8a5b9895a76696dd03ac01203a977a5bf96a679984669be859d03ac0126f880ea1f296e103bcc6a094ab76027c5d20048a0605c811a78c94762e29e6696888e2256902a51e840a51ca35a1daa542063406317480125ad93065b196d22e2997625689625aa96b2ad49461017c01e01780120949796524946651d9976521405f007800e0738012094835651d9e66a3d902a8d6818d014c25a01480121114053017811e0408012693809e014822e08640530178d72018811e0409a4e014409f0178daa3688012446805e04781020188d72014c012014809ea62809aa64a5b6688812aaa280ed047c01e00a8061040c35e0658101018c22e047805e004906e36a8da235f801e27e8012018800e0d7809e046888a2bf89aa992826609b819e78c426735ca28e44c406300484a604885d2ad88265017c22e017806101feb42a2e9726ad69631017c22e004912e093807e017801209ea71e440427b004801e00a90fd017c05e093807e004906e007897a257a4ee00489dead0a8baad4827643fa43230290363e28c9243c42775ac9766ad69639017c24e01f805e0078c7600489de00aab5e07d90fe90ca71e40fab1a48341f75b7a71e5ac405f007824e25e807e33489fa00489de93ba60207d932647c93062a3903e40d8fbe3e2a3c6aae931601792f907dc01e93b84f625e895e31d8012a2eab525928ab2a5a8dee88ea02a86e82d20a699da3159fb9053cdda7fa407f08b801e05381f6004912a3768c66b6a809a97ca28e01f819f3198a1a05b819e3a0871a337414f07d82760048842007adaa0448dd6026a28e319814ea61822e2fa801244b81d7078861600489de174a61e77896f240f8fbe8f1827a98a81d509ed6b217196dd053c01205384c9082c0127b1414f08b811e078801eb6a81121858dd6026a28e31980122778252352946605385c507dc20a09d801207d829e09e83b50a7dd4a07dc012093827a9fc801e27ead9e004822e07d930509ecdea7e8a9ae0d786d60de83ee1f4424f08b824d082c20a09dc22e098c01244a420b004829e08b80124418012093912e007801209888ce2fa9de240aa35a8c6820a449998e03aab524c04263004912600789fab67801227790fe9d58976443895a8f1885a3ec8fb68cf8f3290b8bea45586e64408c6a93ea601093c01209490b1082c61e44040e7039a6ce5f141970658121063d46a5179492663948504fc66e04440eb3328fea03a401f096801d040c35e01b84a60629a2d03acd3e3828b265a040e73628d925ed4053004822e01497ca36497b900bcc0600b405b0048101014cdaa35f97bd007c01e036402facc81f2108401f08b805200b801e16c801201684624c1932a933930a8f79e124cc80e64c0405b014802e00785b20048fd204f8dda0268d668a3805a03a8da25b3a4ce5be40eb00496ca5bd97c25a7a0e60598636b0a95f69b7405b252801201680ea082857a0639305082d6ce09396f9063c01225280ea15ea4f65aaa7aa051820904fc01204fa3ae3688b6904fc94a00480ea04f80e215e96d274196a904fc012252879604f96ce5f2862a5a8413f15e96d2625967d03ad6ca15e97c1014c01e43d8051039cc56362846200482027a192fd014c1da00bc22e00785b2004802e0398052a6180ea3124053004805203ac46241b405301480e6004894ab1e80ea37a81e222989de28197ca4cb96ce5be8cd6a6b8166170a4ba7dd835e3bb8ef62c6a32638f8f8e1f4a4a207e878a5dd40eb37a894a00489de3348d7e5b496fe0598c1e1b588c618584b1039c01203980ea044861637a809a8a38cd22528012277825235294660598c1e46da3cd039c052039801203ac386118813d039c01235f9e31014cdea0048052016807facf81d5016c172016846204740530048052b1e807e03884624c193329d5930901fc052b1e8b622528012174857a5b496aa7a2a9ae7e882860e7807d038c18e5f2407f078894a00489de2818cd215e96d25aa8e0a413905a8fda33e1ed8fbe169a2fa33e8aba01f8c1a11f8af1014dd4a05c8462038402f12f801f0048052039801e08b971a36d971d007c22e007802e03980124c3826203a4197179806d039c05235c801e00b809a8a385b2004819648380e608b96c693397b5065c052007802e039822e36d8daa35c809a8a380125b2a0e608685c2a7a81225a785fe7f6806d039c22e039801e)) (q (ReplayFast.packedGroup 6 0x2383de008a7ea0fe866618583c90f7c08e0f780220fa8402a3d84071b585ae35c8115100c02275783ca0fec6b65eb43cb17483fa08997b235d84220f2a426a3b43fb28d943a0f28e7690985b1066c19a15c939d0fae96a02343df008a7e90f2c5d21a78019023c08e0bcc022456408f008920a008808e4a542b373780a3137a319023c022023855a0288d720ac86d6a66866a19b96c20bc97ad0acc55a008adca04e818619c845e9328a35061c1e25eb96961748cd20488e0e00396c104ede4a19c9715028c55a008808e028813a185866a19b97ae5c597b20bc89f613b96c104ec022b458276006adbe046caa614a40a3156802202380a2046813a061a4ca117418718597ae5a585d2105ac26061413b4c894360f2867217485b235b8019046c6160089b764f599925c5841619cac266de827a63c874d028c55a316802248a80a2046813a16ca28a098918267b413b35b91beb2791e9046c0220ca82b25a540a30289389023d0ba0e7811a04eadbe0238022046813ab6faa5e07f82260bd826650d943a0f6c9f613b413b008813a19b89ce37b86da0ecc5ae045413b00881feb4583b1046c39e07f813a1a386d606b8d7204680220f4413b07f802204e8ddaa6683b10f4c572a9f413b008821a00882264f0813a4e243c700883c50f2d3c250d8c5a8a643c707f83b308982650ebd32e17b93050e9c22e737439f08b86bd0e4c65607d40df037a2a10e1c01e5ec437b9b99b790bcd7aa5ec97165bb8d760bc43773349502556aa3a3839531099c26650c43630d89b6d0dcc37255e429fa189cdd02ac1e29a580aa119a862060829e9019ce10dcd606520955a9dc96010d6c1ea1709a7d0d1c2165c1431b3358319063db726de957a6aa818e66441b7010882a25a86462cea536aa4891238881b50cdd5325208516582432b0ca96ee19099850a0c28269e432b18e8d4d0c6cc622c140071d0a68240a863629b8a7623988f22388ec63b9846a14685aa2b180050c4c1ea1709a850c3c1ea170939d0bde7f24f540a70e280a62bf838d0bcc63e9a388f23ac42eb17482990b9da7e35d9a850b7ce8a58242cf6dd9ce26c49a82a1896050b1c93e50e939ea1893c1066d3d64e7942e06694310afc48e0928e890aede4a6dc42b3105a0590abc0aa6c3429f19486a50a6db6e3679b710a5c672038427b07a827709a9b761709a8109ac5ee1749a25099d3d650d939e4c8a7724f042636dd99ee18d9b11093c24a580421b086938a11299e5086c416106942d07dd37e1969309067c19e07ac12200641d75ec8d765ea41cf3f186523b58e09067dce217b9a85063cfc61948ece414a52505cc5ee006414f0ee80ad046c14e0068172089811905cd39e17b9435053c95e0ed8562096822e8f4930504ac012622411f0079889038cc6e038411b5b085ee5eb410317b8d4903ac22e19d40e3225832902adb1635d9b1101fd7aaa4e97b1018c97a236a84607040530bc98066a28a82698402300880121c7402303b8052004822e01f80e2094825a040806203a811a02a80224c1a71e4c24023096825201880ea04680aa3688012277a48607d80223eca33e90c90fd02acda2257801205380aa04793064cc9316ad69945047c14e007897a2578012921a8ba09d40ab33485d227780223eb8fb23ed8e368cf8f3202a8cf9046c0ea0078252096806225e8da200489de2dc931a90c8c0a9c7a48640d96e25d28f8aa2e8c9258f40eb094825a0188da225785d200489de03a8b8a5b1932690ca71e40f920e3efab52008975903ac01e094825a018897a36880122778b725db931a90c8c0a9c7903e40d96e23ef8f8aa2eab528f1aaba58e4063368895e174801227780ea51881722e2a4329c7948640a903e519a35a3ef814e018aa2e524947a315ab66995945d040c22e03b826102ac846256801e25e85d207889de281a602909803605181fa1e7878e02a8735038c07e08b80ee014801e0038252096810204680e225785d20038122334801251d92be2e29486047945aa7da7b61bf902a51c882e3b9947aad986d1047c012174895e2e29486174800e048801227786c61b6861637684ee524411b2578252174800e048801e00489de93b94762e2a8f6521a42a1b1949218583fe13b9e69040c00e00780128cc80e305a84e101fc22e03b8052004970a5c780e25ab8c0a094946a096930e01f96d63168546b34a826211971a921970501fc012094946a007897a096930e257a8ba01fa872a6a9719038c01208b80ee5c78da2014970a00784ca9fc816a93ba5f60409706038901d040d6d697da5be5c1a5ce5cc40ef004871e007805eb6a8dd6026a28e04f805200480da07885d233480ee36a822e04081eaacf90fe43e910238390f1040c22e007805e375adaa0268c6625d80da01480ee32f8daa96d8012046a5f22a58bb6444911643c882e75e40ef007adaa0268dd60a5a28e319813e004822e093a9862fa9de240a8f5a075a5f298f911243e911688c910d03ac012) (ReplayFast.packedGroup 6 0x21393164c780de4c640a702480a250e80264cc40a3000862e0e7822608b80027a1942e00085fe029a8f608b938a024800217f822e07f93d6028830e12088d616c89ea254809250e865a3158b26350904e8ab83224e740a7089809207f800217f80e20e780ea0bd822e50e830e8c688d641385b28ab895227a8321024c002022cdcea5e407b0b99a8101cc3d269f853e6c3400300081dd011cf420e040030088002011807212886620fe40730388002b1e804701e8002011a99a0c28caa0db40470088002011813e01c808719a83f901cc02209a8002011813e006807ab0c8219011c07a000ac3201c8046008800202b802209a867200682c609281b101cc046008800201ea32a817acbe05180ae185845eb0c826a00689f60f383ea0d882420788cd2119a3ce3bb8ef638f81fa04180f6022810a021809275b9d6a850a04e7aca14e3e3850a0a3889ab6286e205087da773a155011c00201e80460388deaacfacc9011c0e201e8002759802209a80a602b86c21a3a6ba0268c66a61a5b62fa83060b5804601c82265c596c25bb96965e99756119842621884b685381e606e407309a89f650b93c24c8a6d24f5939eb0a8cd201c8ee6051902aae784b5011c2d627d804608997165b081e217196ed011e6d201140af73e83f9029dcc207a40070e4930219481f5000c0060008096008800600380a607280ae6c386ae7379b72174849902bc0ae001800e00880a607280021b1861605583da03f40af008800600093d6008824a0559579029c0021168005000c00600380ba029802200381ca05a8dee3ffa66218580ae9fa832a17483da00099f21099cd5072c2ba174812105ac0ae7ca832a07282260f6971502ec00605a839a02e416b038800605a8267376a99905ac0060038022099816a02b42670ba812105ac022001807a0c7869e05a9aaa3168335072c6265ec400700181ca008827a0ec8d72b7d802209e83b20998a350a0c2220b74267008827a0ec822607541cb001a582a5a80e1011d3224f5938a19082f9001c006008827a0ec82ba33482ae0b98a360fe86168f38eee3af81ca0af81920119295059c9f60598c1eb8b4047302854693380469a241cb00881ca0384007008800637682660a586d5099e7be099809a359a7be0b581cb089817f09a97aa5c596c25bb8c0a1518c5a93381e2334a3ce119a40216c8eee05f897a3af995a072400700880060a0829219c86d635ca74a4b2829a09290dd0a6d2e650c8c0a1fd42830388007008807a10b867209980060a6828236785e1001c2a60cb83c6001442f01e8412008807a09982a60cb86d635c8226001c26a27d97aa5c591225b097a65bb841e30281e23348a8e11985463168005107c9f65ea97165b096ee3028f99105ca6a0c244130648407b5caa810cdc5b227985b2301830a29a83360c744038ba85b10f2d47e0268d650ebc022006438754095fe02395590cdc146983432b50e93224f5864a0f642d70ca97160ca99921939aa906cc3f257f419b55e83da58040a34b982224c8407b01eacaa028408f156828a0b5865206cadb6414407b023807aa07807a004981501ec08e9ff819a01e808e0088386a6b8deaa6683b2002824a0b1c2c64f5400b581957a00281e214f837638b83350e1c022066808e0eb83ca0e143fb10186c50f2c0e2092866a0f383b21b143879f5824a7db83ce0e143af57f960a581957a0fca75627da31a137953108fc23e19486565a5423fa9e97b1013c6522c9804d066c07a023829673e407b023819a023807a008823e35cad060ae8a36a6682be738a8626a0423f0ec86c608f9cde5809cda073845e8cc423f0ec86c6185827a038ad12117823e0bb9f6e092838707394390bbd60a0f6960508fc18e6dd419b008a74901ec0a219caa2602380229d280a219cadca023802201e808e7ef80a219c80220a4855ab4592ca119a142112819a50d40a3038808f0bc808eb1e80a1077c0224a74163738831a5eb40a3028929e0098561028c08e02885ae0038022058813e0458d721b5861619a81de08f82265b097165ec853e92e84668509fce3bb82aab7e423f4c893d650e83ca4e7421b0f382260f797b1058c0a200885ae02381620458d7208683ea1b5868e0b28bcea27421b02380a200885ae058811635c821a1b5868e0b2823ea27421b00885ae045800e0868a720a2a05214f82431079a79058c0a2008800e0238dd6b2fa7ea7ce8162061c1865bb416319d82264e2ac9e4e740a3023816200886c619a866e09e9796077802209e86da35c86c618589f609097160288385090c9f61898e0a413822638da33e09093d5058c08ea6b81620bb812217483ae0d8c36235e9b790fad20e35e9b150f7cd7a5e943afb2fa7e90bbc08e05883ae0bb86d90ebc27a3758276b504163023801e5e58026a6b83ae03a81610ebc0261b186da08b825a4c093064c983ae14f841a0ef43cb14f83190bbc2ee0db408f02383ca0f7866200880ad0f7c52602343cb023acaa)))) (q (q (q (ReplayFast.packedGroup 6 0x7cb807e1be9c722ac811e1ba884a2a0813501dc03217f80021b1861601388d616ca97a373875e00faa367cb807e02288d61beaa36027a8422ac80766aa9ae26069aee8bf86ea21280b901de842029982a618986e8c6904e414a2ae3cc8075029c55aaeca4c6403901a335a2ae3cd9b5e01d9b51027db167169c7a29e86eaac18ab20299891022dcd66db920e6219c4e33587f1013c03200f85fea5e8dce07a804e17091e9013d22a00fc04e00f803200780d2004a97a3788341013c032019825208b809e022800200c85fe013a8f6041409f00c85fe013a3deb439e32022c03200789de00085fe013ad0e8f7895e31d803e1d788d61b1861654b8c5608b96ae5b180fa5ac404f31d80ca02280120278476088804d027c012032835600c809e032808a0079d4a3158c3a277801225780f2132825208b8cd69e280f621388ce51d40f317fa8c5034cc3a0db40cb027803202fc8d6007408b0228031027c032257803e17fa97a1b18d7237386168e9801227780ca027822e5ab96c603496b5027c032a5e8dce47e803f00c85fe120801e02f8d3203c811200f822e027ac5e09b403f048a3ba00f411303c80be34c803217f8002362822e027a8f60948107277801251a945e52182069aa409f0048482082825202740f302f803217f8002a5e86c635c8de21d780f208b89de004971e9d5acc6197821d03cc22e0078032000a97a378875e00485fe1b1861625e8d7202f89de03c8106a2e8ab20b290f1041c95e31596d648396de03ec85a9e240f331589de004a75615183465c640bf00ca97a37380bd032c00217f9f2d00cc0fa00c80f200881065eb9cd20ec80ca08883f1041c02203c803203e80ca0ec81b204182220f7410700c802203280f24ad40cb008803203e80ca27383b1032ec7a03240f3b2a80cb00c80fa003810603280f27389a827349b126dd9f760fe8b2611740f30328002041803203e800e16b83b20fe8d7227382420fa8362185845e11981e2334ac2a3838eee23f8ebe3b3ac1606c8542054a3769a28c5206140cb041803200080f20324107008929e008803203e800e04182420ec410703e800e00c80227ca85ae05c83ea0d884660788cd21688eee3b3810606ca8623844107000ab06026d73214f9fce85082aa1434033026a582026803204197aea5aa901041c09a00ca96a215409b00c80fa0038002026867204480226a09b126dd9cda0a8916e098409b00c80fa003809a35c80225eb9a826c49b760889606a6299ee042ac9e5cc409b00c809a04197ae088810a581410702680320428855026c03203e800e000973200897ae6a09cd26c49b76088853e18e9606b09841a67b813e19b9cda1d78a7ea9840330b0810603e800e026815e3758c66044813e9cc861605aa9660088d4a061851216b89f658a8cd28f38eee3bc8ee63afa3263d9902a33f803205485b900ccace000948257f95b2540847a2b7816657795ca00c85b1064c9f658a81e206185c614441872fa8c1e100416b03e800e057809a3758c669cc813e04197327ce8022050d62a0788142061415f04180fa003816e00891ea310837d052c2220dc41430888375041c0fa003809a0008106375813e96d8986a61a99268881c2074893a8b6ab062aa8fe21d54107000810a041815e0bc410bac18001041c0021d78631040c9fa2fd40fb03e87fd03fdaee67081ce61b40fb7cb800103dd48651cab5651940eb3328e0a34f920e2c99985037c10200640bb4148f3204d40a7156a235028c3da29840930bb9579023c1ee1fd407f000875eaa0406735ca97900fc3d6170803d013c0e601f403f019837a6dc40030008d7202e40370099b15001c026582400300085feaac80920009e8600d9cce00d8092001824e00d800217f80a29f380920019e860649b720d6809623585b200f8406622403f9f39cde6c38c6217fad1267a998e4158ff63a890523b3904e8ab86461098b26013828a02d83e208380b60a284260ea858e14888f227a81f203e88c60528b9900dc03600080927a1928d00dc00217f80a2b43800217f9e860018092028ad1200d803e02386c6185845e09294a21058c5699790563fd84262c98b962b3838d023c24a0e1403f00d8002028a7ce024848e001403700085fe028ad12b4380a20009e86001809200d803e0648406456403f46f808e4824037064a7ce7a185fe6de9b1667c8312120aac62548036101989100dc42629f855aaec828a406803e39f9c5a0c0803623040a302480a244740930968007028800217f800602486c619a9321024c00602480a24c8800217f93d60c38096029800650c93d64e286468bf90523b38f8a0009e8650b80a24c893c2134934e10492e61059d25001c0a6028800217f8006a3d86c619a930e4c2801e9d582524c188d64af40bba5e8001001c0a602880027a185fe001ad0e02bd32a4c993024c38c562778646335a6aaa1380ad001c0a602880027a180264ca93264c080062578c562c989de8d7885a02bc83e) (ReplayFast.packedGroup 6 0x94822ea3d85ca0ff405327f88b20d383527468d061eb81c5013c022007ac5e0118002235804ead48462a3d8ab20199e6e0149f99019cab208b964a3409f9a44d96721069655013c04601386d9018cde609683b608b80ad013c022379801e00888d6000ac5e0118aa622e825a9fc981605380321728f0e09c8a7e8024047008804637984620134047000801e008ac5e16ba3de0119dbe015865e012405708486d5012c4ca78c825208b83fd011c0020078022b17a3de13d897a011804a1b0865e08b804ead48ab2592a23a86ea02a0b4913658999da0959645013c00200c80020fd404b008801e000800eb1789de8f78aa6012ab521b5821279b913608b967a59c96765998c5615c8215012c00200c828609698160538f0e09c857229f9ff1011c0220078002003ac5ea1c822e5ab971e5c6834a598403f858803e7f98bbe0b6a215010eade79a403f7eda16100cc25a9a1400b19c8471000c046002800200c84624a7400b002800e00ca9ae002803e003a8f60008032118800a003804600fab42072a01e75780420128e12028a331012c092580404300c803e000800a118a4ee076403f002800e00ca9ae011800a003800200c8462010916e00f9f2a072804e01280a2384404f0008032118800a00381ca27d97aa6dc9b0e0e986ae137a349012c00200c8462002800e011804200f81ca45b9f2a024875e0128cca0f6a9c26aa9b5241390528aba33e3e2a3d697385b23289731012c0021d78046010803e9a58032118800a00381ca45b9b166de9c5a1a785d296f97321568a868a2874288585b22fa80c6018404327d8046002800e00c80429ef9d460129b720ac9b0d012c00a00380421b1861600ca7be751804e06880460158cca0f6a9c26aa818e414982a3e28049015c04600ca7be00280360239b79013c046002800e00c80429ef86c67518616013819a001404f000800a00c846205540430028042015404b10588ad010c032099800b011800a0008032118804a010a7be09d83aeb0c8079010c04a0108d49012c0460008032118804a01397ae9ef82b601d83fa7389c9e6dd99ee1988b3a7dd9b11013c0460008032118804a010a901012c00a00cac32012804eb2a804a00c80020ada7be011846205c80760ae8d7629382ae7268b3a7dd404f00c804a9ef80464a8404b011800a0008032010804a0138dea9748bea0198a0e332806a241897616c88a6279a5860568f6a3dfa326390903617b822233f962a2b381e2102a94a07e888a1e3976901ac1be58a4067019804201192b5013c066010804601340670128042011800a00c8dda0f2ab420b5ac3217b822258a97aa5bb8cd2078857606087b1012c04201190dd010c10a002c04647a8032012800a0119e42482804a011800a00c8dea7908e2e5cc813e010922a1b5861692e84663bb8ece02640436dea6466c5400b01180320128dea019800ab7d80427bd96c1010c0320128dea0028046b7d80667b9804600c804a002a67201a8222010975501ac04601990dd010c04215b804a00c800a99c806601a8ed1002c066011800200c84620029a8254c996e5ff9a1601c9a863328fc63b3905208880d65b082b669a4073002806600ca7be352400b019804600c800a528981a08896429ef9892a189829002c066011800200c846200296060b3800200c84620f9400b019804600080320128dea01ca7be0ad86d611782ca2a4843627d800a6aa955a6bb9b166b89af60788cd21e9815206d400b01180320128002a6b83b237a82ca2a484620a2853e002806ab279752771407301980460008032118807205080dd01cc066011800200c804a37a846231982d60508191019c04600c804a0008462b1e80666a099ee6239b12b279b75019c04647a804a00c8dea000ac7a69386d69ae861601180669ef82b63dca32aa27845e1c681ba314807201f989261b986261caa46637407f0b2828a14f8ca677e40736aa9aee6c59ae20bf9af5019c04a011973246f84dab279229012c00200c846201280460198076a41807201dc03e021407300f804d019c046012803e0008032118a5ca0fe865e09d9732006807201e82ae0ae81620008032118827600682ba0ab807a0fe861605fa7720c69cdd012c00200c846201180660128076581807e088acaa5eb407f000803211882cd01dc04a019804601dacaa01340770128066011800200c846201381fe0fe845e09d801a01e82de0ab80760a782b901dc00200c846209d801aa8680aa04e404f0378282075404b000803201180661188276006804e0124067011800200c84629ef82c25cc806635283721e682d60528142107406700080329ef9732013c75e3ce40470008032118802100fc03237683c900cc03218b80320198046013803217fad0e00f911d013c03e13a800200fab06046404701d8032a5e804e00c804630e927d011c04e00c85fe0118d0a3aa4077013803200f85fe000a97a235875e37385b201d9cce6c39cde6dc9c528c6894e4148f32)) (q (ReplayFast.packedGroup 6 0x3c01e000803a00397ae5e996ee0f0823e0109029003c00200e83fa185845e00c800e734403333280ea413a3f68cfa9e60f09b6d00bdcd267b800f0959b75001c04e008800600d8d76018800e315801e000803a00b8032088957a080856900cc06200d80060038032051a8c6000803a17c81a900cc00600d800200e85f200c89f63328d76315803e34e904e38da3f68cf8cfa5c581e264d833100fc22a018402f000803a00d85f200c800635d8062003801e00b94825bb855e01a964215fa22600f97a501ac06231d802900bc03600c80060188c76007802e00ac00e00a9e9d00bc00200e85f235d822255694a2195802e010842216c900a2faa5ce23395b100cc06200180360258cca0038c7600781ae1b680321174037018800e0018c56019806a00d86c501ac01ea414067018800e000803a04885ca6dd400700192a1017c6167e49b79011c002011400700782520019e31013c04e0199c79013c0720178072013807e71b806a000803a35d804a6998c76025916e00a80fd01fc25201cc01e572801208b9475013cb6231d8dee013405f0949c75013cb6201c86d900ac00e1b6846235c86c6007802a5819cda7388c561e68037000803a11782026dd402b00386da1b1801e000803a17c802a0138662117aa3e00c960a00d9cde409855e83b4033000803a17c8d7200c81e21e1ad1a3159b0d00cc9f6000803a17c861635c957a6aa9b72157896e1bd84220efa4c64138bea29aa33e00c8cf9013c00200e800e1b68d7200792b658a81e28cc8246b4c40438d68e0a144402b27d800200e85f200386da1b1861635c801e19aa8f658a81e2010804e020805e9e38bea0e081464ad81fa00a8e3214197a9017c9f640a903e40da35a38f851207e8e0a051a3320c99609013ccd219a89f6000803a17c861635c801e04b9e5202d83ee2f48ace33e902a391a35a144a44638297b1010c00e1b68bc62f28316049804100ac9f63c592b5009c3b217c81e9007eb06013915a007802a009404f01b8052000807e2c2806e1b68d0a017836e013405f01786d901fc07e1b686c61b08692014404b120804901fc002118835d01ec00200e82120d74073000803a01c9e2e01dc00202c40730008b1200089c200e406f003806101ac2225da4067004822e5de40630188012009801612a80630098429016c38a0d38039014c38e016402701485ae0098d720198062045406701480261b08526000803a0848dda3758b0a3108eea7e1833a1ac84fa12491d5018c05200986c2149800200e80623ba9f860ce84fa01a406301480261b08526000803a0848b0a2ef8dea0c282ca458916a44f916604c9141009c026018800200e922a1b580664828662197aa5a44791be0898222030909a437a8ba4564067014800200e81a648a84662969f867fe97fa02c8d1615087ba0df90de2fd8175009c026019806b004822e44040670148062000803a06980da1198a5a7e197fa02c8d161ee837e05d8bf605b40630148057000835d014c00200e805201880660488056234406717a85be48d4057000803a0d383520188b161ee8b0a0148dea31080561254063014800200e83520178196234405f342849d015c16e0408175014d1ea004ace9013c05e015804eac1800200e81a60d380260b89012004818a234805202c405f007804d015c056a7a8462013800200e81a6aaca6d600788d20d38d0a02c87ba0404057000803a0698351013c016691800200e81a6015804e07a405b0d48039015c00200e81a6043401b000803a006804f1729a25002c0029f38009012c5e600640470d784a5010c3660e5803b462801645f803a010801e0178c2e0db801645f801e00e8042017801201b825e79b40430078fe603b403b462803a005917e01b8012009804208b965e5968546011804a59ea756598404b596965e005917e01b8dce7c29661011c016008917d00ec03a6508043004a7c500ec04679a803a010804a63b8046533adea005917e9f3994a157896e01b823a118805664f86526418cd6749a79e29aaa66645403b010804a63b8046533855e316800e005917e01b9196013805606b861619c994a641a65607885d24139052858a3f63b3803a0e88231015c016033917d013c04679a404b9f78047005917e46280be008402f195802d010c01645f802646240330da833e843a11a321a0ed009c032008a3de0098042b1e801208b80e5010c022009aa42118a3de00cac7a0538d8a0ed40270088032010802211880260384043016ac5e007403300c802201080220118032019801e015aadeb1780268f7804e1b685ae012404f01180320078056ab780261b0804d015c026038802200980320078066015ac5e01885ae39c83ba7c3a7f1018c01e008802600c8066b17a3de018801e23588ba179a6a1015c0228f780260ed404301586c500cc026011801e000804200c4047b2a8045019e8f6084ad09013c022007ac5e0194047013800279a804e008801eb178046019e3de1329e32) (ReplayFast.packedGroup 3 0x8b929500ec02e00c8d0a009800100cc00201e805a34b836e00c807a127402f000802e0144037001a33100cc01e352402f0848055003c77a001800d000c00200e402b0cb8b15009c32e2c2400f0038046019400f0ec800e7379ce25ec819e00b84be67c9cd606b80020178039003c00200e804a00380320099cda12f9a81009c3b200b801e000803a00984be0259b0e58099ea00a81ce04a40335ea84be5b0400f000803a0ec800e00b97ae5e983c240aa35a00ca8f65bb40333328c62959a7e208d402f09f8279003c00200e83b2003ad0e00b97a65a585f22b8840e2c2a191))) (q (q (ReplayFast.packedGroup 2 0x6cd0a006836e05e401b01b8d720e0849600640230048005003c0321de8dda37a8de600a800237981fe00c8dda34b8022003403301b8076016402f01b86d900ac036038400701e802e00e8dea3768032342805a010802a1de800600f402b00b800200c8d0a00a404334b800100fd12a) (ReplayFast.packedGroup 1 0x1eb4e000c02e01b805201b805a000801e010400300380060008de20094007006800a001401b00380321ef8dee342802200688de0db816d)) (ReplayFast.packedGroup 0 0xa00580060009109002c0120008429))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check2 : (runProg 6 (evenMask 217) (after1,get4 after1 0) part2).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1.H4 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  have zu := m.upC
  have zp := m.poolC
  have zl := m.lowC
  have zb := m.bitC
  let f := assign z
  dsimp only
  have Z18:=zl 0 0 [1,2,4,8,16,32] (by decide)
  have Z141:=m.sepC 3 (by decide)
  have Z157:=zu 3 0 [1,19,35] (by decide)
  have Z160:=zu 3 0 [7,19,35] (by decide)
  have Z161:=zu 3 0 [11,19,35] (by decide)
  have Z162:=zl 3 0 [2,1,7,11,19] (by decide)
  have Z164:=zl 3 0 [2,1,7,19,35] (by decide)
  have Z165:=zl 3 0 [2,1,11,19,35] (by decide)
  have Z184:=zu 3 1 [7,11,19] (by decide)
  have Z185:=zu 3 1 [7,11,35] (by decide)
  have Z186:=zu 3 1 [7,19,35] (by decide)
  have Z187:=zu 3 1 [11,19,35] (by decide)
  have Z189:=zl 3 1 [2,1,7,11,35] (by decide)
  have Z190:=zl 3 1 [2,1,7,19,35] (by decide)
  have Z191:=zl 3 1 [2,1,11,19,35] (by decide)
  have Z192:=zl 3 1 [2,7,11,19,35] (by decide)
  have Z247:=m.sepC 5 (by decide)
  have Z249:=zu 5 0 [4,7,13] (by decide)
  have Z258:=zu 5 0 [7,1,13] (by decide)
  have Z261:=zu 5 0 [7,13,21] (by decide)
  have Z262:=zu 5 0 [7,13,37] (by decide)
  have Z267:=zu 5 0 [13,21,37] (by decide)
  have Z270:=zl 5 0 [4,7,1,21,37] (by decide)
  have Z289:=zu 5 1 [7,21,37] (by decide)
  have Z294:=zl 5 1 [4,7,1,13,21] (by decide)
  have Z295:=zl 5 1 [4,7,1,13,37] (by decide)
  have Z296:=zl 5 1 [4,7,1,21,37] (by decide)
  have Z297:=zl 5 1 [4,7,13,21,37] (by decide)
  have Z298:=zl 5 1 [4,1,13,21,37] (by decide)
  have Z300:=m.sepC 6 (by decide)
  have Z307:=zu 6 0 [7,2,38] (by decide)
  have Z314:=zu 6 0 [4,14,22] (by decide)
  have Z317:=zu 6 0 [2,14,22] (by decide)
  have Z320:=zu 6 0 [14,22,38] (by decide)
  have Z323:=zl 6 0 [7,4,2,22,38] (by decide)
  have Z334:=zu 6 1 [7,14,22] (by decide)
  have Z335:=zu 6 1 [7,14,38] (by decide)
  have Z336:=zu 6 1 [7,22,38] (by decide)
  have Z346:=zu 6 1 [14,22,38] (by decide)
  have Z347:=zl 6 1 [7,4,2,14,22] (by decide)
  have Z348:=zl 6 1 [7,4,2,14,38] (by decide)
  have Z349:=zl 6 1 [7,4,2,22,38] (by decide)
  have Z350:=zl 6 1 [7,4,14,22,38] (by decide)
  have Z352:=zl 6 1 [4,2,14,22,38] (by decide)
  have Z353:=m.sepC 7 (by decide)
  have Z355:=zu 7 0 [6,5,15] (by decide)
  have Z362:=zu 7 0 [6,15,39] (by decide)
  have Z364:=zu 7 0 [5,3,15] (by decide)
  have Z366:=zu 7 0 [5,3,39] (by decide)
  have Z367:=zu 7 0 [5,15,23] (by decide)
  have Z368:=zu 7 0 [5,15,39] (by decide)
  have Z370:=zu 7 0 [3,15,23] (by decide)
  have Z372:=zu 7 0 [3,23,39] (by decide)
  have Z373:=zu 7 0 [15,23,39] (by decide)
  have Z380:=zu 7 1 [6,5,3] (by decide)
  have Z383:=zu 7 1 [6,5,39] (by decide)
  have Z386:=zu 7 1 [6,3,39] (by decide)
  have Z392:=zu 7 1 [5,3,39] (by decide)
  have Z400:=zl 7 1 [6,5,3,15,23] (by decide)
  have Z403:=zl 7 1 [6,5,15,23,39] (by decide)
  have Z404:=zl 7 1 [6,3,15,23,39] (by decide)
  have Z405:=zl 7 1 [5,3,15,23,39] (by decide)
  have Z429:=zl 8 0 [9,10,12,24,40] (by decide)
  have Z459:=m.sepC 9 (by decide)
  have Z465:=zu 9 0 [8,13,25] (by decide)
  have Z466:=zu 9 0 [8,13,41] (by decide)
  have Z471:=zu 9 0 [11,13,25] (by decide)
  have Z472:=zu 9 0 [11,13,41] (by decide)
  have Z475:=zu 9 0 [11,25,41] (by decide)
  have Z476:=zu 9 0 [13,1,25] (by decide)
  have Z477:=zu 9 0 [13,1,41] (by decide)
  have Z478:=zu 9 0 [13,25,41] (by decide)
  have Z501:=zu 9 1 [11,25,41] (by decide)
  have Z506:=zl 9 1 [8,11,13,1,25] (by decide)
  have Z507:=zl 9 1 [8,11,13,1,41] (by decide)
  have Z510:=zl 9 1 [8,13,1,25,41] (by decide)
  have Z511:=zl 9 1 [11,13,1,25,41] (by decide)
  have Z512:=m.sepC 10 (by decide)
  have Z559:=zl 10 1 [11,8,14,2,26] (by decide)
  have Z565:=m.sepC 11 (by decide)
  have Z576:=zu 11 0 [9,15,3] (by decide)
  have Z577:=zu 11 0 [9,15,27] (by decide)
  have Z579:=zu 11 0 [9,3,27] (by decide)
  have Z582:=zu 11 0 [15,3,27] (by decide)
  have Z589:=zl 11 0 [10,9,3,27,43] (by decide)
  have Z593:=zu 11 1 [10,9,3] (by decide)
  have Z606:=zu 11 1 [9,3,43] (by decide)
  have Z612:=zl 11 1 [10,9,15,3,27] (by decide)
  have Z613:=zl 11 1 [10,9,15,3,43] (by decide)
  have Z614:=zl 11 1 [10,9,15,27,43] (by decide)
  have Z615:=zl 11 1 [10,9,3,27,43] (by decide)
  have Z616:=zl 11 1 [10,15,3,27,43] (by decide)
  have Z617:=zl 11 1 [9,15,3,27,43] (by decide)
  have Z618:=m.sepC 12 (by decide)
  have Z622:=zu 12 0 [13,14,44] (by decide)
  have Z628:=zu 12 0 [13,28,44] (by decide)
  have Z665:=zl 12 1 [13,14,8,4,28] (by decide)
  have Z682:=zu 13 0 [15,9,5] (by decide)
  have Z683:=zu 13 0 [15,9,29] (by decide)
  have Z685:=zu 13 0 [15,5,29] (by decide)
  have Z696:=zl 13 0 [12,9,5,29,45] (by decide)
  have Z724:=m.sepC 14 (by decide)
  have Z750:=zl 14 0 [12,10,6,30,46] (by decide)
  have Z764:=zu 14 1 [12,6,30] (by decide)
  have Z767:=zu 14 1 [10,6,30] (by decide)
  have Z772:=zl 14 1 [15,12,10,6,46] (by decide)
  have Z773:=zl 14 1 [15,12,10,30,46] (by decide)
  have Z774:=zl 14 1 [15,12,6,30,46] (by decide)
  have Z775:=zl 14 1 [15,10,6,30,46] (by decide)
  have Z776:=zl 14 1 [12,10,6,30,46] (by decide)
  have Z778:=zu 15 0 [14,13,11] (by decide)
  have Z779:=zu 15 0 [14,13,7] (by decide)
  have Z780:=zu 15 0 [14,13,31] (by decide)
  have Z781:=zu 15 0 [14,13,47] (by decide)
  have Z782:=zu 15 0 [14,11,7] (by decide)
  have Z783:=zu 15 0 [14,11,31] (by decide)
  have Z784:=zu 15 0 [14,11,47] (by decide)
  have Z785:=zu 15 0 [14,7,31] (by decide)
  have Z786:=zu 15 0 [14,7,47] (by decide)
  have Z787:=zu 15 0 [14,31,47] (by decide)
  have Z788:=zu 15 0 [13,11,7] (by decide)
  have Z789:=zu 15 0 [13,11,31] (by decide)
  have Z790:=zu 15 0 [13,11,47] (by decide)
  have Z791:=zu 15 0 [13,7,31] (by decide)
  have Z792:=zu 15 0 [13,7,47] (by decide)
  have Z793:=zu 15 0 [13,31,47] (by decide)
  have Z794:=zu 15 0 [11,7,31] (by decide)
  have Z795:=zu 15 0 [11,7,47] (by decide)
  have Z796:=zu 15 0 [11,31,47] (by decide)
  have Z797:=zu 15 0 [7,31,47] (by decide)
  have Z894:=zu 17 0 [19,21,25] (by decide)
  have Z904:=zl 17 0 [16,19,21,25,1] (by decide)
  have Z905:=zl 17 0 [16,19,21,25,49] (by decide)
  have Z906:=zl 17 0 [16,19,21,1,49] (by decide)
  have Z907:=zl 17 0 [16,19,25,1,49] (by decide)
  have Z908:=zl 17 0 [16,21,25,1,49] (by decide)
  have Z941:=zu 18 0 [19,22,26] (by decide)
  have Z953:=zu 18 0 [22,26,2] (by decide)
  have Z954:=zu 18 0 [22,26,50] (by decide)
  have Z957:=zl 18 0 [19,16,22,26,2] (by decide)
  have Z958:=zl 18 0 [19,16,22,26,50] (by decide)
  have Z959:=zl 18 0 [19,16,22,2,50] (by decide)
  have Z960:=zl 18 0 [19,16,26,2,50] (by decide)
  have Z989:=m.sepC 19 (by decide)
  have Z990:=zu 19 0 [18,17,23] (by decide)
  have Z991:=zu 19 0 [18,17,27] (by decide)
  have Z992:=zu 19 0 [18,17,3] (by decide)
  have Z993:=zu 19 0 [18,17,51] (by decide)
  have Z994:=zu 19 0 [18,23,27] (by decide)
  have Z995:=zu 19 0 [18,23,3] (by decide)
  have Z996:=zu 19 0 [18,23,51] (by decide)
  have Z997:=zu 19 0 [18,27,3] (by decide)
  have Z998:=zu 19 0 [18,27,51] (by decide)
  have Z999:=zu 19 0 [18,3,51] (by decide)
  have Z1000:=zu 19 0 [17,23,27] (by decide)
  have Z1001:=zu 19 0 [17,23,3] (by decide)
  have Z1002:=zu 19 0 [17,23,51] (by decide)
  have Z1003:=zu 19 0 [17,27,3] (by decide)
  have Z1004:=zu 19 0 [17,27,51] (by decide)
  have Z1005:=zu 19 0 [17,3,51] (by decide)
  have Z1006:=zu 19 0 [23,27,3] (by decide)
  have Z1007:=zu 19 0 [23,27,51] (by decide)
  have Z1008:=zu 19 0 [23,3,51] (by decide)
  have Z1009:=zu 19 0 [27,3,51] (by decide)
  have Z1010:=zl 19 0 [18,17,23,27,3] (by decide)
  have Z1011:=zl 19 0 [18,17,23,27,51] (by decide)
  have Z1014:=zl 19 0 [18,23,27,3,51] (by decide)
  have Z1036:=zl 19 1 [18,17,23,27,3] (by decide)
  have Z1037:=zl 19 1 [18,17,23,27,51] (by decide)
  have Z1038:=zl 19 1 [18,17,23,3,51] (by decide)
  have Z1039:=zl 19 1 [18,17,27,3,51] (by decide)
  have Z1040:=zl 19 1 [18,23,27,3,51] (by decide)
  have Z1041:=zl 19 1 [17,23,27,3,51] (by decide)
  have Z1044:=zu 20 0 [21,22,28] (by decide)
  have Z1056:=zu 20 0 [22,28,4] (by decide)
  have Z1057:=zu 20 0 [22,28,52] (by decide)
  have Z1065:=zl 20 0 [21,22,16,4,52] (by decide)
  have Z1095:=m.sepC 21 (by decide)
  have Z1096:=zu 21 0 [20,23,17] (by decide)
  have Z1097:=zu 21 0 [20,23,29] (by decide)
  have Z1098:=zu 21 0 [20,23,5] (by decide)
  have Z1099:=zu 21 0 [20,23,53] (by decide)
  have Z1100:=zu 21 0 [20,17,29] (by decide)
  have Z1101:=zu 21 0 [20,17,5] (by decide)
  have Z1102:=zu 21 0 [20,17,53] (by decide)
  have Z1103:=zu 21 0 [20,29,5] (by decide)
  have Z1104:=zu 21 0 [20,29,53] (by decide)
  have Z1105:=zu 21 0 [20,5,53] (by decide)
  have Z1106:=zu 21 0 [23,17,29] (by decide)
  have Z1107:=zu 21 0 [23,17,5] (by decide)
  have Z1108:=zu 21 0 [23,17,53] (by decide)
  have Z1109:=zu 21 0 [23,29,5] (by decide)
  have Z1110:=zu 21 0 [23,29,53] (by decide)
  have Z1111:=zu 21 0 [23,5,53] (by decide)
  have Z1112:=zu 21 0 [17,29,5] (by decide)
  have Z1113:=zu 21 0 [17,29,53] (by decide)
  have Z1114:=zu 21 0 [17,5,53] (by decide)
  have Z1115:=zu 21 0 [29,5,53] (by decide)
  have Z1119:=zl 21 0 [20,23,29,5,53] (by decide)
  have Z1141:=zu 21 1 [29,5,53] (by decide)
  have Z1142:=zl 21 1 [20,23,17,29,5] (by decide)
  have Z1143:=zl 21 1 [20,23,17,29,53] (by decide)
  have Z1144:=zl 21 1 [20,23,17,5,53] (by decide)
  have Z1145:=zl 21 1 [20,23,29,5,53] (by decide)
  have Z1147:=zl 21 1 [23,17,29,5,53] (by decide)
  have Z1148:=m.sepC 22 (by decide)
  have Z1149:=zu 22 0 [23,20,18] (by decide)
  have Z1150:=zu 22 0 [23,20,30] (by decide)
  have Z1151:=zu 22 0 [23,20,6] (by decide)
  have Z1152:=zu 22 0 [23,20,54] (by decide)
  have Z1153:=zu 22 0 [23,18,30] (by decide)
  have Z1154:=zu 22 0 [23,18,6] (by decide)
  have Z1155:=zu 22 0 [23,18,54] (by decide)
  have Z1158:=zu 22 0 [23,6,54] (by decide)
  have Z1159:=zu 22 0 [20,18,30] (by decide)
  have Z1160:=zu 22 0 [20,18,6] (by decide)
  have Z1161:=zu 22 0 [20,18,54] (by decide)
  have Z1163:=zu 22 0 [20,30,54] (by decide)
  have Z1164:=zu 22 0 [20,6,54] (by decide)
  have Z1166:=zu 22 0 [18,30,54] (by decide)
  have Z1167:=zu 22 0 [18,6,54] (by decide)
  have Z1169:=zl 22 0 [23,20,18,30,6] (by decide)
  have Z1170:=zl 22 0 [23,20,18,30,54] (by decide)
  have Z1172:=zl 22 0 [23,20,30,6,54] (by decide)
  have Z1173:=zl 22 0 [23,18,30,6,54] (by decide)
  have Z1194:=zu 22 1 [30,6,54] (by decide)
  have Z1195:=zl 22 1 [23,20,18,30,6] (by decide)
  have Z1196:=zl 22 1 [23,20,18,30,54] (by decide)
  have Z1197:=zl 22 1 [23,20,18,6,54] (by decide)
  have Z1198:=zl 22 1 [23,20,30,6,54] (by decide)
  have Z1202:=zu 23 0 [22,21,19] (by decide)
  have Z1203:=zu 23 0 [22,21,31] (by decide)
  have Z1204:=zu 23 0 [22,21,7] (by decide)
  have Z1205:=zu 23 0 [22,21,55] (by decide)
  have Z1206:=zu 23 0 [22,19,31] (by decide)
  have Z1207:=zu 23 0 [22,19,7] (by decide)
  have Z1208:=zu 23 0 [22,19,55] (by decide)
  have Z1209:=zu 23 0 [22,31,7] (by decide)
  have Z1210:=zu 23 0 [22,31,55] (by decide)
  have Z1211:=zu 23 0 [22,7,55] (by decide)
  have Z1212:=zu 23 0 [21,19,31] (by decide)
  have Z1213:=zu 23 0 [21,19,7] (by decide)
  have Z1214:=zu 23 0 [21,19,55] (by decide)
  have Z1215:=zu 23 0 [21,31,7] (by decide)
  have Z1216:=zu 23 0 [21,31,55] (by decide)
  have Z1217:=zu 23 0 [21,7,55] (by decide)
  have Z1218:=zu 23 0 [19,31,7] (by decide)
  have Z1219:=zu 23 0 [19,31,55] (by decide)
  have Z1220:=zu 23 0 [19,7,55] (by decide)
  have Z1221:=zu 23 0 [31,7,55] (by decide)
  have Z1222:=zl 23 0 [22,21,19,31,7] (by decide)
  have Z1223:=zl 23 0 [22,21,19,31,55] (by decide)
  have Z1224:=zl 23 0 [22,21,19,7,55] (by decide)
  have Z1226:=zl 23 0 [22,19,31,7,55] (by decide)
  have Z1227:=zl 23 0 [21,19,31,7,55] (by decide)
  have Z1255:=zu 24 0 [25,26,28] (by decide)
  have Z1258:=zu 24 0 [25,26,56] (by decide)
  have Z1266:=zu 24 0 [26,28,8] (by decide)
  have Z1267:=zu 24 0 [26,28,56] (by decide)
  have Z1276:=zl 24 0 [25,26,28,16,56] (by decide)
  have Z1278:=zl 24 0 [25,26,16,8,56] (by decide)
  have Z1279:=zl 24 0 [25,28,16,8,56] (by decide)
  have Z1307:=m.sepC 25 (by decide)
  have Z1308:=zu 25 0 [24,27,29] (by decide)
  have Z1309:=zu 25 0 [24,27,17] (by decide)
  have Z1310:=zu 25 0 [24,27,9] (by decide)
  have Z1311:=zu 25 0 [24,27,57] (by decide)
  have Z1312:=zu 25 0 [24,29,17] (by decide)
  have Z1313:=zu 25 0 [24,29,9] (by decide)
  have Z1314:=zu 25 0 [24,29,57] (by decide)
  have Z1315:=zu 25 0 [24,17,9] (by decide)
  have Z1316:=zu 25 0 [24,17,57] (by decide)
  have Z1317:=zu 25 0 [24,9,57] (by decide)
  have Z1318:=zu 25 0 [27,29,17] (by decide)
  have Z1320:=zu 25 0 [27,29,57] (by decide)
  have Z1321:=zu 25 0 [27,17,9] (by decide)
  have Z1322:=zu 25 0 [27,17,57] (by decide)
  have Z1323:=zu 25 0 [27,9,57] (by decide)
  have Z1324:=zu 25 0 [29,17,9] (by decide)
  have Z1325:=zu 25 0 [29,17,57] (by decide)
  have Z1326:=zu 25 0 [29,9,57] (by decide)
  have Z1327:=zu 25 0 [17,9,57] (by decide)
  have Z1328:=zl 25 0 [24,27,29,17,9] (by decide)
  have Z1330:=zl 25 0 [24,27,29,9,57] (by decide)
  have Z1332:=zl 25 0 [24,29,17,9,57] (by decide)
  have Z1352:=zu 25 1 [29,9,57] (by decide)
  have Z1354:=zl 25 1 [24,27,29,17,9] (by decide)
  have Z1355:=zl 25 1 [24,27,29,17,57] (by decide)
  have Z1356:=zl 25 1 [24,27,29,9,57] (by decide)
  have Z1357:=zl 25 1 [24,27,17,9,57] (by decide)
  have Z1359:=zl 25 1 [27,29,17,9,57] (by decide)
  have Z1360:=m.sepC 26 (by decide)
  have Z1361:=zu 26 0 [27,24,30] (by decide)
  have Z1362:=zu 26 0 [27,24,18] (by decide)
  have Z1363:=zu 26 0 [27,24,10] (by decide)
  have Z1365:=zu 26 0 [27,30,18] (by decide)
  have Z1368:=zu 26 0 [27,18,10] (by decide)
  have Z1381:=zl 26 0 [27,24,30,18,10] (by decide)
  have Z1382:=zl 26 0 [27,24,30,18,58] (by decide)
  have Z1383:=zl 26 0 [27,24,30,10,58] (by decide)
  have Z1384:=zl 26 0 [27,24,18,10,58] (by decide)
  have Z1385:=zl 26 0 [27,30,18,10,58] (by decide)
  have Z1386:=zl 26 0 [24,30,18,10,58] (by decide)
  have Z1407:=zl 26 1 [27,24,30,18,10] (by decide)
  have Z1408:=zl 26 1 [27,24,30,18,58] (by decide)
  have Z1409:=zl 26 1 [27,24,30,10,58] (by decide)
  have Z1410:=zl 26 1 [27,24,18,10,58] (by decide)
  have Z1411:=zl 26 1 [27,30,18,10,58] (by decide)
  have Z1414:=zu 27 0 [26,25,31] (by decide)
  have Z1415:=zu 27 0 [26,25,19] (by decide)
  have Z1416:=zu 27 0 [26,25,11] (by decide)
  have Z1417:=zu 27 0 [26,25,59] (by decide)
  have Z1418:=zu 27 0 [26,31,19] (by decide)
  have Z1419:=zu 27 0 [26,31,11] (by decide)
  have Z1420:=zu 27 0 [26,31,59] (by decide)
  have Z1421:=zu 27 0 [26,19,11] (by decide)
  have Z1422:=zu 27 0 [26,19,59] (by decide)
  have Z1423:=zu 27 0 [26,11,59] (by decide)
  have Z1424:=zu 27 0 [25,31,19] (by decide)
  have Z1425:=zu 27 0 [25,31,11] (by decide)
  have Z1426:=zu 27 0 [25,31,59] (by decide)
  have Z1427:=zu 27 0 [25,19,11] (by decide)
  have Z1428:=zu 27 0 [25,19,59] (by decide)
  have Z1429:=zu 27 0 [25,11,59] (by decide)
  have Z1431:=zu 27 0 [31,19,59] (by decide)
  have Z1433:=zu 27 0 [19,11,59] (by decide)
  have Z1434:=zl 27 0 [26,25,31,19,11] (by decide)
  have Z1436:=zl 27 0 [26,25,31,11,59] (by decide)
  have Z1439:=zl 27 0 [25,31,19,11,59] (by decide)
  have Z1471:=zu 28 0 [29,24,20] (by decide)
  have Z1477:=zu 28 0 [30,24,20] (by decide)
  have Z1484:=zu 28 0 [24,20,60] (by decide)
  have Z1487:=zl 28 0 [29,30,24,20,12] (by decide)
  have Z1488:=zl 28 0 [29,30,24,20,60] (by decide)
  have Z1489:=zl 28 0 [29,30,24,12,60] (by decide)
  have Z1490:=zl 28 0 [29,30,20,12,60] (by decide)
  have Z1491:=zl 28 0 [29,24,20,12,60] (by decide)
  have Z1519:=m.sepC 29 (by decide)
  have Z1520:=zu 29 0 [28,31,25] (by decide)
  have Z1522:=zu 29 0 [28,31,13] (by decide)
  have Z1523:=zu 29 0 [28,31,61] (by decide)
  have Z1524:=zu 29 0 [28,25,21] (by decide)
  have Z1525:=zu 29 0 [28,25,13] (by decide)
  have Z1526:=zu 29 0 [28,25,61] (by decide)
  have Z1527:=zu 29 0 [28,21,13] (by decide)
  have Z1528:=zu 29 0 [28,21,61] (by decide)
  have Z1529:=zu 29 0 [28,13,61] (by decide)
  have Z1531:=zu 29 0 [31,25,13] (by decide)
  have Z1532:=zu 29 0 [31,25,61] (by decide)
  have Z1533:=zu 29 0 [31,21,13] (by decide)
  have Z1535:=zu 29 0 [31,13,61] (by decide)
  have Z1536:=zu 29 0 [25,21,13] (by decide)
  have Z1537:=zu 29 0 [25,21,61] (by decide)
  have Z1538:=zu 29 0 [25,13,61] (by decide)
  have Z1539:=zu 29 0 [21,13,61] (by decide)
  have Z1556:=zu 29 1 [31,25,21] (by decide)
  have Z1558:=zu 29 1 [31,25,61] (by decide)
  have Z1560:=zu 29 1 [31,21,61] (by decide)
  have Z1563:=zu 29 1 [25,21,61] (by decide)
  have Z1566:=zl 29 1 [28,31,25,21,13] (by decide)
  have Z1568:=zl 29 1 [28,31,25,13,61] (by decide)
  have Z1569:=zl 29 1 [28,31,21,13,61] (by decide)
  have Z1570:=zl 29 1 [28,25,21,13,61] (by decide)
  have Z1572:=m.sepC 30 (by decide)
  have Z1573:=zu 30 0 [31,28,26] (by decide)
  have Z1574:=zu 30 0 [31,28,22] (by decide)
  have Z1576:=zu 30 0 [31,28,62] (by decide)
  have Z1577:=zu 30 0 [31,26,22] (by decide)
  have Z1579:=zu 30 0 [31,26,62] (by decide)
  have Z1581:=zu 30 0 [31,22,62] (by decide)
  have Z1582:=zu 30 0 [31,14,62] (by decide)
  have Z1583:=zu 30 0 [28,26,22] (by decide)
  have Z1584:=zu 30 0 [28,26,14] (by decide)
  have Z1585:=zu 30 0 [28,26,62] (by decide)
  have Z1586:=zu 30 0 [28,22,14] (by decide)
  have Z1587:=zu 30 0 [28,22,62] (by decide)
  have Z1588:=zu 30 0 [28,14,62] (by decide)
  have Z1589:=zu 30 0 [26,22,14] (by decide)
  have Z1590:=zu 30 0 [26,22,62] (by decide)
  have Z1591:=zu 30 0 [26,14,62] (by decide)
  have Z1592:=zu 30 0 [22,14,62] (by decide)
  have Z1603:=zu 30 1 [31,26,22] (by decide)
  have Z1604:=zu 30 1 [31,26,14] (by decide)
  have Z1605:=zu 30 1 [31,26,62] (by decide)
  have Z1606:=zu 30 1 [31,22,14] (by decide)
  have Z1607:=zu 30 1 [31,22,62] (by decide)
  have Z1608:=zu 30 1 [31,14,62] (by decide)
  have Z1615:=zu 30 1 [26,22,14] (by decide)
  have Z1617:=zu 30 1 [26,14,62] (by decide)
  have Z1618:=zu 30 1 [22,14,62] (by decide)
  have Z1619:=zl 30 1 [31,28,26,22,14] (by decide)
  have Z1620:=zl 30 1 [31,28,26,22,62] (by decide)
  have Z1622:=zl 30 1 [31,28,22,14,62] (by decide)
  have Z1624:=zl 30 1 [28,26,22,14,62] (by decide)
  have Z1625:=m.sepC 31 (by decide)
  have Z1628:=zu 31 0 [30,29,15] (by decide)
  have Z1631:=zu 31 0 [30,27,15] (by decide)
  have Z1633:=zu 31 0 [30,23,15] (by decide)
  have Z1635:=zu 31 0 [30,15,63] (by decide)
  have Z1637:=zu 31 0 [29,27,15] (by decide)
  have Z1639:=zu 31 0 [29,23,15] (by decide)
  have Z1641:=zu 31 0 [29,15,63] (by decide)
  have Z1642:=zu 31 0 [27,23,15] (by decide)
  have Z1644:=zu 31 0 [27,15,63] (by decide)
  have Z1645:=zu 31 0 [23,15,63] (by decide)
  have Z1647:=zl 31 0 [30,29,27,23,63] (by decide)
  have Z1655:=zu 31 1 [30,29,63] (by decide)
  have Z1672:=zl 31 1 [30,29,27,23,15] (by decide)
  have Z1673:=zl 31 1 [30,29,27,23,63] (by decide)
  have Z1674:=zl 31 1 [30,29,27,15,63] (by decide)
  have Z1675:=zl 31 1 [30,29,23,15,63] (by decide)
  have Z1676:=zl 31 1 [30,27,23,15,63] (by decide)
  have Z1677:=zl 31 1 [29,27,23,15,63] (by decide)
  have Z1731:=m.sepC 33 (by decide)
  have Z1742:=zu 33 0 [35,37,41] (by decide)
  have Z1754:=zl 33 0 [32,35,37,49,1] (by decide)
  have Z1756:=zl 33 0 [32,37,41,49,1] (by decide)
  have Z1768:=zu 33 1 [35,37,41] (by decide)
  have Z1779:=zl 33 1 [32,35,37,41,1] (by decide)
  have Z1780:=zl 33 1 [32,35,37,49,1] (by decide)
  have Z1781:=zl 33 1 [32,35,41,49,1] (by decide)
  have Z1782:=zl 33 1 [32,37,41,49,1] (by decide)
  have Z1784:=m.sepC 34 (by decide)
  have Z1833:=zl 34 1 [35,32,38,50,2] (by decide)
  have Z1837:=m.sepC 35 (by decide)
  have Z1849:=zu 35 0 [33,39,51] (by decide)
  have Z1850:=zu 35 0 [33,39,3] (by decide)
  have Z1853:=zu 35 0 [33,51,3] (by decide)
  have Z1856:=zu 35 0 [39,51,3] (by decide)
  have Z1858:=zl 35 0 [34,33,39,43,51] (by decide)
  have Z1859:=zl 35 0 [34,33,39,43,3] (by decide)
  have Z1862:=zl 35 0 [34,39,43,51,3] (by decide)
  have Z1863:=zl 35 0 [33,39,43,51,3] (by decide)
  have Z1875:=zu 35 1 [33,39,51] (by decide)
  have Z1876:=zu 35 1 [33,39,3] (by decide)
  have Z1879:=zu 35 1 [33,51,3] (by decide)
  have Z1882:=zu 35 1 [39,51,3] (by decide)
  have Z1884:=zl 35 1 [34,33,39,43,51] (by decide)
  have Z1885:=zl 35 1 [34,33,39,43,3] (by decide)
  have Z1886:=zl 35 1 [34,33,39,51,3] (by decide)
  have Z1887:=zl 35 1 [34,33,43,51,3] (by decide)
  have Z1888:=zl 35 1 [34,39,43,51,3] (by decide)
  have Z1889:=zl 35 1 [33,39,43,51,3] (by decide)
  have Z1890:=m.sepC 36 (by decide)
  have Z1913:=zl 36 0 [37,38,32,52,4] (by decide)
  have Z1943:=m.sepC 37 (by decide)
  have Z1944:=zu 37 0 [36,39,33] (by decide)
  have Z1946:=zu 37 0 [36,39,53] (by decide)
  have Z1947:=zu 37 0 [36,39,5] (by decide)
  have Z1950:=zu 37 0 [36,33,5] (by decide)
  have Z1953:=zu 37 0 [36,53,5] (by decide)
  have Z1955:=zu 37 0 [39,33,53] (by decide)
  have Z1956:=zu 37 0 [39,33,5] (by decide)
  have Z1961:=zu 37 0 [33,45,5] (by decide)
  have Z1962:=zu 37 0 [33,53,5] (by decide)
  have Z1965:=zl 37 0 [36,39,33,45,5] (by decide)
  have Z1967:=zl 37 0 [36,39,45,53,5] (by decide)
  have Z1969:=zl 37 0 [39,33,45,53,5] (by decide)
  have Z1979:=zu 37 1 [36,53,5] (by decide)
  have Z1982:=zu 37 1 [39,33,5] (by decide)
  have Z1985:=zu 37 1 [39,53,5] (by decide)
  have Z1988:=zu 37 1 [33,53,5] (by decide)
  have Z1989:=zu 37 1 [45,53,5] (by decide)
  have Z1990:=zl 37 1 [36,39,33,45,53] (by decide)
  have Z1991:=zl 37 1 [36,39,33,45,5] (by decide)
  have Z1992:=zl 37 1 [36,39,33,53,5] (by decide)
  have Z1993:=zl 37 1 [36,39,45,53,5] (by decide)
  have Z1994:=zl 37 1 [36,33,45,53,5] (by decide)
  have Z1995:=zl 37 1 [39,33,45,53,5] (by decide)
  have Z1996:=m.sepC 38 (by decide)
  have Z1999:=zu 38 0 [39,36,54] (by decide)
  have Z2008:=zu 38 0 [36,34,54] (by decide)
  have Z2009:=zu 38 0 [36,34,6] (by decide)
  have Z2012:=zu 38 0 [36,54,6] (by decide)
  have Z2017:=zl 38 0 [39,36,34,46,54] (by decide)
  have Z2018:=zl 38 0 [39,36,34,46,6] (by decide)
  have Z2020:=zl 38 0 [39,36,46,54,6] (by decide)
  have Z2021:=zl 38 0 [39,34,46,54,6] (by decide)
  have Z2022:=zl 38 0 [36,34,46,54,6] (by decide)
  have Z2028:=zu 38 1 [39,34,54] (by decide)
  have Z2032:=zu 38 1 [39,54,6] (by decide)
  have Z2034:=zu 38 1 [36,34,54] (by decide)
  have Z2041:=zu 38 1 [34,54,6] (by decide)
  have Z2043:=zl 38 1 [39,36,34,46,54] (by decide)
  have Z2044:=zl 38 1 [39,36,34,46,6] (by decide)
  have Z2046:=zl 38 1 [39,36,46,54,6] (by decide)
  have Z2047:=zl 38 1 [39,34,46,54,6] (by decide)
  have Z2048:=zl 38 1 [36,34,46,54,6] (by decide)
  have Z2049:=m.sepC 39 (by decide)
  have Z2050:=zu 39 0 [38,37,35] (by decide)
  have Z2051:=zu 39 0 [38,37,47] (by decide)
  have Z2052:=zu 39 0 [38,37,55] (by decide)
  have Z2054:=zu 39 0 [38,35,47] (by decide)
  have Z2055:=zu 39 0 [38,35,55] (by decide)
  have Z2057:=zu 39 0 [38,47,55] (by decide)
  have Z2058:=zu 39 0 [38,47,7] (by decide)
  have Z2060:=zu 39 0 [37,35,47] (by decide)
  have Z2061:=zu 39 0 [37,35,55] (by decide)
  have Z2063:=zu 39 0 [37,47,55] (by decide)
  have Z2064:=zu 39 0 [37,47,7] (by decide)
  have Z2065:=zu 39 0 [37,55,7] (by decide)
  have Z2066:=zu 39 0 [35,47,55] (by decide)
  have Z2067:=zu 39 0 [35,47,7] (by decide)
  have Z2068:=zu 39 0 [35,55,7] (by decide)
  have Z2069:=zu 39 0 [47,55,7] (by decide)
  have Z2076:=zu 39 1 [38,37,35] (by decide)
  have Z2078:=zu 39 1 [38,37,55] (by decide)
  have Z2079:=zu 39 1 [38,37,7] (by decide)
  have Z2081:=zu 39 1 [38,35,55] (by decide)
  have Z2082:=zu 39 1 [38,35,7] (by decide)
  have Z2085:=zu 39 1 [38,55,7] (by decide)
  have Z2087:=zu 39 1 [37,35,55] (by decide)
  have Z2088:=zu 39 1 [37,35,7] (by decide)
  have Z2091:=zu 39 1 [37,55,7] (by decide)
  have Z2094:=zu 39 1 [35,55,7] (by decide)
  have Z2096:=zl 39 1 [38,37,35,47,55] (by decide)
  have Z2099:=zl 39 1 [38,37,47,55,7] (by decide)
  have Z2100:=zl 39 1 [38,35,47,55,7] (by decide)
  have Z2101:=zl 39 1 [37,35,47,55,7] (by decide)
  have Z2102:=m.sepC 40 (by decide)
  have Z2155:=m.sepC 41 (by decide)
  have Z2169:=zu 41 0 [43,33,57] (by decide)
  have Z2176:=zl 41 0 [40,43,45,33,57] (by decide)
  have Z2177:=zl 41 0 [40,43,45,33,9] (by decide)
  have Z2178:=zl 41 0 [40,43,45,57,9] (by decide)
  have Z2201:=zu 41 1 [33,57,9] (by decide)
  have Z2202:=zl 41 1 [40,43,45,33,57] (by decide)
  have Z2203:=zl 41 1 [40,43,45,33,9] (by decide)
  have Z2204:=zl 41 1 [40,43,45,57,9] (by decide)
  have Z2205:=zl 41 1 [40,43,33,57,9] (by decide)
  have Z2206:=zl 41 1 [40,45,33,57,9] (by decide)
  have Z2225:=zl 42 0 [43,40,46,34,58,10] (by decide)
  have Z2241:=zl 42 1 [43,40,46,34,58,10] (by decide)
  have Z2242:=m.sepC 43 (by decide)
  have Z2312:=zl 44 0 [45,46,40,36,60,12] (by decide)
  have Z2328:=zl 44 1 [45,46,40,36,60,12] (by decide)
  have Z2333:=zu 45 0 [44,47,13] (by decide)
  have Z2336:=zu 45 0 [44,41,13] (by decide)
  have Z2338:=zu 45 0 [44,37,13] (by decide)
  have Z2339:=zu 45 0 [44,61,13] (by decide)
  have Z2453:=zu 47 0 [43,39,15] (by decide)
  have Z2455:=zu 47 0 [39,63,15] (by decide)
  have Z2456:=zl 47 0 [46,45,43,39,63] (by decide)
  have Z2505:=zl 48 0 [49,50,52,56,32,16] (by decide)
  have Z2628:=m.sepC 51 (by decide)
  have Z2633:=zu 51 0 [50,55,59] (by decide)
  have Z2637:=zu 51 0 [50,59,19] (by decide)
  have Z2639:=zu 51 0 [49,55,59] (by decide)
  have Z2645:=zu 51 0 [55,59,35] (by decide)
  have Z2646:=zu 51 0 [55,59,19] (by decide)
  have Z2647:=zu 51 0 [55,35,19] (by decide)
  have Z2648:=zu 51 0 [59,35,19] (by decide)
  have Z2650:=zl 51 0 [50,49,55,59,19] (by decide)
  have Z2651:=zl 51 0 [50,49,55,35,19] (by decide)
  have Z2671:=zu 51 1 [55,59,35] (by decide)
  have Z2672:=zu 51 1 [55,59,19] (by decide)
  have Z2673:=zu 51 1 [55,35,19] (by decide)
  have Z2674:=zu 51 1 [59,35,19] (by decide)
  have Z2675:=zl 51 1 [50,49,55,59,35] (by decide)
  have Z2676:=zl 51 1 [50,49,55,59,19] (by decide)
  have Z2677:=zl 51 1 [50,49,55,35,19] (by decide)
  have Z2678:=zl 51 1 [50,49,59,35,19] (by decide)
  have Z2680:=zl 51 1 [49,55,59,35,19] (by decide)
  have Z2734:=m.sepC 53 (by decide)
  have Z2736:=zu 53 0 [52,55,61] (by decide)
  have Z2743:=zu 53 0 [52,61,21] (by decide)
  have Z2745:=zu 53 0 [55,49,61] (by decide)
  have Z2748:=zu 53 0 [55,61,37] (by decide)
  have Z2749:=zu 53 0 [55,61,21] (by decide)
  have Z2750:=zu 53 0 [55,37,21] (by decide)
  have Z2754:=zu 53 0 [61,37,21] (by decide)
  have Z2756:=zl 53 0 [52,55,49,61,21] (by decide)
  have Z2757:=zl 53 0 [52,55,49,37,21] (by decide)
  have Z2774:=zu 53 1 [55,61,37] (by decide)
  have Z2775:=zu 53 1 [55,61,21] (by decide)
  have Z2776:=zu 53 1 [55,37,21] (by decide)
  have Z2780:=zu 53 1 [61,37,21] (by decide)
  have Z2781:=zl 53 1 [52,55,49,61,37] (by decide)
  have Z2782:=zl 53 1 [52,55,49,61,21] (by decide)
  have Z2783:=zl 53 1 [52,55,49,37,21] (by decide)
  have Z2784:=zl 53 1 [52,55,61,37,21] (by decide)
  have Z2785:=zl 53 1 [52,49,61,37,21] (by decide)
  have Z2787:=m.sepC 54 (by decide)
  have Z2794:=zu 54 0 [55,50,22] (by decide)
  have Z2795:=zu 54 0 [55,62,38] (by decide)
  have Z2796:=zu 54 0 [55,62,22] (by decide)
  have Z2797:=zu 54 0 [55,38,22] (by decide)
  have Z2801:=zu 54 0 [52,62,38] (by decide)
  have Z2802:=zu 54 0 [52,62,22] (by decide)
  have Z2804:=zu 54 0 [50,62,38] (by decide)
  have Z2807:=zu 54 0 [62,38,22] (by decide)
  have Z2821:=zu 54 1 [55,62,38] (by decide)
  have Z2822:=zu 54 1 [55,62,22] (by decide)
  have Z2823:=zu 54 1 [55,38,22] (by decide)
  have Z2833:=zu 54 1 [62,38,22] (by decide)
  have Z2834:=zl 54 1 [55,52,50,62,38] (by decide)
  have Z2835:=zl 54 1 [55,52,50,62,22] (by decide)
  have Z2836:=zl 54 1 [55,52,50,38,22] (by decide)
  have Z2838:=zl 54 1 [55,50,62,38,22] (by decide)
  have Z2839:=zl 54 1 [52,50,62,38,22] (by decide)
  have Z2840:=m.sepC 55 (by decide)
  have Z2846:=zu 55 0 [54,51,39] (by decide)
  have Z2847:=zu 55 0 [54,51,23] (by decide)
  have Z2848:=zu 55 0 [54,63,39] (by decide)
  have Z2852:=zu 55 0 [53,51,39] (by decide)
  have Z2854:=zu 55 0 [53,63,39] (by decide)
  have Z2855:=zu 55 0 [53,63,23] (by decide)
  have Z2856:=zu 55 0 [53,39,23] (by decide)
  have Z2857:=zu 55 0 [51,63,39] (by decide)
  have Z2858:=zu 55 0 [51,63,23] (by decide)
  have Z2859:=zu 55 0 [51,39,23] (by decide)
  have Z2860:=zu 55 0 [63,39,23] (by decide)
  have Z2861:=zl 55 0 [54,53,51,63,39] (by decide)
  have Z2862:=zl 55 0 [54,53,51,63,23] (by decide)
  have Z2864:=zl 55 0 [54,53,63,39,23] (by decide)
  have Z2865:=zl 55 0 [54,51,63,39,23] (by decide)
  have Z2866:=zl 55 0 [53,51,63,39,23] (by decide)
  have Z2867:=zu 55 1 [54,53,51] (by decide)
  have Z2868:=zu 55 1 [54,53,63] (by decide)
  have Z2869:=zu 55 1 [54,53,39] (by decide)
  have Z2871:=zu 55 1 [54,51,63] (by decide)
  have Z2872:=zu 55 1 [54,51,39] (by decide)
  have Z2874:=zu 55 1 [54,63,39] (by decide)
  have Z2877:=zu 55 1 [53,51,63] (by decide)
  have Z2878:=zu 55 1 [53,51,39] (by decide)
  have Z2880:=zu 55 1 [53,63,39] (by decide)
  have Z2883:=zu 55 1 [51,63,39] (by decide)
  have Z2888:=zl 55 1 [54,53,51,63,23] (by decide)
  have Z2889:=zl 55 1 [54,53,51,39,23] (by decide)
  have Z2890:=zl 55 1 [54,53,63,39,23] (by decide)
  have Z2891:=zl 55 1 [54,51,63,39,23] (by decide)
  have Z2892:=zl 55 1 [53,51,63,39,23] (by decide)
  have Z2916:=zl 56 0 [57,58,60,40,24] (by decide)
  have Z2946:=m.sepC 57 (by decide)
  have Z2947:=zu 57 0 [56,59,61] (by decide)
  have Z2949:=zu 57 0 [56,59,41] (by decide)
  have Z2950:=zu 57 0 [56,59,25] (by decide)
  have Z2952:=zu 57 0 [56,61,41] (by decide)
  have Z2956:=zu 57 0 [56,41,25] (by decide)
  have Z2957:=zu 57 0 [59,61,49] (by decide)
  have Z2958:=zu 57 0 [59,61,41] (by decide)
  have Z2959:=zu 57 0 [59,61,25] (by decide)
  have Z2960:=zu 57 0 [59,49,41] (by decide)
  have Z2961:=zu 57 0 [59,49,25] (by decide)
  have Z2962:=zu 57 0 [59,41,25] (by decide)
  have Z2963:=zu 57 0 [61,49,41] (by decide)
  have Z2965:=zu 57 0 [61,41,25] (by decide)
  have Z2968:=zl 57 0 [56,59,61,49,25] (by decide)
  have Z2970:=zl 57 0 [56,59,49,41,25] (by decide)
  have Z2971:=zl 57 0 [56,61,49,41,25] (by decide)
  have Z2984:=zu 57 1 [59,61,41] (by decide)
  have Z2985:=zu 57 1 [59,61,25] (by decide)
  have Z2988:=zu 57 1 [59,41,25] (by decide)
  have Z2991:=zu 57 1 [61,41,25] (by decide)
  have Z2993:=zl 57 1 [56,59,61,49,41] (by decide)
  have Z2994:=zl 57 1 [56,59,61,49,25] (by decide)
  have Z2996:=zl 57 1 [56,59,49,41,25] (by decide)
  have Z2997:=zl 57 1 [56,61,49,41,25] (by decide)
  have Z2998:=zl 57 1 [59,61,49,41,25] (by decide)
  have Z2999:=m.sepC 58 (by decide)
  have Z3047:=zl 58 1 [59,56,62,50,26] (by decide)
  have Z3052:=m.sepC 59 (by decide)
  have Z3056:=zu 59 0 [58,57,27] (by decide)
  have Z3063:=zu 59 0 [57,63,51] (by decide)
  have Z3065:=zu 59 0 [57,63,27] (by decide)
  have Z3067:=zu 59 0 [57,51,27] (by decide)
  have Z3068:=zu 59 0 [57,43,27] (by decide)
  have Z3073:=zl 59 0 [58,57,63,51,43] (by decide)
  have Z3074:=zl 59 0 [58,57,63,51,27] (by decide)
  have Z3075:=zl 59 0 [58,57,63,43,27] (by decide)
  have Z3076:=zl 59 0 [58,57,51,43,27] (by decide)
  have Z3077:=zl 59 0 [58,63,51,43,27] (by decide)
  have Z3078:=zl 59 0 [57,63,51,43,27] (by decide)
  have Z3080:=zu 59 1 [58,57,51] (by decide)
  have Z3089:=zu 59 1 [57,63,51] (by decide)
  have Z3092:=zu 59 1 [57,51,43] (by decide)
  have Z3100:=zl 59 1 [58,57,63,51,27] (by decide)
  have Z3101:=zl 59 1 [58,57,63,43,27] (by decide)
  have Z3102:=zl 59 1 [58,57,51,43,27] (by decide)
  have Z3103:=zl 59 1 [58,63,51,43,27] (by decide)
  have Z3104:=zl 59 1 [57,63,51,43,27] (by decide)
  have Z3105:=m.sepC 60 (by decide)
  have Z3158:=m.sepC 61 (by decide)
  have Z3169:=zu 61 0 [63,57,53] (by decide)
  have Z3179:=zl 61 0 [60,63,57,53,45] (by decide)
  have Z3180:=zl 61 0 [60,63,57,53,29] (by decide)
  have Z3181:=zl 61 0 [60,63,57,45,29] (by decide)
  have Z3182:=zl 61 0 [60,63,53,45,29] (by decide)
  have Z3183:=zl 61 0 [60,57,53,45,29] (by decide)
  have Z3184:=zl 61 0 [63,57,53,45,29] (by decide)
  have Z3186:=zu 61 1 [60,63,53] (by decide)
  have Z3195:=zu 61 1 [63,57,53] (by decide)
  have Z3197:=zu 61 1 [63,57,29] (by decide)
  have Z3199:=zu 61 1 [63,53,29] (by decide)
  have Z3202:=zu 61 1 [57,53,29] (by decide)
  have Z3205:=zl 61 1 [60,63,57,53,45] (by decide)
  have Z3206:=zl 61 1 [60,63,57,53,29] (by decide)
  have Z3207:=zl 61 1 [60,63,57,45,29] (by decide)
  have Z3208:=zl 61 1 [60,63,53,45,29] (by decide)
  have Z3209:=zl 61 1 [60,57,53,45,29] (by decide)
  have Z3210:=zl 61 1 [63,57,53,45,29] (by decide)
  have Z3211:=m.sepC 62 (by decide)
  have Z3232:=zl 62 0 [63,60,58,54,46] (by decide)
  have Z3234:=zl 62 0 [63,60,58,46,30] (by decide)
  have Z3235:=zl 62 0 [63,60,54,46,30] (by decide)
  have Z3236:=zl 62 0 [63,58,54,46,30] (by decide)
  have Z3237:=zl 62 0 [60,58,54,46,30] (by decide)
  have Z3239:=zu 62 1 [63,60,54] (by decide)
  have Z3241:=zu 62 1 [63,60,30] (by decide)
  have Z3246:=zu 62 1 [63,54,30] (by decide)
  have Z3252:=zu 62 1 [60,54,30] (by decide)
  have Z3255:=zu 62 1 [58,54,30] (by decide)
  have Z3258:=zl 62 1 [63,60,58,54,46] (by decide)
  have Z3260:=zl 62 1 [63,60,58,46,30] (by decide)
  have Z3261:=zl 62 1 [63,60,54,46,30] (by decide)
  have Z3262:=zl 62 1 [63,58,54,46,30] (by decide)
  have Z3263:=zl 62 1 [60,58,54,46,30] (by decide)
  have Z3264:=m.sepC 63 (by decide)
  have Z3265:=zu 63 0 [62,61,59] (by decide)
  have Z3266:=zu 63 0 [62,61,55] (by decide)
  have Z3267:=zu 63 0 [62,61,47] (by decide)
  have Z3268:=zu 63 0 [62,61,31] (by decide)
  have Z3269:=zu 63 0 [62,59,55] (by decide)
  have Z3270:=zu 63 0 [62,59,47] (by decide)
  have Z3271:=zu 63 0 [62,59,31] (by decide)
  have Z3272:=zu 63 0 [62,55,47] (by decide)
  have Z3273:=zu 63 0 [62,55,31] (by decide)
  have Z3274:=zu 63 0 [62,47,31] (by decide)
  have Z3275:=zu 63 0 [61,59,55] (by decide)
  have Z3276:=zu 63 0 [61,59,47] (by decide)
  have Z3277:=zu 63 0 [61,59,31] (by decide)
  have Z3278:=zu 63 0 [61,55,47] (by decide)
  have Z3279:=zu 63 0 [61,55,31] (by decide)
  have Z3280:=zu 63 0 [61,47,31] (by decide)
  have Z3281:=zu 63 0 [59,55,47] (by decide)
  have Z3282:=zu 63 0 [59,55,31] (by decide)
  have Z3283:=zu 63 0 [59,47,31] (by decide)
  have Z3284:=zu 63 0 [55,47,31] (by decide)
  have Z3291:=zu 63 1 [62,61,59] (by decide)
  have Z3292:=zu 63 1 [62,61,55] (by decide)
  have Z3294:=zu 63 1 [62,61,31] (by decide)
  have Z3295:=zu 63 1 [62,59,55] (by decide)
  have Z3297:=zu 63 1 [62,59,31] (by decide)
  have Z3299:=zu 63 1 [62,55,31] (by decide)
  have Z3301:=zu 63 1 [61,59,55] (by decide)
  have Z3303:=zu 63 1 [61,59,31] (by decide)
  have Z3305:=zu 63 1 [61,55,31] (by decide)
  have Z3308:=zu 63 1 [59,55,31] (by decide)
  have Z3311:=zl 63 1 [62,61,59,55,47] (by decide)
  have Z3314:=zl 63 1 [62,61,55,47,31] (by decide)
  have Z3315:=zl 63 1 [62,59,55,47,31] (by decide)
  have Z3316:=zl 63 1 [61,59,55,47,31] (by decide)
  have Z3321:=zb 0 2 (by decide)
  have Z3322:=m.conC 2 (by decide)
  have Z3325:=zb 0 4 (by decide)
  have Z3327:=zb 0 5 (by decide)
  have Z3328:=m.conC 5 (by decide)
  have Z3357:=zb 3 4 (by decide)
  have Z3375:=zb 5 2 (by decide)
  have Z3388:=zb 6 4 (by decide)
  have Z3405:=zb 8 2 (by decide)
  have Z3432:=zb 11 0 (by decide)
  have Z3433:=zb 11 1 (by decide)
  have Z3434:=zb 11 2 (by decide)
  have Z3437:=zb 11 4 (by decide)
  have Z3451:=zb 13 0 (by decide)
  have Z3452:=zb 13 1 (by decide)
  have Z3454:=zb 13 2 (by decide)
  have Z3456:=zb 13 4 (by decide)
  have Z3458:=zb 13 5 (by decide)
  have Z3460:=zb 14 0 (by decide)
  have Z3463:=zb 14 2 (by decide)
  have Z3465:=zb 14 4 (by decide)
  have Z3488:=zb 17 0 (by decide)
  have Z3489:=zb 17 1 (by decide)
  have Z3491:=zb 17 2 (by decide)
  have Z3493:=zb 17 3 (by decide)
  have Z3495:=zb 17 4 (by decide)
  have Z3496:=zb 17 5 (by decide)
  have Z3498:=zb 18 0 (by decide)
  have Z3500:=zb 18 1 (by decide)
  have Z3503:=zb 18 3 (by decide)
  have Z3506:=zb 18 5 (by decide)
  have Z3510:=zb 19 2 (by decide)
  have Z3512:=zb 19 3 (by decide)
  have Z3517:=zb 20 0 (by decide)
  have Z3519:=zb 20 1 (by decide)
  have Z3524:=zb 20 4 (by decide)
  have Z3525:=zb 20 5 (by decide)
  have Z3527:=zb 21 0 (by decide)
  have Z3531:=zb 21 3 (by decide)
  have Z3533:=zb 21 4 (by decide)
  have Z3536:=zb 22 0 (by decide)
  have Z3540:=zb 22 3 (by decide)
  have Z3545:=zb 23 0 (by decide)
  have Z3546:=zb 23 1 (by decide)
  have Z3547:=zb 23 2 (by decide)
  have Z3551:=zb 23 5 (by decide)
  have Z3553:=zb 24 0 (by decide)
  have Z3564:=zb 25 1 (by decide)
  have Z3566:=zb 25 2 (by decide)
  have Z3569:=zb 25 4 (by decide)
  have Z3572:=zb 26 0 (by decide)
  have Z3574:=zb 26 1 (by decide)
  have Z3575:=zb 26 2 (by decide)
  have Z3578:=zb 26 4 (by decide)
  have Z3579:=zb 26 5 (by decide)
  have Z3581:=zb 27 0 (by decide)
  have Z3582:=zb 27 1 (by decide)
  have Z3585:=zb 27 3 (by decide)
  have Z3589:=zb 28 0 (by decide)
  have Z3591:=zb 28 1 (by decide)
  have Z3593:=zb 28 2 (by decide)
  have Z3594:=zb 28 3 (by decide)
  have Z3595:=zb 28 4 (by decide)
  have Z3596:=zb 28 5 (by decide)
  have Z3613:=m.conC 5 (by decide)
  have Z3614:=zb 31 0 (by decide)
  have Z3615:=zb 31 1 (by decide)
  have Z3616:=zb 31 2 (by decide)
  have Z3617:=zb 31 3 (by decide)
  have Z3619:=zb 31 5 (by decide)
  have Z3620:=m.conC 11 (by decide)
  have Z3632:=zb 33 0 (by decide)
  have Z3633:=zb 33 1 (by decide)
  have Z3635:=zb 33 2 (by decide)
  have Z3639:=zb 33 4 (by decide)
  have Z3652:=zb 35 0 (by decide)
  have Z3653:=zb 35 1 (by decide)
  have Z3654:=zb 35 2 (by decide)
  have Z3656:=zb 35 3 (by decide)
  have Z3661:=zb 36 0 (by decide)
  have Z3665:=zb 36 2 (by decide)
  have Z3668:=zb 36 4 (by decide)
  have Z3670:=zb 36 5 (by decide)
  have Z3672:=zb 37 1 (by decide)
  have Z3674:=zb 37 2 (by decide)
  have Z3675:=zb 37 3 (by decide)
  have Z3677:=zb 37 4 (by decide)
  have Z3680:=zb 38 0 (by decide)
  have Z3682:=zb 38 1 (by decide)
  have Z3683:=zb 38 2 (by decide)
  have Z3684:=zb 38 3 (by decide)
  have Z3707:=zb 41 0 (by decide)
  have Z3708:=zb 41 1 (by decide)
  have Z3710:=zb 41 2 (by decide)
  have Z3712:=zb 41 3 (by decide)
  have Z3713:=zb 41 4 (by decide)
  have Z3715:=zb 41 5 (by decide)
  have Z3716:=zb 42 0 (by decide)
  have Z3718:=zb 42 1 (by decide)
  have Z3719:=zb 42 2 (by decide)
  have Z3721:=zb 42 3 (by decide)
  have Z3722:=zb 42 4 (by decide)
  have Z3733:=zb 44 0 (by decide)
  have Z3735:=zb 44 1 (by decide)
  have Z3737:=zb 44 2 (by decide)
  have Z3739:=zb 44 4 (by decide)
  have Z3741:=zb 44 5 (by decide)
  have Z3756:=m.conC 4 (by decide)
  have Z3758:=zb 47 0 (by decide)
  have Z3759:=zb 47 1 (by decide)
  have Z3760:=zb 47 2 (by decide)
  have Z3761:=zb 47 3 (by decide)
  have Z3762:=zb 47 4 (by decide)
  have Z3763:=m.conC 10 (by decide)
  have Z3765:=zb 48 0 (by decide)
  have Z3769:=zb 48 2 (by decide)
  have Z3773:=zb 48 4 (by decide)
  have Z3774:=zb 48 5 (by decide)
  have Z3794:=zb 51 1 (by decide)
  have Z3799:=zb 51 4 (by decide)
  have Z3800:=zb 51 5 (by decide)
  have Z3810:=zb 53 0 (by decide)
  have Z3811:=zb 53 1 (by decide)
  have Z3823:=m.conC 3 (by decide)
  have Z3826:=zb 55 0 (by decide)
  have Z3827:=zb 55 1 (by decide)
  have Z3829:=zb 55 3 (by decide)
  have Z3830:=m.conC 9 (by decide)
  have Z3833:=zb 56 0 (by decide)
  intro h14 h16 h78 h81 h88 h92 h93 h112
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u81 := posOk (f:=f) (i:=81) ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mpr h81)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := (m.pinC 0 0 (by decide))
  have u65 := (m.pinC 0 1 (by decide))
  have u66 := (R u81 (R u65 (zu 0 1 [1,16] (by decide)) 65) 81)
  have u67 := (R u81 (R u65 (zu 0 1 [2,16] (by decide)) 65) 81)
  have u69 := (R u81 (R u65 (zu 0 1 [4,16] (by decide)) 65) 81)
  have u73 := (R u81 (R u65 (zu 0 1 [8,16] (by decide)) 65) 81)
  have u80 := (R u16 (m.sepC 15 (by decide)) 16)
  have u17 := (R u81 (m.sepC 16 (by decide)) 81)
  have u43 := (m.pinC 42 0 (by decide))
  have u107 := (m.pinC 42 1 (by decide))
  have u45 := (m.pinC 44 0 (by decide))
  have u109 := (m.pinC 44 1 (by decide))
  have u49 := (m.pinC 48 0 (by decide))
  have u113 := (m.pinC 48 1 (by decide))
  have u114 := (R u113 (R u81 (zu 48 1 [49,16] (by decide)) 81) 113)
  have u115 := (R u113 (R u81 (zu 48 1 [50,16] (by decide)) 81) 113)
  have u117 := (R u113 (R u81 (zu 48 1 [52,16] (by decide)) 81) 113)
  have u121 := (R u113 (R u81 (zu 48 1 [56,16] (by decide)) 81) 113)
  have u97 := (R u113 (R u81 (zu 48 1 [32,16] (by decide)) 81) 113)
  have u82 := (R u113 (R u81 (R u65 (zu 16 1 [17,0,48] (by decide)) 65) 81) 113)
  have u83 := (R u113 (R u81 (R u65 (zu 16 1 [18,0,48] (by decide)) 65) 81) 113)
  have u85 := (R u113 (R u81 (R u65 (zu 16 1 [20,0,48] (by decide)) 65) 81) 113)
  have u89 := (R u113 (R u81 (R u65 (zu 16 1 [24,0,48] (by decide)) 65) 81) 113)
  have bk1 := C4Bank424224423x1 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u1 (@R f) m.upC
  have bk43 := C4Bank424224423x43 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u43 (@R f) m.upC
  have bk45 := C4Bank424224423x45 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u45 (@R f) m.upC
  have bk49 := C4Bank424224423x49 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u49 (@R f) m.upC
  have bk107 := C4Bank424224423x107 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u107 (@R f) m.upC
  have bk109 := C4Bank424224423x109 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u109 (@R f) m.upC
  have good : Claims4 f s35435 := ⟨⟨⟨⟨⟨⟨bk1.1.1.1.1.2.1,(zb 57 3 (by decide)),(R (zp false [17,29,30] [] 0 0 (by decide)) u82 82),bk1.1.1.1.1.2.1⟩,⟨Z1202,(zp true [7,31,62] [] 0 0 (by decide)),Z1202,Z1202⟩,⟨Z2028,(zp true [19,25,55] [] 0 0 (by decide)),Z2028,Z2028⟩,⟨Z2957,(R (zp true [31,47,61] [] 0 0 (by decide)) u112 112),Z2957,Z2957⟩⟩,⟨⟨Z366,(R u81 (zp true [14,26] [16] 1 0 (by decide)) 81),(R (R (zp false [20,27,63] [] 0 0 (by decide)) u85 85) u92 92),Z366⟩,⟨Z1363,(R (zp true [11,22,47] [] 0 0 (by decide)) u112 112),Z1363,Z1363⟩,⟨bk43.2.1.1.1.2.2,(R (zp true [21,28,41] [] 0 0 (by decide)) u93 93),bk43.2.1.1.1.2.2,bk43.2.1.1.1.2.2⟩,⟨Z3184,(zp false [5,63] [40] 0 0 (by decide)),Z3184,Z3184⟩⟩,⟨⟨Z750,(R u81 (zp true [26,31] [16] 1 0 (by decide)) 81),(R (zp false [24,51,63] [] 0 0 (by decide)) u89 89),Z750⟩,⟨Z1563,(R (zp true [11,47,59] [] 0 0 (by decide)) u112 112),Z1563,Z1563⟩,⟨bk109.2.1.2.1.2,(zp true [22,59,61] [] 0 0 (by decide)),bk109.2.1.2.1.2,bk109.2.1.2.1.2⟩,⟨Z3322,(zp false [3,29,33] [] 0 0 (by decide)),Z3322,Z3322⟩⟩,⟨⟨Z1014,(zp true [7,14,22] [] 0 0 (by decide)),Z1014,Z1014⟩,⟨(R (R (R Z1781 u66 66) u97 97) u114 114),(R (zp true [14,28,31] [] 0 0 (by decide)) u93 93),(R (R (R Z1781 u66 66) u97 97) u114 114),(R (R (R Z1781 u66 66) u97 97) u114 114)⟩,⟨Z2780,(zp true [26,41,61] [] 0 0 (by decide)),Z2780,Z2780⟩,⟨Z3614,(R (zp false [9,20,53] [] 0 0 (by decide)) u85 85),Z3614,Z3614⟩⟩⟩,⟨⟨⟨Z161,(zb 61 5 (by decide)),(R (R (zp false [18,20,29] [] 0 0 (by decide)) u83 83) u85 85),Z161⟩,⟨Z1218,(zp true [7,55,61] [] 0 0 (by decide)),Z1218,Z1218⟩,⟨Z2058,(zp true [19,31,38] [] 0 0 (by decide)),Z2058,Z2058⟩,⟨(R (R Z2994 u114 114) u121 121),(zp true [35,41,59] [] 0 0 (by decide)),(R (R Z2994 u114 114) u121 121),(R (R Z2994 u114 114) u121 121)⟩⟩,⟨⟨Z429,(R u81 (zp true [19,26] [16] 1 0 (by decide)) 81),(R (R (R (zp false [23,24,27] [] 0 0 (by decide)) u88 88) u89 89) u92 92),Z429⟩,⟨Z1416,(zp true [11,25,62] [] 0 0 (by decide)),Z1416,Z1416⟩,⟨(R u107 Z2241 107),(R (zp true [21,47,59] [] 0 0 (by decide)) u112 112),(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨Z3236,(R (zp false [20,29] [40] 1 0 (by decide)) u85 85),Z3236,Z3236⟩⟩,⟨⟨(R u16 Z786 16),(R u81 (zp true [31,37] [16] 1 0 (by decide)) 81),(R (zp false [27,57,63] [] 0 0 (by decide)) u92 92),(R u16 Z786 16)⟩,⟨Z1586,(R (zp true [14,19,47] [] 0 0 (by decide)) u112 112),Z1586,Z1586⟩,⟨bk49.1.2.1.2.1,(zp true [25,31,41] [] 0 0 (by decide)),bk49.1.2.1.2.1,bk49.1.2.1.2.1⟩,⟨Z3458,(R (R (zp false [5,20,24] [] 0 0 (by decide)) u85 85) u89 89),Z3458,Z3458⟩⟩,⟨⟨Z1100,(R (zp true [7,19,28] [] 0 0 (by decide)) u93 93),Z1100,Z1100⟩,⟨Z1875,(zp true [14,31,61] [] 0 0 (by decide)),Z1875,Z1875⟩,⟨Z2822,(R (zp true [28,31,59] [] 0 0 (by decide)) u93 93),Z2822,Z2822⟩,⟨Z3668,(R (zp false [9,27,54] [] 0 0 (by decide)) u92 92),Z3668,Z3668⟩⟩⟩,⟨⟨⟨Z247,(R u81 (zp true [7,26] [16] 1 0 (by decide)) 81),(R (R (zp false [18,27,51] [] 0 0 (by decide)) u83 83) u92 92),Z247⟩,⟨Z1307,(R (zp true [11,14,47] [] 0 0 (by decide)) u112 112),Z1307,Z1307⟩,⟨Z2087,(zp true [19,41,62] [] 0 0 (by decide)),Z2087,Z2087⟩,⟨Z3065,(R (zp true [38,41,47] [] 0 0 (by decide)) u112 112),Z3065,Z3065⟩⟩,⟨⟨bk43.1.1.1.1.2.2,(R u81 (zp true [21,35] [16] 1 0 (by decide)) 81),(R (zp false [23,29,30] [] 0 0 (by decide)) u88 88),bk43.1.1.1.1.2.2⟩,⟨Z1434,(R (zp true [11,28,59] [] 0 0 (by decide)) u93 93),Z1434,Z1434⟩,⟨bk107.2.1.1.2.2.1,(zp true [22,26,41] [] 0 0 (by decide)),bk107.2.1.1.2.2.1,bk107.2.1.1.2.2.1⟩,⟨Z3268,(R (zp false [23,63] [40] 0 0 (by decide)) u88 88),Z3268,Z3268⟩⟩,⟨⟨(R Z907 u17 17),(R u81 (zp true [41,59] [16] 1 0 (by decide)) 81),(zp false [39,54,63] [] 0 0 (by decide)),(R Z907 u17 17)⟩,⟨(R Z1619 u93 93),(zp true [14,22,26] [] 0 0 (by decide)),(R Z1619 u93 93),(R Z1619 u93 93)⟩,⟨Z2647,(R (zp true [25,47,61] [] 0 0 (by decide)) u112 112),Z2647,Z2647⟩,⟨Z3517,(R (zp false [5,27,63] [] 0 0 (by decide)) u92 92),Z3517,Z3517⟩⟩,⟨⟨Z1119,(R (zp true [7,22,28] [] 0 0 (by decide)) u93 93),Z1119,Z1119⟩,⟨Z1946,(R (zp true [14,38,47] [] 0 0 (by decide)) u112 112),Z1946,Z1946⟩,⟨Z2857,(R (zp true [28,55,61] [] 0 0 (by decide)) u93 93),Z2857,Z2857⟩,⟨Z3716,(R (R (R (zp false [17,20,23] [] 0 0 (by decide)) u82 82) u85 85) u88 88),Z3716,Z3716⟩⟩⟩,⟨⟨⟨Z317,(R u81 (zp true [11,22] [16] 1 0 (by decide)) 81),(R (R (zp false [20,23,30] [] 0 0 (by decide)) u85 85) u88 88),Z317⟩,⟨Z1324,(zp true [11,21,37] [] 0 0 (by decide)),Z1324,Z1324⟩,⟨Z2177,(zp true [21,22,62] [] 0 0 (by decide)),Z2177,Z2177⟩,⟨(R Z3104 u92 92),(zp true [41,59,61] [] 0 0 (by decide)),(R Z3104 u92 92),(R Z3104 u92 92)⟩⟩,⟨⟨(R (R Z612 u80 80) u92 92),(R (zp true [22,47] [32] 0 0 (by decide)) u112 112),(R (zp false [23,57,63] [] 0 0 (by decide)) u88 88),(R (R Z612 u80 80) u92 92)⟩,⟨(R u14 Z1525 14),(zp true [11,35,62] [] 0 0 (by decide)),(R u14 Z1525 14),(R u14 Z1525 14)⟩,⟨bk109.1.2.1.2.1,(R (zp true [22,37,47] [] 0 0 (by decide)) u112 112),bk109.1.2.1.2.1,bk109.1.2.1.2.1⟩,⟨Z3284,(R (R (zp false [3,18,23] [] 0 0 (by decide)) u83 83) u88 88),Z3284,Z3284⟩⟩,⟨⟨Z996,(zp true [7,11,21] [] 0 0 (by decide)),Z996,Z996⟩,⟨Z1655,(R (zp true [14,25,47] [] 0 0 (by decide)) u112 112),Z1655,Z1655⟩,⟨bk49.2.2.1.2.1,(zp true [26,31,38] [] 0 0 (by decide)),bk49.2.2.1.2.1,bk49.2.2.1.2.1⟩,⟨Z3569,(zp false [6,29,39] [] 0 0 (by decide)),Z3569,Z3569⟩⟩,⟨⟨Z1159,(R (zp true [7,26,47] [] 0 0 (by decide)) u112 112),Z1159,Z1159⟩,⟨Z1990,(zp true [14,59,61] [] 0 0 (by decide)),Z1990,Z1990⟩,⟨Z2878,(zp true [31,37,59] [] 0 0 (by decide)),Z2878,Z2878⟩,⟨Z3763,(R (R (zp false [17,23,53] [] 0 0 (by decide)) u82 82) u88 88),Z3763,Z3763⟩⟩⟩⟩,⟨⟨⟨⟨bk1.1.2.1.1.2.2,(zb 59 2 (by decide)),(R (zp false [17,29,54] [] 0 0 (by decide)) u82 82),bk1.1.2.1.1.2.2⟩,⟨Z1206,(zp true [7,35,59] [] 0 0 (by decide)),Z1206,Z1206⟩,⟨Z2043,(R (zp true [19,26,28] [] 0 0 (by decide)) u93 93),Z2043,Z2043⟩,⟨Z2961,(zp true [31,55,62] [] 0 0 (by decide)),Z2961,Z2961⟩⟩,⟨⟨Z372,(R u81 (zp true [14,37] [16] 1 0 (by decide)) 81),(R (zp false [20,29,53] [] 0 0 (by decide)) u85 85),Z372⟩,⟨Z1382,(zp true [11,22,62] [] 0 0 (by decide)),Z1382,Z1382⟩,⟨bk43.2.1.1.2.1.2,(zp true [21,35,37] [] 0 0 (by decide)),bk43.2.1.1.2.1.2,bk43.2.1.1.2.1.2⟩,⟨Z3199,(R (zp false [9,27] [40] 1 0 (by decide)) u92 92),Z3199,Z3199⟩⟩,⟨⟨(R Z773 u80 80),(R u81 (zp true [26,61] [16] 1 0 (by decide)) 81),(R (zp false [27,29,30] [] 0 0 (by decide)) u92 92),(R Z773 u80 80)⟩,⟨(R (R Z1570 u78 78) u93 93),(zp true [11,55,61] [] 0 0 (by decide)),(R (R Z1570 u78 78) u93 93),(R (R Z1570 u78 78) u93 93)⟩,⟨(R u45 bk43.2.2.1.1.2.1 45),(zp true [25,26,31] [] 0 0 (by decide)),(R u45 bk43.2.2.1.1.2.1 45),(R u45 bk43.2.2.1.1.2.1 45)⟩,⟨Z3357,(R (zp false [5,9,20] [] 0 0 (by decide)) u85 85),Z3357,Z3357⟩⟩,⟨⟨(R (R (R Z1039 u82 82) u83 83) u92 92),(zp true [7,14,31] [] 0 0 (by decide)),(R (R (R Z1039 u82 82) u83 83) u92 92),(R (R (R Z1039 u82 82) u83 83) u92 92)⟩,⟨bk43.1.2.1.1.1,(R (zp true [14,28,41] [] 0 0 (by decide)) u93 93),bk43.1.2.1.1.1,bk43.1.2.1.1.1⟩,⟨(R Z2784 u117 117),(R (zp true [26,47,61] [] 0 0 (by decide)) u112 112),(R Z2784 u117 117),(R Z2784 u117 117)⟩,⟨Z3619,(R (zp false [9,23,29] [] 0 0 (by decide)) u88 88),Z3619,Z3619⟩⟩⟩,⟨⟨⟨Z184,(zb 62 2 (by decide)),(R (R (R (zp false [18,23,27] [] 0 0 (by decide)) u83 83) u88 88) u92 92),Z184⟩,⟨Z1222,(zp true [7,61,62] [] 0 0 (by decide)),Z1222,Z1222⟩,⟨Z2064,(zp true [19,31,61] [] 0 0 (by decide)),Z2064,Z2064⟩,⟨Z2999,(R (zp true [35,47,59] [] 0 0 (by decide)) u112 112),Z2999,Z2999⟩⟩,⟨⟨(R u14 Z471 14),(R u81 (zp true [19,37] [16] 1 0 (by decide)) 81),(R (R (zp false [23,24,53] [] 0 0 (by decide)) u88 88) u89 89),(R u14 Z471 14)⟩,⟨Z1420,(zp true [11,26,37] [] 0 0 (by decide)),Z1420,Z1420⟩,⟨bk43.2.1.2.2.1.1,(zp true [21,59,61] [] 0 0 (by decide)),bk43.2.1.2.2.1.1,bk43.2.1.2.2.1.1⟩,⟨Z3246,(R (zp false [20,39] [40] 1 0 (by decide)) u85 85),Z3246,Z3246⟩⟩,⟨⟨(R u16 (R u14 Z790 14) 16),(R u81 (zp true [31,55] [16] 1 0 (by decide)) 81),(zp false [29,33,39] [] 0 0 (by decide)),(R u16 (R u14 Z790 14) 16)⟩,⟨Z1590,(zp true [14,19,62] [] 0 0 (by decide)),Z1590,Z1590⟩,⟨bk49.1.2.2.2.2.1,(zp true [25,31,62] [] 0 0 (by decide)),bk49.1.2.2.2.2.1,bk49.1.2.2.2.2.1⟩,⟨Z3488,(R (zp false [5,20,53] [] 0 0 (by decide)) u85 85),Z3488,Z3488⟩⟩,⟨⟨Z1104,(zp true [7,19,55] [] 0 0 (by decide)),Z1104,Z1104⟩,⟨Z1884,(zp true [14,35,41] [] 0 0 (by decide)),Z1884,Z1884⟩,⟨(R (R Z2835 u115 115) u117 117),(R (R (zp true [28,35,47] [] 0 0 (by decide)) u93 93) u112 112),(R (R Z2835 u115 115) u117 117),(R (R Z2835 u115 115) u117 117)⟩,⟨Z3675,(zp false [9,29,57] [] 0 0 (by decide)),Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u14 Z262 14),(R u81 (zp true [7,38] [16] 1 0 (by decide)) 81),(R (zp false [18,29,30] [] 0 0 (by decide)) u83 83),(R u14 Z262 14)⟩,⟨Z1311,(zp true [11,14,62] [] 0 0 (by decide)),Z1311,Z1311⟩,⟨(R Z2096 u112 112),(R (zp true [19,47,62] [] 0 0 (by decide)) u112 112),(R Z2096 u112 112),(R Z2096 u112 112)⟩,⟨Z3074,(zp true [38,41,62] [] 0 0 (by decide)),Z3074,Z3074⟩⟩,⟨⟨bk107.1.1.1.1.1,(R u81 (zp true [21,59] [16] 1 0 (by decide)) 81),(R (zp false [23,29,53] [] 0 0 (by decide)) u88 88),bk107.1.1.1.1.1⟩,⟨Z1477,(zp true [11,31,37] [] 0 0 (by decide)),Z1477,Z1477⟩,⟨bk45.1.2.1.2.2.1,(R (R (zp true [22,28,47] [] 0 0 (by decide)) u93 93) u112 112),bk45.1.2.1.2.2.1,bk45.1.2.1.2.2.1⟩,⟨Z3272,(zp false [29,39] [40] 0 0 (by decide)),Z3272,Z3272⟩⟩,⟨⟨Z954,(R (zp true [47,55] [32] 0 0 (by decide)) u112 112),Z954,Z954⟩,⟨Z1625,(zp true [14,22,41] [] 0 0 (by decide)),Z1625,Z1625⟩,⟨Z2671,(zp true [25,55,62] [] 0 0 (by decide)),Z2671,Z2671⟩,⟨Z3527,(R (zp false [6,9,23] [] 0 0 (by decide)) u88 88),Z3527,Z3527⟩⟩,⟨⟨(R (R (R Z1144 u82 82) u85 85) u88 88),(zp true [7,22,61] [] 0 0 (by decide)),(R (R (R Z1144 u82 82) u85 85) u88 88),(R (R (R Z1144 u82 82) u85 85) u88 88)⟩,⟨Z1955,(R (zp true [14,41,47] [] 0 0 (by decide)) u112 112),Z1955,Z1955⟩,⟨Z2861,(R (zp true [28,61,62] [] 0 0 (by decide)) u93 93),Z2861,Z2861⟩,⟨Z3722,(R (R (zp false [17,20,30] [] 0 0 (by decide)) u82 82) u85 85),Z3722,Z3722⟩⟩⟩,⟨⟨⟨Z335,(R u81 (zp true [11,31] [16] 1 0 (by decide)) 81),(R (R (zp false [20,23,57] [] 0 0 (by decide)) u85 85) u88 88),Z335⟩,⟨Z1328,(zp true [11,21,55] [] 0 0 (by decide)),Z1328,Z1328⟩,⟨Z2203,(R (zp true [21,25,47] [] 0 0 (by decide)) u112 112),Z2203,Z2203⟩,⟨bk45.2.2.2.1.1,(R (zp true [47,55,61] [] 0 0 (by decide)) u112 112),bk45.2.2.2.1.1,bk45.2.2.2.1.1⟩⟩,⟨⟨(R (R Z616 u80 80) u92 92),(R u81 (zp true [22,62] [16] 1 0 (by decide)) 81),(R (R (zp false [24,27,51] [] 0 0 (by decide)) u89 89) u92 92),(R (R Z616 u80 80) u92 92)⟩,⟨(R u14 Z1529 14),(zp true [11,37,59] [] 0 0 (by decide)),(R u14 Z1529 14),(R u14 Z1529 14)⟩,⟨bk45.2.2.1.1.2.1,(R (zp true [22,41,47] [] 0 0 (by decide)) u112 112),bk45.2.2.1.1.2.1,bk45.2.2.1.1.2.1⟩,⟨Z3295,(R (zp false [3,18,51] [] 0 0 (by decide)) u83 83),Z3295,Z3295⟩⟩,⟨⟨Z1000,(R (zp true [7,11,28] [] 0 0 (by decide)) u93 93),Z1000,Z1000⟩,⟨(R (R Z1675 u80 80) u88 88),(zp true [14,25,62] [] 0 0 (by decide)),(R (R Z1675 u80 80) u88 88),(R (R Z1675 u80 80) u88 88)⟩,⟨Z2736,(zp true [26,31,59] [] 0 0 (by decide)),Z2736,Z2736⟩,⟨Z3578,(R (R (zp false [9,17,27] [] 0 0 (by decide)) u82 82) u92 92),Z3578,Z3578⟩⟩,⟨⟨Z1164,(R (zp true [7,28,31] [] 0 0 (by decide)) u93 93),Z1164,Z1164⟩,⟨Z1994,(zp true [19,22,26] [] 0 0 (by decide)),Z1994,Z1994⟩,⟨(R Z2889 u88 88),(R (zp true [31,38,47] [] 0 0 (by decide)) u112 112),(R Z2889 u88 88),(R Z2889 u88 88)⟩,⟨Z3774,(R (R (zp false [17,24,29] [] 0 0 (by decide)) u82 82) u89 89),Z3774,Z3774⟩⟩⟩⟩,⟨⟨⟨⟨bk1.1.2.2.1.2.2,(m.conC 0 (by decide)),(R (zp false [17,30,63] [] 0 0 (by decide)) u82 82),bk1.1.2.2.1.2.2⟩,⟨Z1210,(zp true [7,37,62] [] 0 0 (by decide)),Z1210,Z1210⟩,⟨Z2048,(R (zp true [19,28,31] [] 0 0 (by decide)) u93 93),Z2048,Z2048⟩,⟨Z2968,(zp true [35,37,38] [] 0 0 (by decide)),Z2968,Z2968⟩⟩,⟨⟨Z386,(R (zp true [14,47] [32] 0 0 (by decide)) u112 112),(R (zp false [20,30,53] [] 0 0 (by decide)) u85 85),Z386⟩,⟨Z1386,(zp true [11,25,35] [] 0 0 (by decide)),Z1386,Z1386⟩,⟨bk107.2.1.1.1.1,(R (zp true [21,37,47] [] 0 0 (by decide)) u112 112),bk107.2.1.1.1.1,bk107.2.1.1.1.1⟩,⟨Z3207,(R (zp false [17,29] [40] 1 0 (by decide)) u82 82),Z3207,Z3207⟩⟩,⟨⟨(R u16 (R u14 Z778 14) 16),(R (R u81 (zp true [28,38] [16] 1 0 (by decide)) 81) u93 93),(R (zp false [27,29,57] [] 0 0 (by decide)) u92 92),(R u16 (R u14 Z778 14) 16)⟩,⟨Z1576,(zp true [11,61,62] [] 0 0 (by decide)),Z1576,Z1576⟩,⟨(R u16 Z2453 16),(R (zp true [25,28,31] [] 0 0 (by decide)) u93 93),(R u16 Z2453 16),(R u16 Z2453 16)⟩,⟨Z3432,(R (R (zp false [5,17,27] [] 0 0 (by decide)) u82 82) u92 92),Z3432,Z3432⟩⟩,⟨⟨Z1056,(R (zp true [7,14,47] [] 0 0 (by decide)) u112 112),Z1056,Z1056⟩,⟨Z1849,(R (zp true [14,28,61] [] 0 0 (by decide)) u93 93),Z1849,Z1849⟩,⟨Z2795,(zp true [26,59,62] [] 0 0 (by decide)),Z2795,Z2795⟩,⟨Z3635,(R (R (zp false [9,24,27] [] 0 0 (by decide)) u89 89) u92 92),Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R (R Z189 u66 66) u67 67),(R u81 (zp true [31] [16,32] 1 0 (by decide)) 81),(R (R (zp false [18,23,51] [] 0 0 (by decide)) u83 83) u88 88),(R (R Z189 u66 66) u67 67)⟩,⟨Z1227,(zp true [11,14,25] [] 0 0 (by decide)),Z1227,Z1227⟩,⟨Z2068,(R (zp true [19,35,47] [] 0 0 (by decide)) u112 112),Z2068,Z2068⟩,⟨bk43.2.2.2.2.2.1,(zp true [35,59,62] [] 0 0 (by decide)),bk43.2.2.2.2.2.1,bk43.2.2.2.2.2.1⟩⟩,⟨⟨(R u14 Z477 14),(R u81 (zp true [19,59] [16] 1 0 (by decide)) 81),(R (R (zp false [23,27,29] [] 0 0 (by decide)) u88 88) u92 92),(R u14 Z477 14)⟩,⟨Z1424,(zp true [11,26,61] [] 0 0 (by decide)),Z1424,Z1424⟩,⟨bk43.2.1.2.2.1.2,(R (zp true [22,25,28] [] 0 0 (by decide)) u93 93),bk43.2.1.2.2.1.2,bk43.2.1.2.2.1.2⟩,⟨Z3260,(R (zp false [20,57] [40] 1 0 (by decide)) u85 85),Z3260,Z3260⟩⟩,⟨⟨(R u16 Z794 16),(R (R u81 (zp true [35,47] [16] 1 0 (by decide)) 81) u112 112),(zp false [29,51,63] [] 0 0 (by decide)),(R u16 Z794 16)⟩,⟨Z1604,(R (zp true [14,21,28] [] 0 0 (by decide)) u93 93),Z1604,Z1604⟩,⟨bk49.2.1.1.2.2.1,(zp true [25,35,59] [] 0 0 (by decide)),bk49.2.1.1.2.2.1,bk49.2.1.1.2.2.1⟩,⟨Z3495,(R (zp false [5,23,29] [] 0 0 (by decide)) u88 88),Z3495,Z3495⟩⟩,⟨⟨Z1108,(zp true [7,21,26] [] 0 0 (by decide)),Z1108,Z1108⟩,⟨Z1888,(zp true [14,35,61] [] 0 0 (by decide)),Z1888,Z1888⟩,⟨Z2840,(R (R (zp true [28,38,47] [] 0 0 (by decide)) u93 93) u112 112),Z2840,Z2840⟩,⟨Z3683,(zp false [9,57,63] [] 0 0 (by decide)),Z3683,Z3683⟩⟩⟩,⟨⟨⟨(R (R (R Z294 u66 66) u69 69) u78 78),(R u81 (zp true [7,55] [16] 1 0 (by decide)) 81),(R (zp false [18,29,63] [] 0 0 (by decide)) u83 83),(R (R (R Z294 u66 66) u69 69) u78 78)⟩,⟨Z1315,(R (zp true [11,19,47] [] 0 0 (by decide)) u112 112),Z1315,Z1315⟩,⟨Z2102,(zp true [19,59,61] [] 0 0 (by decide)),Z2102,Z2102⟩,⟨Z3078,(R (zp true [38,47,62] [] 0 0 (by decide)) u112 112),Z3078,Z3078⟩⟩,⟨⟨Z565,(R u81 (zp true [22,26] [16] 1 0 (by decide)) 81),(R (zp false [23,30,53] [] 0 0 (by decide)) u88 88),Z565⟩,⟨Z1489,(zp true [11,31,55] [] 0 0 (by decide)),Z1489,Z1489⟩,⟨bk109.1.2.2.2.2.1,(zp true [22,31,38] [] 0 0 (by decide)),bk109.1.2.2.2.2.1,bk109.1.2.2.2.2.1⟩,⟨Z3276,(zp false [53,63] [40] 0 0 (by decide)),Z3276,Z3276⟩⟩,⟨⟨(R Z960 u17 17),(R (R u81 (zp true [47,62] [16] 1 0 (by decide)) 81) u112 112),(R Z960 u17 17),(R Z960 u17 17)⟩,⟨(R u16 Z1635 16),(zp true [14,22,61] [] 0 0 (by decide)),(R u16 Z1635 16),(R u16 Z1635 16)⟩,⟨(R (R Z2675 u114 114) u115 115),(R (zp true [26,28,31] [] 0 0 (by decide)) u93 93),(R (R Z2675 u114 114) u115 115),(R (R Z2675 u114 114) u115 115)⟩,⟨Z3540,(R (zp false [6,18,29] [] 0 0 (by decide)) u83 83),Z3540,Z3540⟩⟩,⟨⟨Z1149,(zp true [7,25,59] [] 0 0 (by decide)),Z1149,Z1149⟩,⟨Z1965,(zp true [14,41,62] [] 0 0 (by decide)),Z1965,Z1965⟩,⟨Z2866,(R (zp true [31,35,47] [] 0 0 (by decide)) u112 112),Z2866,Z2866⟩,⟨Z3739,(R (R (zp false [17,20,57] [] 0 0 (by decide)) u82 82) u85 85),Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R (R Z348 u67 67) u69 69),(R u81 (zp true [11,55] [16] 1 0 (by decide)) 81),(R (R (zp false [20,24,39] [] 0 0 (by decide)) u85 85) u89 89),(R (R Z348 u67 67) u69 69)⟩,⟨(R (R (R Z1354 u82 82) u89 89) u92 92),(zp true [11,22,25] [] 0 0 (by decide)),(R (R (R Z1354 u82 82) u89 89) u92 92),(R (R (R Z1354 u82 82) u89 89) u92 92)⟩,⟨bk43.1.2.2.2.2.1,(zp true [21,26,35] [] 0 0 (by decide)),bk43.1.2.2.2.2.1,bk43.1.2.2.2.2.1⟩,⟨bk109.2.2.2.1.2.2,(R (zp true [47,61,62] [] 0 0 (by decide)) u112 112),bk109.2.2.2.1.2.2,bk109.2.2.2.1.2.2⟩⟩,⟨⟨(R u45 (R u14 Z628 14) 45),(R u81 (zp true [25,35] [16] 1 0 (by decide)) 81),(R (zp false [24,29,30] [] 0 0 (by decide)) u89 89),(R u45 (R u14 Z628 14) 45)⟩,⟨(R u14 Z1535 14),(zp true [11,38,55] [] 0 0 (by decide)),(R u14 Z1535 14),(R u14 Z1535 14)⟩,⟨bk45.2.1.2.2.1,(zp true [22,41,62] [] 0 0 (by decide)),bk45.2.1.2.2.1,bk45.2.1.2.2.1⟩,⟨Z3303,(R (zp false [3,20,30] [] 0 0 (by decide)) u85 85),Z3303,Z3303⟩⟩,⟨⟨Z1004,(zp true [7,11,38] [] 0 0 (by decide)),Z1004,Z1004⟩,⟨(R u49 bk1.2.1.2.2.2.1 49),(zp true [14,26,37] [] 0 0 (by decide)),(R u49 bk1.2.1.2.2.2.1 49),(R u49 bk1.2.1.2.2.2.1 49)⟩,⟨Z2749,(R (zp true [26,35,47] [] 0 0 (by decide)) u112 112),Z2749,Z2749⟩,⟨Z3585,(R (zp false [9,17,57] [] 0 0 (by decide)) u82 82),Z3585,Z3585⟩⟩,⟨⟨Z1170,(R (zp true [7,28,61] [] 0 0 (by decide)) u93 93),Z1170,Z1170⟩,⟨Z2008,(R (zp true [19,22,47] [] 0 0 (by decide)) u112 112),Z2008,Z2008⟩,⟨bk49.2.2.2.1.1,(zp true [31,38,62] [] 0 0 (by decide)),bk49.2.2.2.1.1,bk49.2.2.2.1.1⟩,⟨Z3810,(R (R (zp false [17,24,63] [] 0 0 (by decide)) u82 82) u89 89),Z3810,Z3810⟩⟩⟩⟩,⟨⟨⟨⟨bk1.2.1.1.2.2.1,(m.conC 7 (by decide)),(R (zp false [17,53,63] [] 0 0 (by decide)) u82 82),bk1.2.1.1.2.2.1⟩,⟨Z1214,(R (zp true [7,47,59] [] 0 0 (by decide)) u112 112),Z1214,Z1214⟩,⟨Z2052,(R (zp true [19,28,59] [] 0 0 (by decide)) u93 93),Z2052,Z2052⟩,⟨Z2985,(R (zp true [35,38,47] [] 0 0 (by decide)) u112 112),Z2985,Z2985⟩⟩,⟨⟨(R (R Z404 u80 80) u88 88),(R u81 (zp true [14,62] [16] 1 0 (by decide)) 81),(R (zp false [20,39,63] [] 0 0 (by decide)) u85 85),(R (R Z404 u80 80) u88 88)⟩,⟨(R (R (R Z1410 u83 83) u89 89) u92 92),(R (zp true [11,25,47] [] 0 0 (by decide)) u112 112),(R (R (R Z1410 u83 83) u89 89) u92 92),(R (R (R Z1410 u83 83) u89 89) u92 92)⟩,⟨bk107.1.2.2.1.1,(R (zp true [21,41,47] [] 0 0 (by decide)) u112 112),bk107.1.2.2.1.1,bk107.1.2.2.1.1⟩,⟨Z3211,(R (R (zp false [20,23] [40] 1 0 (by decide)) u85 85) u88 88),Z3211,Z3211⟩⟩,⟨⟨(R u16 Z782 16),(R (R u81 (zp true [28,59] [16] 1 0 (by decide)) 81) u93 93),(R (zp false [27,30,54] [] 0 0 (by decide)) u92 92),(R u16 Z782 16)⟩,⟨Z1582,(R (zp true [14,19,28] [] 0 0 (by decide)) u93 93),Z1582,Z1582⟩,⟨bk49.1.1.1.2.1,(R (zp true [25,28,62] [] 0 0 (by decide)) u93 93),bk49.1.1.1.2.1,bk49.1.1.1.2.1⟩,⟨Z3451,(R (zp false [5,17,57] [] 0 0 (by decide)) u82 82),Z3451,Z3451⟩⟩,⟨⟨Z1096,(zp true [7,14,62] [] 0 0 (by decide)),Z1096,Z1096⟩,⟨Z1858,(zp true [14,31,41] [] 0 0 (by decide)),Z1858,Z1858⟩,⟨Z2802,(R (zp true [28,31,38] [] 0 0 (by decide)) u93 93),Z2802,Z2802⟩,⟨Z3654,(R (zp false [9,24,53] [] 0 0 (by decide)) u89 89),Z3654,Z3654⟩⟩⟩,⟨⟨⟨bk1.2.2.1.2.1.2,(R u81 (zp true [7,19] [16] 1 0 (by decide)) 81),(R (R (zp false [18,24,63] [] 0 0 (by decide)) u83 83) u89 89),bk1.2.2.1.2.1.2⟩,⟨Z1267,(zp true [11,14,35] [] 0 0 (by decide)),Z1267,Z1267⟩,⟨Z2079,(R (zp true [19,38,47] [] 0 0 (by decide)) u112 112),Z2079,Z2079⟩,⟨(R (R Z3047 u115 115) u121 121),(R (zp true [37,47,59] [] 0 0 (by decide)) u112 112),(R (R Z3047 u115 115) u121 121),(R (R Z3047 u115 115) u121 121)⟩⟩,⟨⟨(R (R (R Z507 u66 66) u73 73) u78 78),(R u81 (zp true [21,25] [16] 1 0 (by decide)) 81),(R (R (zp false [23,27,53] [] 0 0 (by decide)) u88 88) u92 92),(R (R (R Z507 u66 66) u73 73) u78 78)⟩,⟨Z1428,(R (zp true [11,28,37] [] 0 0 (by decide)) u93 93),Z1428,Z1428⟩,⟨bk107.2.1.2.1.2.1,(R (zp true [22,26,28] [] 0 0 (by decide)) u93 93),bk107.2.1.2.1.2.1,bk107.2.1.2.1.2.1⟩,⟨Z3264,(R (zp false [23,29] [40] 0 0 (by decide)) u88 88),Z3264,Z3264⟩⟩,⟨⟨Z894,(R (R u81 (zp true [38,47] [16] 1 0 (by decide)) 81) u112 112),(zp false [30,39,54] [] 0 0 (by decide)),Z894⟩,⟨Z1608,(zp true [14,21,55] [] 0 0 (by decide)),Z1608,Z1608⟩,⟨Z2637,(zp true [25,41,59] [] 0 0 (by decide)),Z2637,Z2637⟩,⟨Z3503,(R (zp false [5,24,29] [] 0 0 (by decide)) u89 89),Z3503,Z3503⟩⟩,⟨⟨Z1112,(zp true [7,21,55] [] 0 0 (by decide)),Z1112,Z1112⟩,⟨Z1913,(zp true [14,37,59] [] 0 0 (by decide)),Z1913,Z1913⟩,⟨Z2852,(R (R (zp true [28,47,59] [] 0 0 (by decide)) u93 93) u112 112),Z2852,Z2852⟩,⟨Z3710,(R (R (zp false [17,18,29] [] 0 0 (by decide)) u82 82) u83 83),Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R (R (R Z298 u66 66) u69 69) u78 78),(R u81 (zp true [11,14] [16] 1 0 (by decide)) 81),(R (zp false [18,51,63] [] 0 0 (by decide)) u83 83),(R (R (R Z298 u66 66) u69 69) u78 78)⟩,⟨Z1320,(zp true [11,21,25] [] 0 0 (by decide)),Z1320,Z1320⟩,⟨(R u109 bk107.1.2.1.1.2.1 109),(zp true [21,22,35] [] 0 0 (by decide)),(R u109 bk107.1.2.1.1.2.1 109),(R u109 bk107.1.2.1.1.2.1 109)⟩,⟨(R Z3100 u92 92),(R (zp true [41,47,62] [] 0 0 (by decide)) u112 112),(R Z3100 u92 92),(R Z3100 u92 92)⟩⟩,⟨⟨(R u16 Z582 16),(R u81 (zp true [22,37] [16] 1 0 (by decide)) 81),(R (zp false [23,39,63] [] 0 0 (by decide)) u88 88),(R u16 Z582 16)⟩,⟨Z1520,(R (zp true [11,35,47] [] 0 0 (by decide)) u112 112),Z1520,Z1520⟩,⟨bk109.2.1.1.2.2.2,(zp true [22,31,59] [] 0 0 (by decide)),bk109.2.1.1.2.2.2,bk109.2.1.1.2.2.2⟩,⟨Z3280,(R (R (zp false [3,17,27] [] 0 0 (by decide)) u82 82) u92 92),Z3280,Z3280⟩⟩,⟨⟨Z992,(R u81 (zp true [59,61] [16] 1 0 (by decide)) 81),Z992,Z992⟩,⟨(R u16 Z1642 16),(zp true [14,25,35] [] 0 0 (by decide)),(R u16 Z1642 16),(R u16 Z1642 16)⟩,⟨(R Z2680 u114 114),(R (zp true [26,28,61] [] 0 0 (by decide)) u93 93),(R Z2680 u114 114),(R Z2680 u114 114)⟩,⟨Z3551,(R (R (zp false [6,23,24] [] 0 0 (by decide)) u88 88) u89 89),Z3551,Z3551⟩⟩,⟨⟨Z1153,(zp true [7,26,31] [] 0 0 (by decide)),Z1153,Z1153⟩,⟨Z1982,(R (zp true [14,47,62] [] 0 0 (by decide)) u112 112),Z1982,Z1982⟩,⟨Z2871,(zp true [31,35,62] [] 0 0 (by decide)),Z2871,Z2871⟩,⟨Z3759,(R (R (zp false [17,23,29] [] 0 0 (by decide)) u82 82) u88 88),Z3759,Z3759⟩⟩⟩,⟨⟨⟨Z353,(R u81 (zp true [14,19] [16] 1 0 (by decide)) 81),(R (R (zp false [20,27,30] [] 0 0 (by decide)) u85 85) u92 92),Z353⟩,⟨(R (R Z1359 u82 82) u92 92),(zp true [11,22,35] [] 0 0 (by decide)),(R (R Z1359 u82 82) u92 92),(R (R Z1359 u82 82) u92 92)⟩,⟨bk43.1.2.2.2.1.1,(zp true [21,26,55] [] 0 0 (by decide)),bk43.1.2.2.2.1.1,bk43.1.2.2.2.1.1⟩,⟨Z3180,(zp true [59,61,62] [] 0 0 (by decide)),Z3180,Z3180⟩⟩,⟨⟨(R u16 (R u14 Z683 14) 16),(R u81 (zp true [25,59] [16] 1 0 (by decide)) 81),(R (zp false [24,29,63] [] 0 0 (by decide)) u89 89),(R u16 (R u14 Z683 14) 16)⟩,⟨(R u14 Z1539 14),(R (zp true [11,41,47] [] 0 0 (by decide)) u112 112),(R u14 Z1539 14),(R u14 Z1539 14)⟩,⟨(R u45 (R u14 Z2338 14) 45),(R (zp true [22,47,62] [] 0 0 (by decide)) u112 112),(R u45 (R u14 Z2338 14) 45),(R u45 (R u14 Z2338 14) 45)⟩,⟨(R Z3314 u112 112),(R (zp false [3,24,63] [] 0 0 (by decide)) u89 89),(R Z3314 u112 112),(R Z3314 u112 112)⟩⟩,⟨⟨Z1008,(zp true [7,11,61] [] 0 0 (by decide)),Z1008,Z1008⟩,⟨Z1756,(zp true [14,26,55] [] 0 0 (by decide)),Z1756,Z1756⟩,⟨Z2757,(zp true [26,37,62] [] 0 0 (by decide)),Z2757,Z2757⟩,⟨Z3594,(R (R (zp false [9,20,24] [] 0 0 (by decide)) u85 85) u89 89),Z3594,Z3594⟩⟩,⟨⟨(R (R (R Z1195 u83 83) u85 85) u88 88),(R (zp true [7,31,47] [] 0 0 (by decide)) u112 112),(R (R (R Z1195 u83 83) u85 85) u88 88),(R (R (R Z1195 u83 83) u85 85) u88 88)⟩,⟨Z2018,(R (zp true [19,25,28] [] 0 0 (by decide)) u93 93),Z2018,Z2018⟩,⟨Z2949,(zp true [31,41,61] [] 0 0 (by decide)),Z2949,Z2949⟩,⟨Z3827,(R (R (zp false [17,27,51] [] 0 0 (by decide)) u82 82) u92 92),Z3827,Z3827⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.2.1.2.1,(m.conC 2 (by decide)),(R (zp false [17,29,39] [] 0 0 (by decide)) u82 82),bk1.1.1.2.1.2.1⟩,⟨Z1203,(zp true [7,35,37] [] 0 0 (by decide)),Z1203,Z1203⟩,⟨Z2032,(zp true [19,25,59] [] 0 0 (by decide)),Z2032,Z2032⟩,⟨Z2958,(R (zp true [31,47,62] [] 0 0 (by decide)) u112 112),Z2958,Z2958⟩⟩,⟨⟨(R u16 Z367 16),(R (R u81 (zp true [14,28] [16] 1 0 (by decide)) 81) u93 93),(R (zp false [20,29,30] [] 0 0 (by decide)) u85 85),(R u16 Z367 16)⟩,⟨Z1365,(zp true [11,22,55] [] 0 0 (by decide)),Z1365,Z1365⟩,⟨bk43.2.1.1.1.2.1,(R (R (zp true [21,28,47] [] 0 0 (by decide)) u93 93) u112 112),bk43.2.1.1.1.2.1,bk43.2.1.1.1.2.1⟩,⟨Z3186,(R (zp false [6,20] [40] 1 0 (by decide)) u85 85),Z3186,Z3186⟩⟩,⟨⟨Z764,(R u81 (zp true [26,41] [16] 1 0 (by decide)) 81),(R (zp false [24,53,63] [] 0 0 (by decide)) u89 89),Z764⟩,⟨(R (R Z1566 u78 78) u93 93),(R (zp true [11,47,61] [] 0 0 (by decide)) u112 112),(R (R Z1566 u78 78) u93 93),(R (R Z1566 u78 78) u93 93)⟩,⟨(R u45 bk43.2.2.1.2.1.2 45),(zp true [22,59,62] [] 0 0 (by decide)),(R u45 bk43.2.2.1.2.1.2 45),(R u45 bk43.2.2.1.2.1.2 45)⟩,⟨Z3325,(zp false [3,29,51] [] 0 0 (by decide)),Z3325,Z3325⟩⟩,⟨⟨(R (R (R (R Z1036 u82 82) u83 83) u88 88) u92 92),(zp true [7,14,25] [] 0 0 (by decide)),(R (R (R (R Z1036 u82 82) u83 83) u88 88) u92 92),(R (R (R (R Z1036 u82 82) u83 83) u88 88) u92 92)⟩,⟨(R (R (R Z1782 u66 66) u97 97) u114 114),(R (zp true [14,28,35] [] 0 0 (by decide)) u93 93),(R (R (R Z1782 u66 66) u97 97) u114 114),(R (R (R Z1782 u66 66) u97 97) u114 114)⟩,⟨(R (R Z2781 u114 114) u117 117),(zp true [26,41,62] [] 0 0 (by decide)),(R (R Z2781 u114 114) u117 117),(R (R Z2781 u114 114) u117 117)⟩,⟨Z3615,(R (zp false [9,20,63] [] 0 0 (by decide)) u85 85),Z3615,Z3615⟩⟩⟩,⟨⟨⟨Z162,(zb 62 0 (by decide)),(R (R (zp false [18,20,39] [] 0 0 (by decide)) u83 83) u85 85),Z162⟩,⟨Z1219,(zp true [7,55,62] [] 0 0 (by decide)),Z1219,Z1219⟩,⟨Z2060,(R (zp true [19,31,47] [] 0 0 (by decide)) u112 112),Z2060,Z2060⟩,⟨(R (R Z2996 u114 114) u121 121),(zp true [35,41,61] [] 0 0 (by decide)),(R (R Z2996 u114 114) u121 121),(R (R Z2996 u114 114) u121 121)⟩⟩,⟨⟨Z459,(R (R u81 (zp true [19,28] [16] 1 0 (by decide)) 81) u93 93),(R (R (zp false [23,24,29] [] 0 0 (by decide)) u88 88) u89 89),Z459⟩,⟨Z1417,(R (zp true [11,26,28] [] 0 0 (by decide)) u93 93),Z1417,Z1417⟩,⟨Z2242,(R (zp true [21,47,61] [] 0 0 (by decide)) u112 112),Z2242,Z2242⟩,⟨Z3237,(R (zp false [20,29] [46] 0 1 (by decide)) u85 85),Z3237,Z3237⟩⟩,⟨⟨(R u16 Z787 16),(R u81 (zp true [31,38] [16] 1 0 (by decide)) 81),(zp false [29,30,54] [] 0 0 (by decide)),(R u16 Z787 16)⟩,⟨Z1587,(zp true [14,19,55] [] 0 0 (by decide)),Z1587,Z1587⟩,⟨bk49.1.2.2.2.1,(R (zp true [25,31,47] [] 0 0 (by decide)) u112 112),bk49.1.2.2.2.1,bk49.1.2.2.2.1⟩,⟨Z3460,(R (R (zp false [5,20,27] [] 0 0 (by decide)) u85 85) u92 92),Z3460,Z3460⟩⟩,⟨⟨Z1101,(zp true [7,19,31] [] 0 0 (by decide)),Z1101,Z1101⟩,⟨Z1876,(zp true [14,31,62] [] 0 0 (by decide)),Z1876,Z1876⟩,⟨Z2823,(R (zp true [28,31,61] [] 0 0 (by decide)) u93 93),Z2823,Z2823⟩,⟨Z3670,(R (zp false [9,27,57] [] 0 0 (by decide)) u92 92),Z3670,Z3670⟩⟩⟩,⟨⟨⟨(R u14 Z249 14),(R (R u81 (zp true [7,28] [16] 1 0 (by decide)) 81) u93 93),(R (R (zp false [18,27,54] [] 0 0 (by decide)) u83 83) u92 92),(R u14 Z249 14)⟩,⟨Z1308,(zp true [11,14,55] [] 0 0 (by decide)),Z1308,Z1308⟩,⟨Z2088,(R (zp true [19,47,55] [] 0 0 (by decide)) u112 112),Z2088,Z2088⟩,⟨Z3067,(zp true [38,41,55] [] 0 0 (by decide)),Z3067,Z3067⟩⟩,⟨⟨bk43.1.1.2.1.2.1,(R u81 (zp true [21,41] [16] 1 0 (by decide)) 81),(R (zp false [23,29,33] [] 0 0 (by decide)) u88 88),bk43.1.1.2.1.2.1⟩,⟨Z1436,(R (zp true [11,28,61] [] 0 0 (by decide)) u93 93),Z1436,Z1436⟩,⟨bk107.2.2.1.1.1,(R (zp true [22,26,47] [] 0 0 (by decide)) u112 112),bk107.2.2.1.1.1,bk107.2.2.1.1.1⟩,⟨Z3269,(R (zp false [24,30] [40] 0 0 (by decide)) u89 89),Z3269,Z3269⟩⟩,⟨⟨(R Z908 u17 17),(R u81 (zp true [41,61] [16] 1 0 (by decide)) 81),(zp false [51,54,63] [] 0 0 (by decide)),(R Z908 u17 17)⟩,⟨(R Z1620 u93 93),(R (zp true [14,22,28] [] 0 0 (by decide)) u93 93),(R Z1620 u93 93),(R Z1620 u93 93)⟩,⟨Z2648,(R (zp true [25,47,62] [] 0 0 (by decide)) u112 112),Z2648,Z2648⟩,⟨Z3519,(zp false [5,29,53] [] 0 0 (by decide)),Z3519,Z3519⟩⟩,⟨⟨Z1141,(zp true [7,22,31] [] 0 0 (by decide)),Z1141,Z1141⟩,⟨Z1947,(zp true [14,38,55] [] 0 0 (by decide)),Z1947,Z1947⟩,⟨Z2858,(R (zp true [28,55,62] [] 0 0 (by decide)) u93 93),Z2858,Z2858⟩,⟨Z3718,(R (R (R (zp false [17,20,24] [] 0 0 (by decide)) u82 82) u85 85) u89 89),Z3718,Z3718⟩⟩⟩,⟨⟨⟨Z320,(R u81 (zp true [11,25] [16] 1 0 (by decide)) 81),(R (R (zp false [20,23,39] [] 0 0 (by decide)) u85 85) u88 88),Z320⟩,⟨Z1325,(zp true [11,21,38] [] 0 0 (by decide)),Z1325,Z1325⟩,⟨Z2178,(zp true [21,25,35] [] 0 0 (by decide)),Z2178,Z2178⟩,⟨Z3105,(zp true [41,59,62] [] 0 0 (by decide)),Z3105,Z3105⟩⟩,⟨⟨(R Z613 u80 80),(R u81 (zp true [22,55] [16] 1 0 (by decide)) 81),(R (R (zp false [24,27,29] [] 0 0 (by decide)) u89 89) u92 92),(R Z613 u80 80)⟩,⟨Z1526,(zp true [11,37,38] [] 0 0 (by decide)),Z1526,Z1526⟩,⟨bk109.1.2.1.1.2,(zp true [22,38,41] [] 0 0 (by decide)),bk109.1.2.1.1.2,bk109.1.2.1.1.2⟩,⟨Z3291,(R (R (zp false [3,18,27] [] 0 0 (by decide)) u83 83) u92 92),Z3291,Z3291⟩⟩,⟨⟨Z997,(zp true [7,11,22] [] 0 0 (by decide)),Z997,Z997⟩,⟨(R (R (R Z1672 u80 80) u88 88) u92 92),(zp true [14,25,55] [] 0 0 (by decide)),(R (R (R Z1672 u80 80) u88 88) u92 92),(R (R (R Z1672 u80 80) u88 88) u92 92)⟩,⟨bk49.2.1.2.2.2.1,(zp true [26,31,41] [] 0 0 (by decide)),bk49.2.1.2.2.2.1,bk49.2.1.2.2.2.1⟩,⟨Z3572,(R (R (zp false [9,17,20] [] 0 0 (by decide)) u82 82) u85 85),Z3572,Z3572⟩⟩,⟨⟨Z1160,(zp true [7,26,59] [] 0 0 (by decide)),Z1160,Z1160⟩,⟨Z1991,(zp true [14,59,62] [] 0 0 (by decide)),Z1991,Z1991⟩,⟨Z2880,(zp true [31,37,61] [] 0 0 (by decide)),Z2880,Z2880⟩,⟨Z3765,(R (R (zp false [17,23,57] [] 0 0 (by decide)) u82 82) u88 88),Z3765,Z3765⟩⟩⟩⟩,⟨⟨⟨⟨bk1.1.2.1.2.1.1,(m.conC 8 (by decide)),(R (zp false [17,29,57] [] 0 0 (by decide)) u82 82),bk1.1.2.1.2.1.1⟩,⟨Z1207,(zp true [7,35,62] [] 0 0 (by decide)),Z1207,Z1207⟩,⟨Z2044,(zp true [19,26,35] [] 0 0 (by decide)),Z2044,Z2044⟩,⟨Z2962,(zp true [31,59,61] [] 0 0 (by decide)),Z2962,Z2962⟩⟩,⟨⟨(R u16 Z373 16),(R u81 (zp true [14,38] [16] 1 0 (by decide)) 81),(R (zp false [20,29,54] [] 0 0 (by decide)) u85 85),(R u16 Z373 16)⟩,⟨Z1383,(zp true [11,25,26] [] 0 0 (by decide)),Z1383,Z1383⟩,⟨(R u43 Z2225 43),(R (zp true [21,35,47] [] 0 0 (by decide)) u112 112),(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨Z3202,(R (R (zp false [17,20] [40] 1 0 (by decide)) u82 82) u85 85),Z3202,Z3202⟩⟩,⟨⟨(R Z774 u80 80),(R u81 (zp true [26,62] [16] 1 0 (by decide)) 81),(R (zp false [27,29,51] [] 0 0 (by decide)) u92 92),(R Z774 u80 80)⟩,⟨Z1572,(zp true [11,55,62] [] 0 0 (by decide)),Z1572,Z1572⟩,⟨(R u109 bk107.2.2.1.1.2.2 109),(R (zp true [25,26,47] [] 0 0 (by decide)) u112 112),(R u109 bk107.2.2.1.1.2.2 109),(R u109 bk107.2.2.1.1.2.2 109)⟩,⟨Z3375,(R (R (zp false [5,17,20] [] 0 0 (by decide)) u82 82) u85 85),Z3375,Z3375⟩⟩,⟨⟨(R (R (R Z1040 u83 83) u88 88) u92 92),(zp true [7,14,35] [] 0 0 (by decide)),(R (R (R Z1040 u83 83) u88 88) u92 92),(R (R (R Z1040 u83 83) u88 88) u92 92)⟩,⟨bk107.1.1.2.1.2.2,(R (R (zp true [14,28,47] [] 0 0 (by decide)) u93 93) u112 112),bk107.1.1.2.1.2.2,bk107.1.1.2.1.2.2⟩,⟨(R (R Z2785 u114 114) u117 117),(R (zp true [26,47,62] [] 0 0 (by decide)) u112 112),(R (R Z2785 u114 114) u117 117),(R (R Z2785 u114 114) u117 117)⟩,⟨Z3620,(R (zp false [9,23,53] [] 0 0 (by decide)) u88 88),Z3620,Z3620⟩⟩⟩,⟨⟨⟨Z185,(zb 62 3 (by decide)),(R (R (zp false [18,23,29] [] 0 0 (by decide)) u83 83) u88 88),Z185⟩,⟨Z1223,(zp true [11,14,19] [] 0 0 (by decide)),Z1223,Z1223⟩,⟨Z2065,(zp true [19,31,62] [] 0 0 (by decide)),Z2065,Z2065⟩,⟨bk43.2.2.2.2.1.2,(R (zp true [35,47,61] [] 0 0 (by decide)) u112 112),bk43.2.2.2.2.1.2,bk43.2.2.2.2.1.2⟩⟩,⟨⟨(R u14 Z472 14),(R u81 (zp true [19,41] [16] 1 0 (by decide)) 81),(R (R (zp false [23,24,54] [] 0 0 (by decide)) u88 88) u89 89),(R u14 Z472 14)⟩,⟨Z1421,(zp true [11,26,38] [] 0 0 (by decide)),Z1421,Z1421⟩,⟨bk43.2.1.2.1.1,(zp true [21,59,62] [] 0 0 (by decide)),bk43.2.1.2.1.1,bk43.2.1.2.1.1⟩,⟨Z3252,(R (zp false [20,51] [40] 1 0 (by decide)) u85 85),Z3252,Z3252⟩⟩,⟨⟨(R u16 (R u14 Z791 14) 16),(R u81 (zp true [31,59] [16] 1 0 (by decide)) 81),(zp false [29,39,51] [] 0 0 (by decide)),(R u16 (R u14 Z791 14) 16)⟩,⟨Z1591,(zp true [14,21,22] [] 0 0 (by decide)),Z1591,Z1591⟩,⟨bk49.1.2.1.1.2.2,(zp true [25,35,41] [] 0 0 (by decide)),bk49.1.2.1.1.2.2,bk49.1.2.1.1.2.2⟩,⟨Z3489,(R (zp false [5,20,63] [] 0 0 (by decide)) u85 85),Z3489,Z3489⟩⟩,⟨⟨Z1105,(zp true [7,19,59] [] 0 0 (by decide)),Z1105,Z1105⟩,⟨Z1885,(R (zp true [14,35,47] [] 0 0 (by decide)) u112 112),Z1885,Z1885⟩,⟨(R (R Z2836 u115 115) u117 117),(R (zp true [28,35,55] [] 0 0 (by decide)) u93 93),(R (R Z2836 u115 115) u117 117),(R (R Z2836 u115 115) u117 117)⟩,⟨Z3677,(zp false [9,29,63] [] 0 0 (by decide)),Z3677,Z3677⟩⟩⟩,⟨⟨⟨(R u14 Z267 14),(R u81 (zp true [7,41] [16] 1 0 (by decide)) 81),(R (zp false [18,29,39] [] 0 0 (by decide)) u83 83),(R u14 Z267 14)⟩,⟨Z1312,(zp true [11,19,22] [] 0 0 (by decide)),Z1312,Z1312⟩,⟨(R Z2099 u112 112),(zp true [19,55,59] [] 0 0 (by decide)),(R Z2099 u112 112),(R Z2099 u112 112)⟩,⟨Z3075,(R (zp true [38,47,55] [] 0 0 (by decide)) u112 112),Z3075,Z3075⟩⟩,⟨⟨bk107.1.1.1.1.2.2,(R u81 (zp true [21,61] [16] 1 0 (by decide)) 81),(R (zp false [23,29,54] [] 0 0 (by decide)) u88 88),bk107.1.1.1.1.2.2⟩,⟨Z1484,(zp true [11,31,38] [] 0 0 (by decide)),Z1484,Z1484⟩,⟨bk45.2.1.1.2.2.2,(R (zp true [22,28,59] [] 0 0 (by decide)) u93 93),bk45.2.1.1.2.2.2,bk45.2.1.1.2.2.2⟩,⟨Z3273,(zp false [29,63] [40] 0 0 (by decide)),Z3273,Z3273⟩⟩,⟨⟨(R Z957 u17 17),(R (R u81 (zp true [47,59] [16] 1 0 (by decide)) 81) u112 112),(R Z957 u17 17),(R Z957 u17 17)⟩,⟨(R u16 Z1628 16),(R (zp true [14,22,47] [] 0 0 (by decide)) u112 112),(R u16 Z1628 16),(R u16 Z1628 16)⟩,⟨Z2672,(zp true [25,59,61] [] 0 0 (by decide)),Z2672,Z2672⟩,⟨Z3531,(R (zp false [6,9,24] [] 0 0 (by decide)) u89 89),Z3531,Z3531⟩⟩,⟨⟨(R (R Z1145 u85 85) u88 88),(zp true [7,22,62] [] 0 0 (by decide)),(R (R Z1145 u85 85) u88 88),(R (R Z1145 u85 85) u88 88)⟩,⟨Z1956,(zp true [14,41,55] [] 0 0 (by decide)),Z1956,Z1956⟩,⟨Z2862,(zp true [31,35,37] [] 0 0 (by decide)),Z2862,Z2862⟩,⟨Z3733,(R (R (zp false [17,20,39] [] 0 0 (by decide)) u82 82) u85 85),Z3733,Z3733⟩⟩⟩,⟨⟨⟨Z336,(R u81 (zp true [11,38] [16] 1 0 (by decide)) 81),(R (R (zp false [20,23,63] [] 0 0 (by decide)) u85 85) u88 88),Z336⟩,⟨Z1330,(zp true [11,21,59] [] 0 0 (by decide)),Z1330,Z1330⟩,⟨Z2204,(zp true [21,25,55] [] 0 0 (by decide)),Z2204,Z2204⟩,⟨bk45.2.2.2.2.1.2,(R (zp true [47,55,62] [] 0 0 (by decide)) u112 112),bk45.2.2.2.2.1.2,bk45.2.2.2.2.1.2⟩⟩,⟨⟨(R (R Z617 u80 80) u92 92),(R u81 (zp true [25,26] [16] 1 0 (by decide)) 81),(R (R (zp false [24,27,53] [] 0 0 (by decide)) u89 89) u92 92),(R (R Z617 u80 80) u92 92)⟩,⟨(R u14 Z1531 14),(zp true [11,37,61] [] 0 0 (by decide)),(R u14 Z1531 14),(R u14 Z1531 14)⟩,⟨bk45.2.2.1.1.1,(zp true [22,41,55] [] 0 0 (by decide)),bk45.2.2.1.1.1,bk45.2.2.1.1.1⟩,⟨Z3297,(R (R (zp false [3,20,23] [] 0 0 (by decide)) u85 85) u88 88),Z3297,Z3297⟩⟩,⟨⟨Z1001,(zp true [7,11,31] [] 0 0 (by decide)),Z1001,Z1001⟩,⟨(R (R (R Z1676 u80 80) u88 88) u92 92),(R (zp true [14,26,28] [] 0 0 (by decide)) u93 93),(R (R (R Z1676 u80 80) u88 88) u92 92),(R (R (R Z1676 u80 80) u88 88) u92 92)⟩,⟨Z2743,(zp true [26,31,61] [] 0 0 (by decide)),Z2743,Z2743⟩,⟨Z3579,(R (zp false [9,17,29] [] 0 0 (by decide)) u82 82),Z3579,Z3579⟩⟩,⟨⟨Z1166,(R (R (zp true [7,28,47] [] 0 0 (by decide)) u93 93) u112 112),Z1166,Z1166⟩,⟨Z1995,(R (zp true [19,22,28] [] 0 0 (by decide)) u93 93),Z1995,Z1995⟩,⟨(R Z2890 u88 88),(zp true [31,38,55] [] 0 0 (by decide)),(R Z2890 u88 88),(R Z2890 u88 88)⟩,⟨Z3794,(R (R (zp false [17,24,39] [] 0 0 (by decide)) u82 82) u89 89),Z3794,Z3794⟩⟩⟩⟩,⟨⟨⟨⟨bk1.1.2.1.1.2.1,(m.conC 1 (by decide)),(R (zp false [17,39,53] [] 0 0 (by decide)) u82 82),bk1.1.2.1.1.2.1⟩,⟨Z1211,(R (zp true [7,38,47] [] 0 0 (by decide)) u112 112),Z1211,Z1211⟩,⟨Z2049,(R (zp true [19,28,35] [] 0 0 (by decide)) u93 93),Z2049,Z2049⟩,⟨Z2970,(R (zp true [35,37,47] [] 0 0 (by decide)) u112 112),Z2970,Z2970⟩⟩,⟨⟨Z392,(R u81 (zp true [14,55] [16] 1 0 (by decide)) 81),(R (zp false [20,30,54] [] 0 0 (by decide)) u85 85),Z392⟩,⟨(R (R (R Z1407 u83 83) u89 89) u92 92),(zp true [11,25,37] [] 0 0 (by decide)),(R (R (R Z1407 u83 83) u89 89) u92 92),(R (R (R Z1407 u83 83) u89 89) u92 92)⟩,⟨bk107.1.2.2.2.1.1,(zp true [21,37,55] [] 0 0 (by decide)),bk107.1.2.2.2.1.1,bk107.1.2.2.2.1.1⟩,⟨Z3208,(R (zp false [17,29] [46] 0 1 (by decide)) u82 82),Z3208,Z3208⟩⟩,⟨⟨(R u16 (R u14 Z779 14) 16),(R (R u81 (zp true [28,41] [16] 1 0 (by decide)) 81) u93 93),(R (zp false [27,29,63] [] 0 0 (by decide)) u92 92),(R u16 (R u14 Z779 14) 16)⟩,⟨Z1577,(zp true [14,19,22] [] 0 0 (by decide)),Z1577,Z1577⟩,⟨(R u16 Z2455 16),(R (R (zp true [25,28,47] [] 0 0 (by decide)) u93 93) u112 112),(R u16 Z2455 16),(R u16 Z2455 16)⟩,⟨Z3433,(R (zp false [5,17,29] [] 0 0 (by decide)) u82 82),Z3433,Z3433⟩⟩,⟨⟨Z1057,(zp true [7,14,55] [] 0 0 (by decide)),Z1057,Z1057⟩,⟨Z1850,(R (zp true [14,28,62] [] 0 0 (by decide)) u93 93),Z1850,Z1850⟩,⟨Z2796,(zp true [26,61,62] [] 0 0 (by decide)),Z2796,Z2796⟩,⟨Z3639,(R (zp false [9,24,29] [] 0 0 (by decide)) u89 89),Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u67 67),(R (R u81 (zp true [47] [16,32] 1 0 (by decide)) 81) u112 112),(R (R (zp false [18,23,63] [] 0 0 (by decide)) u83 83) u88 88),(R (R Z190 u66 66) u67 67)⟩,⟨Z1255,(zp true [11,14,26] [] 0 0 (by decide)),Z1255,Z1255⟩,⟨Z2069,(zp true [19,35,55] [] 0 0 (by decide)),Z2069,Z2069⟩,⟨bk107.2.2.2.2.1.2,(R (zp true [37,38,47] [] 0 0 (by decide)) u112 112),bk107.2.2.2.2.1.2,bk107.2.2.2.2.1.2⟩⟩,⟨⟨(R u14 Z478 14),(R u81 (zp true [19,61] [16] 1 0 (by decide)) 81),(R (R (zp false [23,27,30] [] 0 0 (by decide)) u88 88) u92 92),(R u14 Z478 14)⟩,⟨Z1425,(zp true [11,26,62] [] 0 0 (by decide)),Z1425,Z1425⟩,⟨bk43.2.1.1.2.2.2,(zp true [22,25,31] [] 0 0 (by decide)),bk43.2.1.1.2.2.2,bk43.2.1.1.2.2.2⟩,⟨Z3261,(R (zp false [20,63] [40] 1 0 (by decide)) u85 85),Z3261,Z3261⟩⟩,⟨⟨(R u16 Z795 16),(R u81 (zp true [35,59] [16] 1 0 (by decide)) 81),(zp false [29,53,63] [] 0 0 (by decide)),(R u16 Z795 16)⟩,⟨Z1605,(zp true [14,21,35] [] 0 0 (by decide)),Z1605,Z1605⟩,⟨bk49.2.1.1.1.1,(R (zp true [25,37,47] [] 0 0 (by decide)) u112 112),bk49.2.1.1.1.1,bk49.2.1.1.1.1⟩,⟨Z3496,(R (zp false [5,23,30] [] 0 0 (by decide)) u88 88),Z3496,Z3496⟩⟩,⟨⟨Z1109,(zp true [7,21,35] [] 0 0 (by decide)),Z1109,Z1109⟩,⟨Z1889,(zp true [14,35,62] [] 0 0 (by decide)),Z1889,Z1889⟩,⟨Z2846,(R (zp true [28,38,55] [] 0 0 (by decide)) u93 93),Z2846,Z2846⟩,⟨Z3684,(R (R (R (zp false [17,18,20] [] 0 0 (by decide)) u82 82) u83 83) u85 85),Z3684,Z3684⟩⟩⟩,⟨⟨⟨(R (R (R Z295 u66 66) u69 69) u78 78),(R u81 (zp true [7,59] [16] 1 0 (by decide)) 81),(R (zp false [18,30,51] [] 0 0 (by decide)) u83 83),(R (R (R Z295 u66 66) u69 69) u78 78)⟩,⟨Z1316,(zp true [11,19,61] [] 0 0 (by decide)),Z1316,Z1316⟩,⟨(R u45 bk43.1.2.1.1.2.1 45),(zp true [19,59,62] [] 0 0 (by decide)),(R u45 bk43.1.2.1.1.2.1 45),(R u45 bk43.1.2.1.1.2.1 45)⟩,⟨Z3080,(R (zp true [41,47,55] [] 0 0 (by decide)) u112 112),Z3080,Z3080⟩⟩,⟨⟨(R u16 Z576 16),(R (R u81 (zp true [22,28] [16] 1 0 (by decide)) 81) u93 93),(R (zp false [23,30,57] [] 0 0 (by decide)) u88 88),(R u16 Z576 16)⟩,⟨Z1490,(zp true [11,31,59] [] 0 0 (by decide)),Z1490,Z1490⟩,⟨bk109.1.2.2.2.1,(zp true [22,31,41] [] 0 0 (by decide)),bk109.1.2.2.2.1,bk109.1.2.2.2.1⟩,⟨Z3277,(R (zp false [3,9,20] [] 0 0 (by decide)) u85 85),Z3277,Z3277⟩⟩,⟨⟨Z989,(R u81 (zp true [55,59] [16] 1 0 (by decide)) 81),Z989,Z989⟩,⟨(R u16 Z1637 16),(zp true [14,22,62] [] 0 0 (by decide)),(R u16 Z1637 16),(R u16 Z1637 16)⟩,⟨(R (R Z2676 u114 114) u115 115),(R (zp true [26,28,35] [] 0 0 (by decide)) u93 93),(R (R Z2676 u114 114) u115 115),(R (R Z2676 u114 114) u115 115)⟩,⟨Z3545,(R (zp false [6,20,29] [] 0 0 (by decide)) u85 85),Z3545,Z3545⟩⟩,⟨⟨Z1150,(zp true [7,25,61] [] 0 0 (by decide)),Z1150,Z1150⟩,⟨Z1967,(R (zp true [14,47,55] [] 0 0 (by decide)) u112 112),Z1967,Z1967⟩,⟨Z2867,(zp true [31,35,55] [] 0 0 (by decide)),Z2867,Z2867⟩,⟨Z3741,(R (R (zp false [17,20,63] [] 0 0 (by decide)) u82 82) u85 85),Z3741,Z3741⟩⟩⟩,⟨⟨⟨(R (R Z349 u67 67) u69 69),(R u81 (zp true [11,59] [16] 1 0 (by decide)) 81),(R (R (zp false [20,24,53] [] 0 0 (by decide)) u85 85) u89 89),(R (R Z349 u67 67) u69 69)⟩,⟨(R (R (R Z1355 u82 82) u89 89) u92 92),(zp true [11,22,26] [] 0 0 (by decide)),(R (R (R Z1355 u82 82) u89 89) u92 92),(R (R (R Z1355 u82 82) u89 89) u92 92)⟩,⟨bk43.1.2.2.2.2.2,(zp true [21,26,37] [] 0 0 (by decide)),bk43.1.2.2.2.2.2,bk43.1.2.2.2.2.2⟩,⟨Z3158,(zp true [55,59,61] [] 0 0 (by decide)),Z3158,Z3158⟩⟩,⟨⟨bk45.1.1.1.2.2.1,(R u81 (zp true [25,38] [16] 1 0 (by decide)) 81),(R (zp false [24,29,39] [] 0 0 (by decide)) u89 89),bk45.1.1.1.2.2.1⟩,⟨(R u14 Z1536 14),(zp true [11,38,59] [] 0 0 (by decide)),(R u14 Z1536 14),(R u14 Z1536 14)⟩,⟨bk45.2.1.2.2.2.1,(R (zp true [22,47,55] [] 0 0 (by decide)) u112 112),bk45.2.1.2.2.2.1,bk45.2.1.2.2.2.1⟩,⟨Z3305,(R (R (zp false [3,23,27] [] 0 0 (by decide)) u88 88) u92 92),Z3305,Z3305⟩⟩,⟨⟨Z1005,(R (zp true [7,11,47] [] 0 0 (by decide)) u112 112),Z1005,Z1005⟩,⟨Z1731,(zp true [14,26,38] [] 0 0 (by decide)),Z1731,Z1731⟩,⟨Z2750,(zp true [26,35,62] [] 0 0 (by decide)),Z2750,Z2750⟩,⟨Z3589,(R (zp false [9,17,63] [] 0 0 (by decide)) u82 82),Z3589,Z3589⟩⟩,⟨⟨Z1172,(R (zp true [7,28,62] [] 0 0 (by decide)) u93 93),Z1172,Z1172⟩,⟨Z2009,(zp true [19,22,55] [] 0 0 (by decide)),Z2009,Z2009⟩,⟨Z2916,(R (zp true [31,41,47] [] 0 0 (by decide)) u112 112),Z2916,Z2916⟩,⟨Z3811,(R (R (zp false [17,27,29] [] 0 0 (by decide)) u82 82) u92 92),Z3811,Z3811⟩⟩⟩⟩,⟨⟨⟨⟨Z141,(zb 61 2 (by decide)),(R (zp false [17,57,63] [] 0 0 (by decide)) u82 82),Z141⟩,⟨Z1215,(R (zp true [7,47,61] [] 0 0 (by decide)) u112 112),Z1215,Z1215⟩,⟨Z2054,(R (zp true [19,28,62] [] 0 0 (by decide)) u93 93),Z2054,Z2054⟩,⟨Z2988,(zp true [35,38,55] [] 0 0 (by decide)),Z2988,Z2988⟩⟩,⟨⟨(R (R Z405 u80 80) u88 88),(R u81 (zp true [19,21] [16] 1 0 (by decide)) 81),(R (zp false [20,53,57] [] 0 0 (by decide)) u85 85),(R (R Z405 u80 80) u88 88)⟩,⟨(R (R Z1411 u83 83) u92 92),(zp true [11,25,55] [] 0 0 (by decide)),(R (R Z1411 u83 83) u92 92),(R (R Z1411 u83 83) u92 92)⟩,⟨bk107.1.2.1.2.2.2,(zp true [21,41,59] [] 0 0 (by decide)),bk107.1.2.1.2.2.2,bk107.1.2.1.2.2.2⟩,⟨Z3232,(R (R (zp false [20,23] [46] 0 1 (by decide)) u85 85) u88 88),Z3232,Z3232⟩⟩,⟨⟨(R u16 Z783 16),(R (R u81 (zp true [28,61] [16] 1 0 (by decide)) 81) u93 93),(R (zp false [27,33,51] [] 0 0 (by decide)) u92 92),(R u16 Z783 16)⟩,⟨Z1583,(zp true [14,19,31] [] 0 0 (by decide)),Z1583,Z1583⟩,⟨bk49.1.1.2.1.2.1,(zp true [25,31,35] [] 0 0 (by decide)),bk49.1.1.2.1.2.1,bk49.1.1.2.1.2.1⟩,⟨Z3452,(R (zp false [5,17,63] [] 0 0 (by decide)) u82 82),Z3452,Z3452⟩⟩,⟨⟨Z1097,(zp true [7,19,22] [] 0 0 (by decide)),Z1097,Z1097⟩,⟨Z1859,(R (zp true [14,31,47] [] 0 0 (by decide)) u112 112),Z1859,Z1859⟩,⟨Z2804,(R (zp true [28,31,41] [] 0 0 (by decide)) u93 93),Z2804,Z2804⟩,⟨Z3656,(R (zp false [9,24,57] [] 0 0 (by decide)) u89 89),Z3656,Z3656⟩⟩⟩,⟨⟨⟨bk1.2.2.1.2.2.2,(R u81 (zp true [7,21] [16] 1 0 (by decide)) 81),(R (R (zp false [18,27,29] [] 0 0 (by decide)) u83 83) u92 92),bk1.2.2.1.2.2.2⟩,⟨(R Z1276 u17 17),(zp true [11,14,37] [] 0 0 (by decide)),(R Z1276 u17 17),(R Z1276 u17 17)⟩,⟨Z2081,(R (zp true [19,41,47] [] 0 0 (by decide)) u112 112),Z2081,Z2081⟩,⟨Z3052,(R (zp true [37,47,61] [] 0 0 (by decide)) u112 112),Z3052,Z3052⟩⟩,⟨⟨(R (R (R Z510 u66 66) u73 73) u78 78),(R u81 (zp true [21,26] [16] 1 0 (by decide)) 81),(R (R (zp false [23,27,54] [] 0 0 (by decide)) u88 88) u92 92),(R (R (R Z510 u66 66) u73 73) u78 78)⟩,⟨Z1429,(R (zp true [11,28,38] [] 0 0 (by decide)) u93 93),Z1429,Z1429⟩,⟨bk107.2.1.2.2.1.1,(zp true [22,26,31] [] 0 0 (by decide)),bk107.2.1.2.2.1.1,bk107.2.1.2.2.1.1⟩,⟨Z3265,(R (zp false [23,29] [40] 1 0 (by decide)) u88 88),Z3265,Z3265⟩⟩,⟨⟨(R Z904 u17 17),(R (R u81 (zp true [41,47] [16] 1 0 (by decide)) 81) u112 112),(zp false [30,39,63] [] 0 0 (by decide)),(R Z904 u17 17)⟩,⟨Z1615,(zp true [14,21,59] [] 0 0 (by decide)),Z1615,Z1615⟩,⟨Z2639,(zp true [25,41,62] [] 0 0 (by decide)),Z2639,Z2639⟩,⟨Z3506,(R (zp false [5,24,63] [] 0 0 (by decide)) u89 89),Z3506,Z3506⟩⟩,⟨⟨Z1113,(zp true [7,21,59] [] 0 0 (by decide)),Z1113,Z1113⟩,⟨bk109.1.1.2.1.1,(zp true [14,37,61] [] 0 0 (by decide)),bk109.1.1.2.1.1,bk109.1.1.2.1.1⟩,⟨Z2854,(R (R (zp true [28,47,61] [] 0 0 (by decide)) u93 93) u112 112),Z2854,Z2854⟩,⟨Z3712,(R (R (zp false [17,18,39] [] 0 0 (by decide)) u82 82) u83 83),Z3712,Z3712⟩⟩⟩,⟨⟨⟨Z300,(zp true [11,14] [32] 0 0 (by decide)),(R (R (R (zp false [20,23,24] [] 0 0 (by decide)) u85 85) u88 88) u89 89),Z300⟩,⟨Z1321,(zp true [11,21,26] [] 0 0 (by decide)),Z1321,Z1321⟩,⟨Z2155,(R (zp true [21,22,47] [] 0 0 (by decide)) u112 112),Z2155,Z2155⟩,⟨(R Z3101 u92 92),(zp true [41,55,59] [] 0 0 (by decide)),(R Z3101 u92 92),(R Z3101 u92 92)⟩⟩,⟨⟨Z589,(R u81 (zp true [22,38] [16] 1 0 (by decide)) 81),(R (zp false [23,51,53] [] 0 0 (by decide)) u88 88),Z589⟩,⟨(R u14 Z1522 14),(zp true [11,35,55] [] 0 0 (by decide)),(R u14 Z1522 14),(R u14 Z1522 14)⟩,⟨bk109.1.2.1.2.2.2,(zp true [22,31,61] [] 0 0 (by decide)),bk109.1.2.1.2.2.2,bk109.1.2.1.2.2.2⟩,⟨Z3281,(R (zp false [3,17,29] [] 0 0 (by decide)) u82 82),Z3281,Z3281⟩⟩,⟨⟨Z993,(R u81 (zp true [59,62] [16] 1 0 (by decide)) 81),Z993,Z993⟩,⟨(R u16 Z1644 16),(zp true [14,25,37] [] 0 0 (by decide)),(R u16 Z1644 16),(R u16 Z1644 16)⟩,⟨bk49.2.2.1.1.1,(R (zp true [26,28,62] [] 0 0 (by decide)) u93 93),bk49.2.2.1.1.1,bk49.2.2.1.1.1⟩,⟨Z3553,(R (zp false [6,23,29] [] 0 0 (by decide)) u88 88),Z3553,Z3553⟩⟩,⟨⟨Z1154,(zp true [7,26,35] [] 0 0 (by decide)),Z1154,Z1154⟩,⟨Z1985,(zp true [14,55,59] [] 0 0 (by decide)),Z1985,Z1985⟩,⟨Z2872,(zp true [31,37,38] [] 0 0 (by decide)),Z2872,Z2872⟩,⟨Z3760,(R (R (zp false [17,23,30] [] 0 0 (by decide)) u82 82) u88 88),Z3760,Z3760⟩⟩⟩,⟨⟨⟨(R u16 Z355 16),(R u81 (zp true [14,21] [16] 1 0 (by decide)) 81),(R (R (zp false [20,27,39] [] 0 0 (by decide)) u85 85) u92 92),(R u16 Z355 16)⟩,⟨Z1360,(zp true [11,22,37] [] 0 0 (by decide)),Z1360,Z1360⟩,⟨bk43.1.2.2.1.2.1,(zp true [21,26,59] [] 0 0 (by decide)),bk43.1.2.2.1.2.1,bk43.1.2.2.1.2.1⟩,⟨Z3181,(R (zp false [20] [40,46] 1 0 (by decide)) u85 85),Z3181,Z3181⟩⟩,⟨⟨(R u16 (R u14 Z685 14) 16),(R u81 (zp true [25,61] [16] 1 0 (by decide)) 81),(R (zp false [24,30,53] [] 0 0 (by decide)) u89 89),(R u16 (R u14 Z685 14) 16)⟩,⟨Z1556,(zp true [11,41,59] [] 0 0 (by decide)),Z1556,Z1556⟩,⟨(R u45 (R u14 Z2339 14) 45),(zp true [22,55,59] [] 0 0 (by decide)),(R u45 (R u14 Z2339 14) 45),(R u45 (R u14 Z2339 14) 45)⟩,⟨(R Z3315 u112 112),(R (zp false [3,27,29] [] 0 0 (by decide)) u92 92),(R Z3315 u112 112),(R Z3315 u112 112)⟩⟩,⟨⟨Z1009,(zp true [7,11,62] [] 0 0 (by decide)),Z1009,Z1009⟩,⟨Z1768,(zp true [14,26,59] [] 0 0 (by decide)),Z1768,Z1768⟩,⟨Z2774,(R (zp true [26,38,47] [] 0 0 (by decide)) u112 112),Z2774,Z2774⟩,⟨Z3595,(R (R (zp false [9,20,27] [] 0 0 (by decide)) u85 85) u92 92),Z3595,Z3595⟩⟩,⟨⟨(R (R (R Z1196 u83 83) u85 85) u88 88),(zp true [7,31,55] [] 0 0 (by decide)),(R (R (R Z1196 u83 83) u85 85) u88 88),(R (R (R Z1196 u83 83) u85 85) u88 88)⟩,⟨Z2020,(zp true [19,25,31] [] 0 0 (by decide)),Z2020,Z2020⟩,⟨Z2950,(zp true [31,41,62] [] 0 0 (by decide)),Z2950,Z2950⟩,⟨Z3829,(R (R (zp false [17,27,53] [] 0 0 (by decide)) u82 82) u92 92),Z3829,Z3829⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.2.1.2.2,(zb 59 0 (by decide)),(R (zp false [17,29,51] [] 0 0 (by decide)) u82 82),bk1.1.1.2.1.2.2⟩,⟨Z1204,(R (zp true [7,35,47] [] 0 0 (by decide)) u112 112),Z1204,Z1204⟩,⟨Z2034,(zp true [19,25,61] [] 0 0 (by decide)),Z2034,Z2034⟩,⟨Z2959,(zp true [31,55,59] [] 0 0 (by decide)),Z2959,Z2959⟩⟩,⟨⟨(R u16 Z368 16),(R u81 (zp true [14,31] [16] 1 0 (by decide)) 81),(R (zp false [20,29,39] [] 0 0 (by decide)) u85 85),(R u16 Z368 16)⟩,⟨Z1368,(zp true [11,22,59] [] 0 0 (by decide)),Z1368,Z1368⟩,⟨bk43.1.2.1.2.2.2,(R (zp true [21,28,55] [] 0 0 (by decide)) u93 93),bk43.1.2.1.2.2.2,bk43.1.2.1.2.2.2⟩,⟨Z3195,(R (zp false [9,20] [40] 1 0 (by decide)) u85 85),Z3195,Z3195⟩⟩,⟨⟨Z767,(R (R u81 (zp true [26,47] [16] 1 0 (by decide)) 81) u112 112),(R (zp false [24,54,63] [] 0 0 (by decide)) u89 89),Z767⟩,⟨(R (R Z1568 u78 78) u93 93),(R (zp true [11,47,62] [] 0 0 (by decide)) u112 112),(R (R Z1568 u78 78) u93 93),(R (R Z1568 u78 78) u93 93)⟩,⟨(R u45 bk43.2.2.1.1.2.2 45),(zp true [22,61,62] [] 0 0 (by decide)),(R u45 bk43.2.2.1.1.2.2 45),(R u45 bk43.2.2.1.1.2.2 45)⟩,⟨Z3327,(zp false [3,29,54] [] 0 0 (by decide)),Z3327,Z3327⟩⟩,⟨⟨(R (R (R (R Z1037 u82 82) u83 83) u88 88) u92 92),(zp true [7,14,26] [] 0 0 (by decide)),(R (R (R (R Z1037 u82 82) u83 83) u88 88) u92 92),(R (R (R (R Z1037 u82 82) u83 83) u88 88) u92 92)⟩,⟨Z1784,(R (zp true [14,28,37] [] 0 0 (by decide)) u93 93),Z1784,Z1784⟩,⟨(R (R Z2782 u114 114) u117 117),(R (zp true [26,47,55] [] 0 0 (by decide)) u112 112),(R (R Z2782 u114 114) u117 117),(R (R Z2782 u114 114) u117 117)⟩,⟨Z3616,(R (R (zp false [9,23,24] [] 0 0 (by decide)) u88 88) u89 89),Z3616,Z3616⟩⟩⟩,⟨⟨⟨Z164,(m.conC 6 (by decide)),(R (R (zp false [18,20,63] [] 0 0 (by decide)) u83 83) u85 85),Z164⟩,⟨Z1220,(zp true [7,59,61] [] 0 0 (by decide)),Z1220,Z1220⟩,⟨Z2061,(zp true [19,31,55] [] 0 0 (by decide)),Z2061,Z2061⟩,⟨(R (R Z2997 u114 114) u121 121),(zp true [35,41,62] [] 0 0 (by decide)),(R (R Z2997 u114 114) u121 121),(R (R Z2997 u114 114) u121 121)⟩⟩,⟨⟨(R u14 Z465 14),(R u81 (zp true [19,31] [16] 1 0 (by decide)) 81),(R (R (zp false [23,24,30] [] 0 0 (by decide)) u88 88) u89 89),(R u14 Z465 14)⟩,⟨Z1418,(zp true [11,26,31] [] 0 0 (by decide)),Z1418,Z1418⟩,⟨bk43.2.1.2.1.2.2,(R (zp true [21,47,62] [] 0 0 (by decide)) u112 112),bk43.2.1.2.1.2.2,bk43.2.1.2.1.2.2⟩,⟨Z3239,(R (zp false [20,30] [40] 1 0 (by decide)) u85 85),Z3239,Z3239⟩⟩,⟨⟨(R u16 (R u14 Z788 14) 16),(R u81 (zp true [31,41] [16] 1 0 (by decide)) 81),(zp false [29,30,57] [] 0 0 (by decide)),(R u16 (R u14 Z788 14) 16)⟩,⟨Z1588,(zp true [14,19,59] [] 0 0 (by decide)),Z1588,Z1588⟩,⟨bk49.1.2.2.1.2.2,(zp true [25,31,59] [] 0 0 (by decide)),bk49.1.2.2.1.2.2,bk49.1.2.2.1.2.2⟩,⟨Z3463,(R (zp false [5,20,29] [] 0 0 (by decide)) u85 85),Z3463,Z3463⟩⟩,⟨⟨Z1102,(zp true [7,19,35] [] 0 0 (by decide)),Z1102,Z1102⟩,⟨Z1879,(zp true [14,35,37] [] 0 0 (by decide)),Z1879,Z1879⟩,⟨Z2833,(R (zp true [28,31,62] [] 0 0 (by decide)) u93 93),Z2833,Z2833⟩,⟨Z3672,(R (zp false [9,27,63] [] 0 0 (by decide)) u92 92),Z3672,Z3672⟩⟩⟩,⟨⟨⟨(R u14 Z258 14),(R u81 (zp true [7,31] [16] 1 0 (by decide)) 81),(R (R (zp false [18,27,57] [] 0 0 (by decide)) u83 83) u92 92),(R u14 Z258 14)⟩,⟨Z1309,(zp true [11,14,59] [] 0 0 (by decide)),Z1309,Z1309⟩,⟨Z2091,(R (zp true [19,47,59] [] 0 0 (by decide)) u112 112),Z2091,Z2091⟩,⟨Z3068,(zp true [38,41,59] [] 0 0 (by decide)),Z3068,Z3068⟩⟩,⟨⟨bk43.1.1.1.2.2.1,(R (R u81 (zp true [21,47] [16] 1 0 (by decide)) 81) u112 112),(R (zp false [23,29,39] [] 0 0 (by decide)) u88 88),bk43.1.1.1.2.2.1⟩,⟨Z1439,(R (zp true [11,28,62] [] 0 0 (by decide)) u93 93),Z1439,Z1439⟩,⟨bk45.2.1.1.1.1,(zp true [22,26,59] [] 0 0 (by decide)),bk45.2.1.1.1.1,bk45.2.1.1.1.1⟩,⟨Z3270,(R (zp false [27,29] [40] 1 0 (by decide)) u92 92),Z3270,Z3270⟩⟩,⟨⟨Z941,(R u81 (zp true [41,62] [16] 1 0 (by decide)) 81),Z941,Z941⟩,⟨(R Z1622 u93 93),(zp true [14,22,35] [] 0 0 (by decide)),(R Z1622 u93 93),(R Z1622 u93 93)⟩,⟨Z2650,(zp true [25,55,59] [] 0 0 (by decide)),Z2650,Z2650⟩,⟨Z3524,(zp false [5,30,53] [] 0 0 (by decide)),Z3524,Z3524⟩⟩,⟨⟨(R (R (R Z1142 u82 82) u85 85) u88 88),(R (zp true [7,22,47] [] 0 0 (by decide)) u112 112),(R (R (R Z1142 u82 82) u85 85) u88 88),(R (R (R Z1142 u82 82) u85 85) u88 88)⟩,⟨Z1950,(zp true [14,38,59] [] 0 0 (by decide)),Z1950,Z1950⟩,⟨Z2859,(R (zp true [28,59,61] [] 0 0 (by decide)) u93 93),Z2859,Z2859⟩,⟨Z3719,(R (R (R (zp false [17,20,27] [] 0 0 (by decide)) u82 82) u85 85) u92 92),Z3719,Z3719⟩⟩⟩,⟨⟨⟨Z323,(R u81 (zp true [11,26] [16] 1 0 (by decide)) 81),(R (R (zp false [20,23,51] [] 0 0 (by decide)) u85 85) u88 88),Z323⟩,⟨Z1326,(zp true [11,21,41] [] 0 0 (by decide)),Z1326,Z1326⟩,⟨Z2201,(zp true [21,25,37] [] 0 0 (by decide)),Z2201,Z2201⟩,⟨bk45.2.2.2.2.1.1,(zp true [41,61,62] [] 0 0 (by decide)),bk45.2.2.2.2.1.1,bk45.2.2.2.2.1.1⟩⟩,⟨⟨(R (R Z614 u80 80) u92 92),(R u81 (zp true [22,59] [16] 1 0 (by decide)) 81),(R (R (zp false [24,27,30] [] 0 0 (by decide)) u89 89) u92 92),(R (R Z614 u80 80) u92 92)⟩,⟨(R u14 Z1527 14),(R (zp true [11,37,47] [] 0 0 (by decide)) u112 112),(R u14 Z1527 14),(R u14 Z1527 14)⟩,⟨bk109.2.1.2.1.1,(R (zp true [22,38,47] [] 0 0 (by decide)) u112 112),bk109.2.1.2.1.1,bk109.2.1.2.1.1⟩,⟨Z3292,(R (zp false [3,18,29] [] 0 0 (by decide)) u83 83),Z3292,Z3292⟩⟩,⟨⟨Z998,(zp true [7,11,25] [] 0 0 (by decide)),Z998,Z998⟩,⟨(R (R Z1673 u88 88) u92 92),(zp true [14,25,59] [] 0 0 (by decide)),(R (R Z1673 u88 88) u92 92),(R (R Z1673 u88 88) u92 92)⟩,⟨bk49.2.1.2.2.1,(R (zp true [26,31,47] [] 0 0 (by decide)) u112 112),bk49.2.1.2.2.1,bk49.2.1.2.2.1⟩,⟨Z3574,(R (R (zp false [9,17,23] [] 0 0 (by decide)) u82 82) u88 88),Z3574,Z3574⟩⟩,⟨⟨Z1161,(zp true [7,26,61] [] 0 0 (by decide)),Z1161,Z1161⟩,⟨Z1992,(zp true [14,61,62] [] 0 0 (by decide)),Z1992,Z1992⟩,⟨Z2883,(zp true [31,37,62] [] 0 0 (by decide)),Z2883,Z2883⟩,⟨Z3769,(R (R (zp false [17,23,63] [] 0 0 (by decide)) u82 82) u88 88),Z3769,Z3769⟩⟩⟩⟩,⟨⟨⟨⟨bk1.1.2.1.2.2.2,(zb 59 3 (by decide)),(R (zp false [17,29,63] [] 0 0 (by decide)) u82 82),bk1.1.2.1.2.2.2⟩,⟨Z1208,(R (zp true [7,37,47] [] 0 0 (by decide)) u112 112),Z1208,Z1208⟩,⟨Z2046,(R (zp true [19,26,47] [] 0 0 (by decide)) u112 112),Z2046,Z2046⟩,⟨Z2963,(zp true [31,59,62] [] 0 0 (by decide)),Z2963,Z2963⟩⟩,⟨⟨Z380,(R u81 (zp true [14,41] [16] 1 0 (by decide)) 81),(R (zp false [20,29,57] [] 0 0 (by decide)) u85 85),Z380⟩,⟨Z1384,(R (zp true [11,25,28] [] 0 0 (by decide)) u93 93),Z1384,Z1384⟩,⟨bk107.1.2.2.2.2.1,(zp true [21,35,55] [] 0 0 (by decide)),bk107.1.2.2.2.2.1,bk107.1.2.2.2.2.1⟩,⟨Z3205,(R (R (zp false [17,20] [46] 0 1 (by decide)) u82 82) u85 85),Z3205,Z3205⟩⟩,⟨⟨(R Z775 u80 80),(R (R u81 (zp true [28,31] [16] 1 0 (by decide)) 81) u93 93),(R (zp false [27,29,53] [] 0 0 (by decide)) u92 92),(R Z775 u80 80)⟩,⟨Z1573,(zp true [11,59,61] [] 0 0 (by decide)),Z1573,Z1573⟩,⟨(R u109 bk107.2.2.1.2.1.1 109),(zp true [25,26,59] [] 0 0 (by decide)),(R u109 bk107.2.2.1.2.1.1 109),(R u109 bk107.2.2.1.2.1.1 109)⟩,⟨Z3388,(R (R (zp false [5,17,23] [] 0 0 (by decide)) u82 82) u88 88),Z3388,Z3388⟩⟩,⟨⟨(R (R (R Z1041 u82 82) u88 88) u92 92),(zp true [7,14,37] [] 0 0 (by decide)),(R (R (R Z1041 u82 82) u88 88) u92 92),(R (R (R Z1041 u82 82) u88 88) u92 92)⟩,⟨(R (R (R Z1833 u67 67) u97 97) u115 115),(R (zp true [14,28,55] [] 0 0 (by decide)) u93 93),(R (R (R Z1833 u67 67) u97 97) u115 115),(R (R (R Z1833 u67 67) u97 97) u115 115)⟩,⟨Z2787,(zp true [26,55,62] [] 0 0 (by decide)),Z2787,Z2787⟩,⟨Z3632,(R (zp false [9,23,57] [] 0 0 (by decide)) u88 88),Z3632,Z3632⟩⟩⟩,⟨⟨⟨Z186,(zb 62 4 (by decide)),(R (R (zp false [18,23,30] [] 0 0 (by decide)) u83 83) u88 88),Z186⟩,⟨Z1224,(zp true [11,14,21] [] 0 0 (by decide)),Z1224,Z1224⟩,⟨Z2066,(zp true [19,35,38] [] 0 0 (by decide)),Z2066,Z2066⟩,⟨bk43.2.2.2.1.2.1,(R (zp true [35,47,62] [] 0 0 (by decide)) u112 112),bk43.2.2.2.1.2.1,bk43.2.2.2.1.2.1⟩⟩,⟨⟨Z475,(R (R u81 (zp true [19,47] [16] 1 0 (by decide)) 81) u112 112),(R (R (zp false [23,24,57] [] 0 0 (by decide)) u88 88) u89 89),Z475⟩,⟨Z1422,(R (zp true [11,26,47] [] 0 0 (by decide)) u112 112),Z1422,Z1422⟩,⟨bk43.2.1.2.2.2.1,(zp true [21,61,62] [] 0 0 (by decide)),bk43.2.1.2.2.2.1,bk43.2.1.2.2.2.1⟩,⟨Z3255,(R (zp false [20,53] [40] 1 0 (by decide)) u85 85),Z3255,Z3255⟩⟩,⟨⟨(R u16 (R u14 Z792 14) 16),(R u81 (zp true [31,61] [16] 1 0 (by decide)) 81),(zp false [29,39,54] [] 0 0 (by decide)),(R u16 (R u14 Z792 14) 16)⟩,⟨Z1592,(zp true [14,21,25] [] 0 0 (by decide)),Z1592,Z1592⟩,⟨bk49.2.1.1.2.2.2,(R (zp true [25,35,47] [] 0 0 (by decide)) u112 112),bk49.2.1.1.2.2.2,bk49.2.1.1.2.2.2⟩,⟨Z3491,(R (R (zp false [5,23,24] [] 0 0 (by decide)) u88 88) u89 89),Z3491,Z3491⟩⟩,⟨⟨Z1106,(zp true [7,19,61] [] 0 0 (by decide)),Z1106,Z1106⟩,⟨Z1886,(zp true [14,35,55] [] 0 0 (by decide)),Z1886,Z1886⟩,⟨(R Z2838 u115 115),(R (zp true [28,35,62] [] 0 0 (by decide)) u93 93),(R Z2838 u115 115),(R Z2838 u115 115)⟩,⟨Z3680,(zp false [9,30,57] [] 0 0 (by decide)),Z3680,Z3680⟩⟩⟩,⟨⟨⟨Z270,(R (R u81 (zp true [7,47] [16] 1 0 (by decide)) 81) u112 112),(R (zp false [18,29,51] [] 0 0 (by decide)) u83 83),Z270⟩,⟨Z1313,(zp true [11,19,25] [] 0 0 (by decide)),Z1313,Z1313⟩,⟨(R Z2100 u112 112),(zp true [19,55,61] [] 0 0 (by decide)),(R Z2100 u112 112),(R Z2100 u112 112)⟩,⟨Z3076,(R (zp true [38,47,59] [] 0 0 (by decide)) u112 112),Z3076,Z3076⟩⟩,⟨⟨bk107.1.1.1.2.2.1,(R u81 (zp true [21,62] [16] 1 0 (by decide)) 81),(R (zp false [23,29,57] [] 0 0 (by decide)) u88 88),bk107.1.1.1.2.2.1⟩,⟨Z1487,(zp true [11,31,41] [] 0 0 (by decide)),Z1487,Z1487⟩,⟨(R u45 Z2312 45),(zp true [22,31,35] [] 0 0 (by decide)),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3274,(zp false [39,53] [40] 0 0 (by decide)),Z3274,Z3274⟩⟩,⟨⟨(R Z958 u17 17),(R (zp true [47,59] [32] 0 0 (by decide)) u112 112),(R Z958 u17 17),(R Z958 u17 17)⟩,⟨(R u16 Z1631 16),(zp true [14,22,55] [] 0 0 (by decide)),(R u16 Z1631 16),(R u16 Z1631 16)⟩,⟨Z2673,(zp true [25,59,62] [] 0 0 (by decide)),Z2673,Z2673⟩,⟨Z3533,(R (zp false [6,17,29] [] 0 0 (by decide)) u82 82),Z3533,Z3533⟩⟩,⟨⟨(R (R Z1147 u82 82) u88 88),(R (zp true [7,25,28] [] 0 0 (by decide)) u93 93),(R (R Z1147 u82 82) u88 88),(R (R Z1147 u82 82) u88 88)⟩,⟨Z1961,(zp true [14,41,59] [] 0 0 (by decide)),Z1961,Z1961⟩,⟨Z2864,(zp true [31,35,38] [] 0 0 (by decide)),Z2864,Z2864⟩,⟨Z3735,(R (R (zp false [17,20,51] [] 0 0 (by decide)) u82 82) u85 85),Z3735,Z3735⟩⟩⟩,⟨⟨⟨Z346,(R u81 (zp true [11,41] [16] 1 0 (by decide)) 81),(R (R (R (zp false [20,24,27] [] 0 0 (by decide)) u85 85) u89 89) u92 92),Z346⟩,⟨Z1332,(zp true [11,21,61] [] 0 0 (by decide)),Z1332,Z1332⟩,⟨Z2205,(zp true [21,25,59] [] 0 0 (by decide)),Z2205,Z2205⟩,⟨bk45.2.2.1.2.2.2,(R (zp true [47,59,61] [] 0 0 (by decide)) u112 112),bk45.2.2.1.2.2.2,bk45.2.2.1.2.2.2⟩⟩,⟨⟨Z618,(R (R u81 (zp true [25,28] [16] 1 0 (by decide)) 81) u93 93),(R (R (zp false [24,27,57] [] 0 0 (by decide)) u89 89) u92 92),Z618⟩,⟨Z1532,(zp true [11,37,62] [] 0 0 (by decide)),Z1532,Z1532⟩,⟨bk45.2.2.1.1.2.2,(zp true [22,41,59] [] 0 0 (by decide)),bk45.2.2.1.1.2.2,bk45.2.2.1.1.2.2⟩,⟨Z3299,(R (R (zp false [3,20,27] [] 0 0 (by decide)) u85 85) u92 92),Z3299,Z3299⟩⟩,⟨⟨Z1002,(zp true [7,11,35] [] 0 0 (by decide)),Z1002,Z1002⟩,⟨(R (R (R Z1677 u80 80) u88 88) u92 92),(zp true [14,26,31] [] 0 0 (by decide)),(R (R (R Z1677 u80 80) u88 88) u92 92),(R (R (R Z1677 u80 80) u88 88) u92 92)⟩,⟨Z2745,(zp true [26,31,62] [] 0 0 (by decide)),Z2745,Z2745⟩,⟨Z3581,(R (zp false [9,17,39] [] 0 0 (by decide)) u82 82),Z3581,Z3581⟩⟩,⟨⟨Z1167,(R (zp true [7,28,55] [] 0 0 (by decide)) u93 93),Z1167,Z1167⟩,⟨Z1996,(zp true [19,22,31] [] 0 0 (by decide)),Z1996,Z1996⟩,⟨(R Z2891 u88 88),(zp true [31,38,59] [] 0 0 (by decide)),(R Z2891 u88 88),(R Z2891 u88 88)⟩,⟨Z3799,(R (R (zp false [17,24,53] [] 0 0 (by decide)) u82 82) u89 89),Z3799,Z3799⟩⟩⟩⟩,⟨⟨⟨⟨bk1.2.1.2.1.1,(zb 61 0 (by decide)),(R (zp false [17,51,63] [] 0 0 (by decide)) u82 82),bk1.2.1.2.1.1⟩,⟨Z1212,(zp true [7,38,61] [] 0 0 (by decide)),Z1212,Z1212⟩,⟨Z2050,(R (R (zp true [19,28,47] [] 0 0 (by decide)) u93 93) u112 112),Z2050,Z2050⟩,⟨Z2971,(zp true [35,37,55] [] 0 0 (by decide)),Z2971,Z2971⟩⟩,⟨⟨(R (R Z400 u80 80) u88 88),(R u81 (zp true [14,59] [16] 1 0 (by decide)) 81),(R (zp false [20,30,63] [] 0 0 (by decide)) u85 85),(R (R Z400 u80 80) u88 88)⟩,⟨(R (R (R Z1408 u83 83) u89 89) u92 92),(zp true [11,25,38] [] 0 0 (by decide)),(R (R (R Z1408 u83 83) u89 89) u92 92),(R (R (R Z1408 u83 83) u89 89) u92 92)⟩,⟨bk107.1.2.2.1.2.1,(R (zp true [21,38,47] [] 0 0 (by decide)) u112 112),bk107.1.2.2.1.2.1,bk107.1.2.2.1.2.1⟩,⟨Z3209,(R (R (zp false [18,20] [40] 1 0 (by decide)) u83 83) u85 85),Z3209,Z3209⟩⟩,⟨⟨(R u16 (R u14 Z780 14) 16),(R (R (R u81 (zp true [28,47] [16] 1 0 (by decide)) 81) u93 93) u112 112),(R (zp false [27,30,51] [] 0 0 (by decide)) u92 92),(R u16 (R u14 Z780 14) 16)⟩,⟨Z1579,(zp true [14,19,25] [] 0 0 (by decide)),Z1579,Z1579⟩,⟨Z2456,(R (zp true [25,28,55] [] 0 0 (by decide)) u93 93),Z2456,Z2456⟩,⟨Z3434,(R (zp false [5,17,30] [] 0 0 (by decide)) u82 82),Z3434,Z3434⟩⟩,⟨⟨(R Z1065 u17 17),(zp true [7,14,59] [] 0 0 (by decide)),(R Z1065 u17 17),(R Z1065 u17 17)⟩,⟨Z1853,(zp true [14,31,35] [] 0 0 (by decide)),Z1853,Z1853⟩,⟨Z2797,(R (zp true [28,31,35] [] 0 0 (by decide)) u93 93),Z2797,Z2797⟩,⟨Z3652,(R (zp false [9,24,30] [] 0 0 (by decide)) u89 89),Z3652,Z3652⟩⟩⟩,⟨⟨⟨(R (R Z191 u66 66) u67 67),(R u81 (zp true [7,11] [16] 1 0 (by decide)) 81),(R (R (R (zp false [18,24,27] [] 0 0 (by decide)) u83 83) u89 89) u92 92),(R (R Z191 u66 66) u67 67)⟩,⟨Z1258,(R (zp true [11,14,28] [] 0 0 (by decide)) u93 93),Z1258,Z1258⟩,⟨Z2076,(zp true [19,35,62] [] 0 0 (by decide)),Z2076,Z2076⟩,⟨bk107.2.2.2.1.2.1,(zp true [37,38,55] [] 0 0 (by decide)),bk107.2.2.2.1.2.1,bk107.2.2.2.1.2.1⟩⟩,⟨⟨Z501,(R u81 (zp true [19,62] [16] 1 0 (by decide)) 81),(R (R (zp false [23,27,39] [] 0 0 (by decide)) u88 88) u92 92),Z501⟩,⟨Z1426,(R (zp true [11,28,31] [] 0 0 (by decide)) u93 93),Z1426,Z1426⟩,⟨bk43.2.1.1.2.2.1,(zp true [22,25,41] [] 0 0 (by decide)),bk43.2.1.1.2.2.1,bk43.2.1.1.2.2.1⟩,⟨Z3262,(R (R (zp false [23,24] [40] 0 0 (by decide)) u88 88) u89 89),Z3262,Z3262⟩⟩,⟨⟨(R u16 Z796 16),(R u81 (zp true [37,41] [16] 1 0 (by decide)) 81),(zp false [29,54,63] [] 0 0 (by decide)),(R u16 Z796 16)⟩,⟨Z1606,(zp true [14,21,41] [] 0 0 (by decide)),Z1606,Z1606⟩,⟨Z2628,(R (zp true [25,38,47] [] 0 0 (by decide)) u112 112),Z2628,Z2628⟩,⟨Z3498,(R (zp false [5,23,53] [] 0 0 (by decide)) u88 88),Z3498,Z3498⟩⟩,⟨⟨Z1110,(zp true [7,21,37] [] 0 0 (by decide)),Z1110,Z1110⟩,⟨Z1890,(R (zp true [14,37,47] [] 0 0 (by decide)) u112 112),Z1890,Z1890⟩,⟨Z2847,(R (R (zp true [28,41,47] [] 0 0 (by decide)) u93 93) u112 112),Z2847,Z2847⟩,⟨Z3707,(R (R (R (zp false [17,18,23] [] 0 0 (by decide)) u82 82) u83 83) u88 88),Z3707,Z3707⟩⟩⟩,⟨⟨⟨(R (R Z296 u66 66) u69 69),(R u81 (zp true [7,61] [16] 1 0 (by decide)) 81),(R (zp false [18,30,54] [] 0 0 (by decide)) u83 83),(R (R Z296 u66 66) u69 69)⟩,⟨Z1317,(zp true [11,19,62] [] 0 0 (by decide)),Z1317,Z1317⟩,⟨(R u45 bk43.1.2.1.2.1.1 45),(zp true [19,61,62] [] 0 0 (by decide)),(R u45 bk43.1.2.1.2.1.1 45),(R u45 bk43.1.2.1.2.1.1 45)⟩,⟨Z3089,(R (zp true [41,47,59] [] 0 0 (by decide)) u112 112),Z3089,Z3089⟩⟩,⟨⟨(R u16 Z577 16),(R u81 (zp true [22,31] [16] 1 0 (by decide)) 81),(R (zp false [23,30,63] [] 0 0 (by decide)) u88 88),(R u16 Z577 16)⟩,⟨Z1491,(zp true [11,31,61] [] 0 0 (by decide)),Z1491,Z1491⟩,⟨bk109.2.1.1.1.1,(R (zp true [22,31,47] [] 0 0 (by decide)) u112 112),bk109.2.1.1.1.1,bk109.2.1.1.1.1⟩,⟨Z3278,(R (R (zp false [3,17,18] [] 0 0 (by decide)) u82 82) u83 83),Z3278,Z3278⟩⟩,⟨⟨Z990,(R u81 (zp true [55,61] [16] 1 0 (by decide)) 81),Z990,Z990⟩,⟨(R u16 Z1639 16),(zp true [14,25,26] [] 0 0 (by decide)),(R u16 Z1639 16),(R u16 Z1639 16)⟩,⟨(R (R Z2677 u114 114) u115 115),(R (R (zp true [26,28,47] [] 0 0 (by decide)) u93 93) u112 112),(R (R Z2677 u114 114) u115 115),(R (R Z2677 u114 114) u115 115)⟩,⟨Z3546,(R (zp false [6,20,30] [] 0 0 (by decide)) u85 85),Z3546,Z3546⟩⟩,⟨⟨Z1151,(zp true [7,25,62] [] 0 0 (by decide)),Z1151,Z1151⟩,⟨Z1969,(R (zp true [14,47,59] [] 0 0 (by decide)) u112 112),Z1969,Z1969⟩,⟨Z2868,(zp true [31,35,59] [] 0 0 (by decide)),Z2868,Z2868⟩,⟨Z3756,(R (R (R (zp false [17,23,24] [] 0 0 (by decide)) u82 82) u88 88) u89 89),Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R Z350 u69 69),(R u81 (zp true [11,61] [16] 1 0 (by decide)) 81),(R (R (zp false [20,24,63] [] 0 0 (by decide)) u85 85) u89 89),(R Z350 u69 69)⟩,⟨(R (R Z1356 u89 89) u92 92),(R (zp true [11,22,28] [] 0 0 (by decide)) u93 93),(R (R Z1356 u89 89) u92 92),(R (R Z1356 u89 89) u92 92)⟩,⟨bk43.1.2.2.2.1.2,(zp true [21,26,41] [] 0 0 (by decide)),bk43.1.2.2.2.1.2,bk43.1.2.2.2.1.2⟩,⟨Z3169,(zp true [55,59,62] [] 0 0 (by decide)),Z3169,Z3169⟩⟩,⟨⟨(R (R (R (R Z665 u69 69) u73 73) u78 78) u93 93),(R (R u81 (zp true [25,47] [16] 1 0 (by decide)) 81) u112 112),(R (zp false [24,29,54] [] 0 0 (by decide)) u89 89),(R (R (R (R Z665 u69 69) u73 73) u78 78) u93 93)⟩,⟨Z1537,(zp true [11,38,61] [] 0 0 (by decide)),Z1537,Z1537⟩,⟨(R u45 (R u14 Z2336 14) 45),(R (zp true [22,47,59] [] 0 0 (by decide)) u112 112),(R u45 (R u14 Z2336 14) 45),(R u45 (R u14 Z2336 14) 45)⟩,⟨Z3308,(R (zp false [3,23,29] [] 0 0 (by decide)) u88 88),Z3308,Z3308⟩⟩,⟨⟨Z1006,(zp true [7,11,55] [] 0 0 (by decide)),Z1006,Z1006⟩,⟨Z1742,(zp true [14,26,41] [] 0 0 (by decide)),Z1742,Z1742⟩,⟨Z2754,(zp true [26,37,38] [] 0 0 (by decide)),Z2754,Z2754⟩,⟨Z3591,(R (R (zp false [9,18,24] [] 0 0 (by decide)) u83 83) u89 89),Z3591,Z3591⟩⟩,⟨⟨Z1173,(zp true [7,31,35] [] 0 0 (by decide)),Z1173,Z1173⟩,⟨Z2012,(zp true [19,22,61] [] 0 0 (by decide)),Z2012,Z2012⟩,⟨Z2946,(zp true [31,41,55] [] 0 0 (by decide)),Z2946,Z2946⟩,⟨Z3823,(R (R (zp false [17,27,30] [] 0 0 (by decide)) u82 82) u92 92),Z3823,Z3823⟩⟩⟩⟩,⟨⟨⟨⟨Z157,(zb 61 3 (by decide)),(R (R (R (zp false [18,20,23] [] 0 0 (by decide)) u83 83) u85 85) u88 88),Z157⟩,⟨Z1216,(R (zp true [7,47,62] [] 0 0 (by decide)) u112 112),Z1216,Z1216⟩,⟨Z2055,(zp true [19,31,35] [] 0 0 (by decide)),Z2055,Z2055⟩,⟨Z2991,(R (zp true [35,41,47] [] 0 0 (by decide)) u112 112),Z2991,Z2991⟩⟩,⟨⟨bk1.2.2.2.1.2.1,(R u81 (zp true [19,22] [16] 1 0 (by decide)) 81),(R (zp false [20,53,63] [] 0 0 (by decide)) u85 85),bk1.2.2.2.1.2.1⟩,⟨Z1414,(zp true [11,25,59] [] 0 0 (by decide)),Z1414,Z1414⟩,⟨bk107.1.2.1.2.2.1,(zp true [21,41,62] [] 0 0 (by decide)),bk107.1.2.1.2.2.1,bk107.1.2.1.2.2.1⟩,⟨Z3234,(R (R (zp false [20,24] [40] 1 0 (by decide)) u85 85) u89 89),Z3234,Z3234⟩⟩,⟨⟨(R u16 Z784 16),(R (R u81 (zp true [28,62] [16] 1 0 (by decide)) 81) u93 93),(R (zp false [27,51,63] [] 0 0 (by decide)) u92 92),(R u16 Z784 16)⟩,⟨Z1584,(zp true [14,19,35] [] 0 0 (by decide)),Z1584,Z1584⟩,⟨bk49.1.1.2.1.2.2,(zp true [25,31,37] [] 0 0 (by decide)),bk49.1.1.2.1.2.2,bk49.1.1.2.1.2.2⟩,⟨Z3454,(R (R (zp false [5,18,23] [] 0 0 (by decide)) u83 83) u88 88),Z3454,Z3454⟩⟩,⟨⟨Z1098,(zp true [7,19,25] [] 0 0 (by decide)),Z1098,Z1098⟩,⟨Z1862,(zp true [14,31,55] [] 0 0 (by decide)),Z1862,Z1862⟩,⟨Z2807,(R (R (zp true [28,31,47] [] 0 0 (by decide)) u93 93) u112 112),Z2807,Z2807⟩,⟨Z3661,(R (zp false [9,24,63] [] 0 0 (by decide)) u89 89),Z3661,Z3661⟩⟩⟩,⟨⟨⟨bk1.2.2.2.1.1,(R u81 (zp true [7,22] [16] 1 0 (by decide)) 81),(R (R (zp false [18,27,30] [] 0 0 (by decide)) u83 83) u92 92),bk1.2.2.2.1.1⟩,⟨(R Z1278 u17 17),(zp true [11,14,38] [] 0 0 (by decide)),(R Z1278 u17 17),(R Z1278 u17 17)⟩,⟨Z2082,(zp true [19,41,55] [] 0 0 (by decide)),Z2082,Z2082⟩,⟨Z3056,(R (zp true [37,47,62] [] 0 0 (by decide)) u112 112),Z3056,Z3056⟩⟩,⟨⟨(R (R Z511 u66 66) u78 78),(R (R u81 (zp true [21,28] [16] 1 0 (by decide)) 81) u93 93),(R (R (zp false [23,27,57] [] 0 0 (by decide)) u88 88) u92 92),(R (R Z511 u66 66) u78 78)⟩,⟨Z1431,(R (R (zp true [11,28,47] [] 0 0 (by decide)) u93 93) u112 112),Z1431,Z1431⟩,⟨bk107.2.1.2.1.1,(zp true [22,26,37] [] 0 0 (by decide)),bk107.2.1.2.1.1,bk107.2.1.2.1.1⟩,⟨Z3266,(R (zp false [23,29] [46] 0 1 (by decide)) u88 88),Z3266,Z3266⟩⟩,⟨⟨(R Z905 u17 17),(R (zp true [41,47] [32] 0 0 (by decide)) u112 112),(zp false [30,53,57] [] 0 0 (by decide)),(R Z905 u17 17)⟩,⟨Z1617,(zp true [14,21,62] [] 0 0 (by decide)),Z1617,Z1617⟩,⟨Z2645,(R (zp true [25,47,55] [] 0 0 (by decide)) u112 112),Z2645,Z2645⟩,⟨Z3510,(R (zp false [5,27,29] [] 0 0 (by decide)) u92 92),Z3510,Z3510⟩⟩,⟨⟨Z1114,(zp true [7,21,62] [] 0 0 (by decide)),Z1114,Z1114⟩,⟨Z1943,(zp true [14,37,62] [] 0 0 (by decide)),Z1943,Z1943⟩,⟨Z2855,(R (R (zp true [28,47,62] [] 0 0 (by decide)) u93 93) u112 112),Z2855,Z2855⟩,⟨Z3713,(R (R (zp false [17,18,51] [] 0 0 (by decide)) u82 82) u83 83),Z3713,Z3713⟩⟩⟩,⟨⟨⟨Z307,(R u81 (zp true [11,19] [16] 1 0 (by decide)) 81),(R (R (R (zp false [20,23,27] [] 0 0 (by decide)) u85 85) u88 88) u92 92),Z307⟩,⟨Z1322,(R (zp true [11,21,28] [] 0 0 (by decide)) u93 93),Z1322,Z1322⟩,⟨Z2169,(zp true [21,22,55] [] 0 0 (by decide)),Z2169,Z2169⟩,⟨(R Z3102 u92 92),(zp true [41,55,61] [] 0 0 (by decide)),(R Z3102 u92 92),(R Z3102 u92 92)⟩⟩,⟨⟨Z593,(R u81 (zp true [22,41] [16] 1 0 (by decide)) 81),(R (zp false [23,51,63] [] 0 0 (by decide)) u88 88),Z593⟩,⟨Z1523,(zp true [11,35,59] [] 0 0 (by decide)),Z1523,Z1523⟩,⟨bk109.1.2.2.1.1,(zp true [22,31,62] [] 0 0 (by decide)),bk109.1.2.2.1.1,bk109.1.2.2.1.1⟩,⟨Z3282,(R (zp false [3,17,51] [] 0 0 (by decide)) u82 82),Z3282,Z3282⟩⟩,⟨⟨Z994,(R u81 (zp true [61,62] [16] 1 0 (by decide)) 81),Z994,Z994⟩,⟨(R u16 Z1645 16),(zp true [14,25,38] [] 0 0 (by decide)),(R u16 Z1645 16),(R u16 Z1645 16)⟩,⟨bk49.2.1.2.2.2.2,(zp true [26,31,35] [] 0 0 (by decide)),bk49.2.1.2.2.2.2,bk49.2.1.2.2.2.2⟩,⟨Z3564,(R (zp false [6,24,29] [] 0 0 (by decide)) u89 89),Z3564,Z3564⟩⟩,⟨⟨Z1155,(zp true [7,26,37] [] 0 0 (by decide)),Z1155,Z1155⟩,⟨Z1988,(zp true [14,55,61] [] 0 0 (by decide)),Z1988,Z1988⟩,⟨Z2874,(R (zp true [31,37,47] [] 0 0 (by decide)) u112 112),Z2874,Z2874⟩,⟨Z3761,(R (R (zp false [17,23,39] [] 0 0 (by decide)) u82 82) u88 88),Z3761,Z3761⟩⟩⟩,⟨⟨⟨(R u16 Z362 16),(R u81 (zp true [14,22] [16] 1 0 (by decide)) 81),(R (R (zp false [20,27,51] [] 0 0 (by decide)) u85 85) u92 92),(R u16 Z362 16)⟩,⟨Z1361,(zp true [11,22,38] [] 0 0 (by decide)),Z1361,Z1361⟩,⟨bk43.1.2.2.1.2.2,(zp true [21,26,62] [] 0 0 (by decide)),bk43.1.2.2.1.2.2,bk43.1.2.2.1.2.2⟩,⟨Z3182,(R (zp false [3,20] [40] 1 0 (by decide)) u85 85),Z3182,Z3182⟩⟩,⟨⟨(R u14 Z696 14),(R u81 (zp true [25,62] [16] 1 0 (by decide)) 81),(R (zp false [24,30,54] [] 0 0 (by decide)) u89 89),(R u14 Z696 14)⟩,⟨Z1558,(zp true [11,41,61] [] 0 0 (by decide)),Z1558,Z1558⟩,⟨bk109.2.1.2.2.1,(zp true [22,55,61] [] 0 0 (by decide)),bk109.2.1.2.2.1,bk109.2.1.2.2.1⟩,⟨(R Z3316 u112 112),(R (zp false [3,27,30] [] 0 0 (by decide)) u92 92),(R Z3316 u112 112),(R Z3316 u112 112)⟩⟩,⟨⟨Z1010,(zp true [7,14,19] [] 0 0 (by decide)),Z1010,Z1010⟩,⟨(R (R Z1779 u66 66) u97 97),(zp true [14,26,61] [] 0 0 (by decide)),(R (R Z1779 u66 66) u97 97),(R (R Z1779 u66 66) u97 97)⟩,⟨Z2775,(R (zp true [26,41,47] [] 0 0 (by decide)) u112 112),Z2775,Z2775⟩,⟨Z3596,(R (zp false [9,20,29] [] 0 0 (by decide)) u85 85),Z3596,Z3596⟩⟩,⟨⟨(R (R (R Z1197 u83 83) u85 85) u88 88),(zp true [7,31,59] [] 0 0 (by decide)),(R (R (R Z1197 u83 83) u85 85) u88 88),(R (R (R Z1197 u83 83) u85 85) u88 88)⟩,⟨Z2021,(zp true [19,25,35] [] 0 0 (by decide)),Z2021,Z2021⟩,⟨Z2952,(R (zp true [31,47,55] [] 0 0 (by decide)) u112 112),Z2952,Z2952⟩,⟨Z3830,(R (R (zp false [17,27,57] [] 0 0 (by decide)) u82 82) u92 92),Z3830,Z3830⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u17 17),(zb 59 1 (by decide)),(R (zp false [17,29,53] [] 0 0 (by decide)) u82 82),(R (R u1 Z18 1) u17 17)⟩,⟨Z1205,(zp true [7,35,55] [] 0 0 (by decide)),Z1205,Z1205⟩,⟨Z2041,(zp true [19,25,62] [] 0 0 (by decide)),Z2041,Z2041⟩,⟨Z2960,(zp true [31,55,61] [] 0 0 (by decide)),Z2960,Z2960⟩⟩,⟨⟨(R u16 Z370 16),(R u81 (zp true [14,35] [16] 1 0 (by decide)) 81),(R (zp false [20,29,51] [] 0 0 (by decide)) u85 85),(R u16 Z370 16)⟩,⟨Z1381,(zp true [11,22,61] [] 0 0 (by decide)),Z1381,Z1381⟩,⟨bk43.1.2.1.2.2.1,(R (zp true [21,28,59] [] 0 0 (by decide)) u93 93),bk43.1.2.1.2.2.1,bk43.1.2.1.2.2.1⟩,⟨Z3197,(R (zp false [9,24] [40] 1 0 (by decide)) u89 89),Z3197,Z3197⟩⟩,⟨⟨(R Z772 u80 80),(R u81 (zp true [26,55] [16] 1 0 (by decide)) 81),(R (zp false [24,57,63] [] 0 0 (by decide)) u89 89),(R Z772 u80 80)⟩,⟨(R (R Z1569 u78 78) u93 93),(zp true [11,55,59] [] 0 0 (by decide)),(R (R Z1569 u78 78) u93 93),(R (R Z1569 u78 78) u93 93)⟩,⟨(R u45 bk43.2.2.1.2.1.1 45),(R (zp true [25,26,28] [] 0 0 (by decide)) u93 93),(R u45 bk43.2.2.1.2.1.1 45),(R u45 bk43.2.2.1.2.1.1 45)⟩,⟨Z3328,(zp false [3,29,63] [] 0 0 (by decide)),Z3328,Z3328⟩⟩,⟨⟨(R (R (R Z1038 u82 82) u83 83) u88 88),(R (zp true [7,14,28] [] 0 0 (by decide)) u93 93),(R (R (R Z1038 u82 82) u83 83) u88 88),(R (R (R Z1038 u82 82) u83 83) u88 88)⟩,⟨bk43.1.1.2.1.2.2,(R (zp true [14,28,38] [] 0 0 (by decide)) u93 93),bk43.1.1.2.1.2.2,bk43.1.1.2.1.2.2⟩,⟨(R (R Z2783 u114 114) u117 117),(R (zp true [26,47,59] [] 0 0 (by decide)) u112 112),(R (R Z2783 u114 114) u117 117),(R (R Z2783 u114 114) u117 117)⟩,⟨Z3617,(R (R (zp false [9,23,27] [] 0 0 (by decide)) u88 88) u92 92),Z3617,Z3617⟩⟩⟩,⟨⟨⟨Z165,(zb 62 1 (by decide)),(R (R (R (zp false [18,23,24] [] 0 0 (by decide)) u83 83) u88 88) u89 89),Z165⟩,⟨Z1221,(zp true [7,59,62] [] 0 0 (by decide)),Z1221,Z1221⟩,⟨Z2063,(zp true [19,31,59] [] 0 0 (by decide)),Z2063,Z2063⟩,⟨(R Z2998 u114 114),(R (zp true [35,47,55] [] 0 0 (by decide)) u112 112),(R Z2998 u114 114),(R Z2998 u114 114)⟩⟩,⟨⟨(R u14 Z466 14),(R u81 (zp true [19,35] [16] 1 0 (by decide)) 81),(R (R (zp false [23,24,39] [] 0 0 (by decide)) u88 88) u89 89),(R u14 Z466 14)⟩,⟨Z1419,(zp true [11,26,35] [] 0 0 (by decide)),Z1419,Z1419⟩,⟨bk43.2.1.2.1.2.1,(zp true [21,55,59] [] 0 0 (by decide)),bk43.2.1.2.1.2.1,bk43.2.1.2.1.2.1⟩,⟨Z3241,(R (zp false [20,33] [40] 1 0 (by decide)) u85 85),Z3241,Z3241⟩⟩,⟨⟨(R u16 (R u14 Z789 14) 16),(R (R u81 (zp true [31,47] [16] 1 0 (by decide)) 81) u112 112),(zp false [29,30,63] [] 0 0 (by decide)),(R u16 (R u14 Z789 14) 16)⟩,⟨Z1589,(zp true [14,19,61] [] 0 0 (by decide)),Z1589,Z1589⟩,⟨bk49.1.2.2.1.2.1,(zp true [25,31,61] [] 0 0 (by decide)),bk49.1.2.2.1.2.1,bk49.1.2.2.1.2.1⟩,⟨Z3465,(R (zp false [5,20,30] [] 0 0 (by decide)) u85 85),Z3465,Z3465⟩⟩,⟨⟨Z1103,(R (zp true [7,19,47] [] 0 0 (by decide)) u112 112),Z1103,Z1103⟩,⟨Z1882,(zp true [14,35,38] [] 0 0 (by decide)),Z1882,Z1882⟩,⟨(R (R Z2834 u115 115) u117 117),(R (zp true [28,35,38] [] 0 0 (by decide)) u93 93),(R (R Z2834 u115 115) u117 117),(R (R Z2834 u115 115) u117 117)⟩,⟨Z3674,(zp false [9,29,39] [] 0 0 (by decide)),Z3674,Z3674⟩⟩⟩,⟨⟨⟨(R u14 Z261 14),(R u81 (zp true [7,37] [16] 1 0 (by decide)) 81),(R (R (zp false [18,27,63] [] 0 0 (by decide)) u83 83) u92 92),(R u14 Z261 14)⟩,⟨Z1310,(zp true [11,14,61] [] 0 0 (by decide)),Z1310,Z1310⟩,⟨Z2094,(R (zp true [19,47,61] [] 0 0 (by decide)) u112 112),Z2094,Z2094⟩,⟨Z3073,(zp true [38,41,61] [] 0 0 (by decide)),Z3073,Z3073⟩⟩,⟨⟨bk43.1.1.1.2.2.2,(R u81 (zp true [21,55] [16] 1 0 (by decide)) 81),(R (zp false [23,29,51] [] 0 0 (by decide)) u88 88),bk43.1.1.1.2.2.2⟩,⟨Z1471,(zp true [11,31,35] [] 0 0 (by decide)),Z1471,Z1471⟩,⟨bk45.1.2.2.1.2.2,(R (zp true [22,28,38] [] 0 0 (by decide)) u93 93),bk45.1.2.2.1.2.2,bk45.1.2.2.1.2.2⟩,⟨Z3271,(R (zp false [27,63] [40] 0 0 (by decide)) u92 92),Z3271,Z3271⟩⟩,⟨⟨Z953,(R (R u81 (zp true [47,55] [16] 1 0 (by decide)) 81) u112 112),Z953,Z953⟩,⟨(R Z1624 u93 93),(zp true [14,22,38] [] 0 0 (by decide)),(R Z1624 u93 93),(R Z1624 u93 93)⟩,⟨Z2651,(zp true [25,55,61] [] 0 0 (by decide)),Z2651,Z2651⟩,⟨Z3525,(zp false [5,51,63] [] 0 0 (by decide)),Z3525,Z3525⟩⟩,⟨⟨(R (R (R Z1143 u82 82) u85 85) u88 88),(zp true [7,22,55] [] 0 0 (by decide)),(R (R (R Z1143 u82 82) u85 85) u88 88),(R (R (R Z1143 u82 82) u85 85) u88 88)⟩,⟨Z1953,(zp true [14,38,62] [] 0 0 (by decide)),Z1953,Z1953⟩,⟨Z2860,(R (zp true [28,59,62] [] 0 0 (by decide)) u93 93),Z2860,Z2860⟩,⟨Z3721,(R (R (zp false [17,20,29] [] 0 0 (by decide)) u82 82) u85 85),Z3721,Z3721⟩⟩⟩,⟨⟨⟨Z334,(R (R u81 (zp true [11,28] [16] 1 0 (by decide)) 81) u93 93),(R (R (zp false [20,23,53] [] 0 0 (by decide)) u85 85) u88 88),Z334⟩,⟨Z1327,(R (zp true [11,21,47] [] 0 0 (by decide)) u112 112),Z1327,Z1327⟩,⟨Z2202,(zp true [21,25,41] [] 0 0 (by decide)),Z2202,Z2202⟩,⟨bk45.2.2.2.1.2.1,(R (zp true [47,55,59] [] 0 0 (by decide)) u112 112),bk45.2.2.2.1.2.1,bk45.2.2.2.1.2.1⟩⟩,⟨⟨(R Z615 u92 92),(R u81 (zp true [22,61] [16] 1 0 (by decide)) 81),(R (R (zp false [24,27,39] [] 0 0 (by decide)) u89 89) u92 92),(R Z615 u92 92)⟩,⟨Z1528,(zp true [11,37,55] [] 0 0 (by decide)),Z1528,Z1528⟩,⟨(R u109 Z2328 109),(zp true [22,38,61] [] 0 0 (by decide)),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3294,(R (zp false [3,18,30] [] 0 0 (by decide)) u83 83),Z3294,Z3294⟩⟩,⟨⟨Z999,(zp true [7,11,26] [] 0 0 (by decide)),Z999,Z999⟩,⟨(R (R Z1674 u80 80) u92 92),(zp true [14,25,61] [] 0 0 (by decide)),(R (R Z1674 u80 80) u92 92),(R (R Z1674 u80 80) u92 92)⟩,⟨Z2734,(zp true [26,31,55] [] 0 0 (by decide)),Z2734,Z2734⟩,⟨Z3575,(R (R (zp false [9,17,24] [] 0 0 (by decide)) u82 82) u89 89),Z3575,Z3575⟩⟩,⟨⟨Z1163,(zp true [7,26,62] [] 0 0 (by decide)),Z1163,Z1163⟩,⟨Z1993,(zp true [19,21,59] [] 0 0 (by decide)),Z1993,Z1993⟩,⟨(R Z2888 u88 88),(zp true [31,38,41] [] 0 0 (by decide)),(R Z2888 u88 88),(R Z2888 u88 88)⟩,⟨Z3773,(R (R (R (zp false [17,24,27] [] 0 0 (by decide)) u82 82) u89 89) u92 92),Z3773,Z3773⟩⟩⟩⟩,⟨⟨⟨⟨bk1.1.2.2.1.1,(zb 59 4 (by decide)),(R (zp false [17,30,53] [] 0 0 (by decide)) u82 82),bk1.1.2.2.1.1⟩,⟨Z1209,(zp true [7,37,55] [] 0 0 (by decide)),Z1209,Z1209⟩,⟨Z2047,(zp true [19,26,62] [] 0 0 (by decide)),Z2047,Z2047⟩,⟨Z2965,(zp true [31,61,62] [] 0 0 (by decide)),Z2965,Z2965⟩⟩,⟨⟨Z383,(R (R u81 (zp true [14,47] [16] 1 0 (by decide)) 81) u112 112),(R (zp false [20,29,63] [] 0 0 (by decide)) u85 85),Z383⟩,⟨Z1385,(zp true [11,25,31] [] 0 0 (by decide)),Z1385,Z1385⟩,⟨bk107.1.2.2.2.1.2,(zp true [21,35,59] [] 0 0 (by decide)),bk107.1.2.2.2.1.2,bk107.1.2.2.2.1.2⟩,⟨Z3206,(R (R (zp false [17,23] [46] 0 1 (by decide)) u82 82) u88 88),Z3206,Z3206⟩⟩,⟨⟨Z776,(R (R u81 (zp true [28,37] [16] 1 0 (by decide)) 81) u93 93),(R (zp false [27,29,54] [] 0 0 (by decide)) u92 92),Z776⟩,⟨Z1574,(zp true [11,59,62] [] 0 0 (by decide)),Z1574,Z1574⟩,⟨(R u109 bk107.2.2.1.1.2.1 109),(zp true [25,26,62] [] 0 0 (by decide)),(R u109 bk107.2.2.1.1.2.1 109),(R u109 bk107.2.2.1.1.2.1 109)⟩,⟨Z3405,(R (R (zp false [5,17,24] [] 0 0 (by decide)) u82 82) u89 89),Z3405,Z3405⟩⟩,⟨⟨Z1044,(zp true [7,14,38] [] 0 0 (by decide)),Z1044,Z1044⟩,⟨Z1837,(R (zp true [14,28,59] [] 0 0 (by decide)) u93 93),Z1837,Z1837⟩,⟨Z2794,(zp true [26,59,61] [] 0 0 (by decide)),Z2794,Z2794⟩,⟨Z3633,(R (zp false [9,23,63] [] 0 0 (by decide)) u88 88),Z3633,Z3633⟩⟩⟩,⟨⟨⟨Z187,(zb 62 5 (by decide)),(R (R (zp false [18,23,39] [] 0 0 (by decide)) u83 83) u88 88),Z187⟩,⟨Z1226,(zp true [11,14,22] [] 0 0 (by decide)),Z1226,Z1226⟩,⟨Z2067,(zp true [19,35,41] [] 0 0 (by decide)),Z2067,Z2067⟩,⟨bk43.2.2.2.2.2.2,(zp true [35,55,59] [] 0 0 (by decide)),bk43.2.2.2.2.2.2,bk43.2.2.2.2.2.2⟩⟩,⟨⟨(R u14 Z476 14),(R u81 (zp true [19,55] [16] 1 0 (by decide)) 81),(R (R (zp false [23,24,63] [] 0 0 (by decide)) u88 88) u89 89),(R u14 Z476 14)⟩,⟨Z1423,(zp true [11,26,59] [] 0 0 (by decide)),Z1423,Z1423⟩,⟨bk43.2.1.2.2.2.2,(zp true [22,25,26] [] 0 0 (by decide)),bk43.2.1.2.2.2.2,bk43.2.1.2.2.2.2⟩,⟨Z3258,(R (zp false [20,54] [40] 1 0 (by decide)) u85 85),Z3258,Z3258⟩⟩,⟨⟨(R u16 (R u14 Z793 14) 16),(R u81 (zp true [31,62] [16] 1 0 (by decide)) 81),(zp false [29,39,57] [] 0 0 (by decide)),(R u16 (R u14 Z793 14) 16)⟩,⟨Z1603,(zp true [14,21,26] [] 0 0 (by decide)),Z1603,Z1603⟩,⟨bk49.2.1.1.1.2.1,(zp true [25,35,55] [] 0 0 (by decide)),bk49.2.1.1.1.2.1,bk49.2.1.1.1.2.1⟩,⟨Z3493,(R (R (zp false [5,23,27] [] 0 0 (by decide)) u88 88) u92 92),Z3493,Z3493⟩⟩,⟨⟨Z1107,(zp true [7,19,62] [] 0 0 (by decide)),Z1107,Z1107⟩,⟨Z1887,(zp true [14,35,59] [] 0 0 (by decide)),Z1887,Z1887⟩,⟨(R (R Z2839 u115 115) u117 117),(R (R (zp true [28,37,47] [] 0 0 (by decide)) u93 93) u112 112),(R (R Z2839 u115 115) u117 117),(R (R Z2839 u115 115) u117 117)⟩,⟨Z3682,(zp false [9,33,63] [] 0 0 (by decide)),Z3682,Z3682⟩⟩⟩,⟨⟨⟨Z289,(R (zp true [7,47] [32] 0 0 (by decide)) u112 112),(R (zp false [18,29,54] [] 0 0 (by decide)) u83 83),Z289⟩,⟨Z1314,(R (zp true [11,19,28] [] 0 0 (by decide)) u93 93),Z1314,Z1314⟩,⟨(R Z2101 u112 112),(zp true [19,55,62] [] 0 0 (by decide)),(R Z2101 u112 112),(R Z2101 u112 112)⟩,⟨Z3077,(R (zp true [38,47,61] [] 0 0 (by decide)) u112 112),Z3077,Z3077⟩⟩,⟨⟨(R (R Z559 u67 67) u73 73),(R u81 (zp true [22,25] [16] 1 0 (by decide)) 81),(R (zp false [23,29,63] [] 0 0 (by decide)) u88 88),(R (R Z559 u67 67) u73 73)⟩,⟨Z1488,(R (zp true [11,31,47] [] 0 0 (by decide)) u112 112),Z1488,Z1488⟩,⟨bk109.1.2.2.2.2.2,(zp true [22,31,37] [] 0 0 (by decide)),bk109.1.2.2.2.2.2,bk109.1.2.2.2.2.2⟩,⟨Z3275,(zp false [39,63] [40] 0 0 (by decide)),Z3275,Z3275⟩⟩,⟨⟨(R Z959 u17 17),(R (R u81 (zp true [47,61] [16] 1 0 (by decide)) 81) u112 112),(R Z959 u17 17),(R Z959 u17 17)⟩,⟨(R u16 Z1633 16),(zp true [14,22,59] [] 0 0 (by decide)),(R u16 Z1633 16),(R u16 Z1633 16)⟩,⟨Z2674,(zp true [25,61,62] [] 0 0 (by decide)),Z2674,Z2674⟩,⟨Z3536,(R (R (zp false [6,18,27] [] 0 0 (by decide)) u83 83) u92 92),Z3536,Z3536⟩⟩,⟨⟨Z1148,(R (zp true [7,25,47] [] 0 0 (by decide)) u112 112),Z1148,Z1148⟩,⟨Z1962,(zp true [14,41,61] [] 0 0 (by decide)),Z1962,Z1962⟩,⟨Z2865,(zp true [31,35,41] [] 0 0 (by decide)),Z2865,Z2865⟩,⟨Z3737,(R (R (zp false [17,20,53] [] 0 0 (by decide)) u82 82) u85 85),Z3737,Z3737⟩⟩⟩,⟨⟨⟨(R (R Z347 u67 67) u69 69),(R (R u81 (zp true [11,47] [16] 1 0 (by decide)) 81) u112 112),(R (R (zp false [20,24,29] [] 0 0 (by decide)) u85 85) u89 89),(R (R Z347 u67 67) u69 69)⟩,⟨Z1352,(zp true [11,21,62] [] 0 0 (by decide)),Z1352,Z1352⟩,⟨Z2206,(zp true [21,25,62] [] 0 0 (by decide)),Z2206,Z2206⟩,⟨bk45.2.2.1.2.2.1,(R (zp true [47,59,62] [] 0 0 (by decide)) u112 112),bk45.2.2.1.2.2.1,bk45.2.2.1.2.2.1⟩⟩,⟨⟨(R u45 (R u14 Z622 14) 45),(R u81 (zp true [25,31] [16] 1 0 (by decide)) 81),(R (R (zp false [24,27,63] [] 0 0 (by decide)) u89 89) u92 92),(R u45 (R u14 Z622 14) 45)⟩,⟨(R u14 Z1533 14),(R (zp true [11,38,47] [] 0 0 (by decide)) u112 112),(R u14 Z1533 14),(R u14 Z1533 14)⟩,⟨(R u45 (R u14 Z2333 14) 45),(zp true [22,41,61] [] 0 0 (by decide)),(R u45 (R u14 Z2333 14) 45),(R u45 (R u14 Z2333 14) 45)⟩,⟨Z3301,(R (zp false [3,20,29] [] 0 0 (by decide)) u85 85),Z3301,Z3301⟩⟩,⟨⟨Z1003,(zp true [7,11,37] [] 0 0 (by decide)),Z1003,Z1003⟩,⟨(R u49 bk1.2.1.2.2.1.1 49),(zp true [14,26,35] [] 0 0 (by decide)),(R u49 bk1.2.1.2.2.1.1 49),(R u49 bk1.2.1.2.2.1.1 49)⟩,⟨Z2748,(zp true [26,35,37] [] 0 0 (by decide)),Z2748,Z2748⟩,⟨Z3582,(R (zp false [9,17,53] [] 0 0 (by decide)) u82 82),Z3582,Z3582⟩⟩,⟨⟨Z1169,(R (zp true [7,28,59] [] 0 0 (by decide)) u93 93),Z1169,Z1169⟩,⟨Z1999,(zp true [19,22,38] [] 0 0 (by decide)),Z1999,Z1999⟩,⟨(R Z2892 u88 88),(zp true [31,38,61] [] 0 0 (by decide)),(R Z2892 u88 88),(R Z2892 u88 88)⟩,⟨Z3800,(R (R (zp false [17,24,57] [] 0 0 (by decide)) u82 82) u89 89),Z3800,Z3800⟩⟩⟩⟩,⟨⟨⟨⟨bk1.2.1.1.2.1.2,(zb 61 1 (by decide)),(R (zp false [17,53,57] [] 0 0 (by decide)) u82 82),bk1.2.1.1.2.1.2⟩,⟨Z1213,(R (zp true [7,47,55] [] 0 0 (by decide)) u112 112),Z1213,Z1213⟩,⟨Z2051,(R (zp true [19,28,55] [] 0 0 (by decide)) u93 93),Z2051,Z2051⟩,⟨Z2984,(zp true [35,38,41] [] 0 0 (by decide)),Z2984,Z2984⟩⟩,⟨⟨(R (R Z403 u80 80) u88 88),(R u81 (zp true [14,61] [16] 1 0 (by decide)) 81),(R (zp false [20,39,53] [] 0 0 (by decide)) u85 85),(R (R Z403 u80 80) u88 88)⟩,⟨(R (R Z1409 u89 89) u92 92),(zp true [11,25,41] [] 0 0 (by decide)),(R (R Z1409 u89 89) u92 92),(R (R Z1409 u89 89) u92 92)⟩,⟨bk107.1.2.2.1.2.2,(zp true [21,38,55] [] 0 0 (by decide)),bk107.1.2.2.1.2.2,bk107.1.2.2.1.2.2⟩,⟨Z3210,(R (zp false [18,29] [40] 1 0 (by decide)) u83 83),Z3210,Z3210⟩⟩,⟨⟨(R u16 (R u14 Z781 14) 16),(R (R u81 (zp true [28,55] [16] 1 0 (by decide)) 81) u93 93),(R (zp false [27,30,53] [] 0 0 (by decide)) u92 92),(R u16 (R u14 Z781 14) 16)⟩,⟨Z1581,(zp true [14,19,26] [] 0 0 (by decide)),Z1581,Z1581⟩,⟨bk49.1.1.1.1.2.2,(R (zp true [25,28,61] [] 0 0 (by decide)) u93 93),bk49.1.1.1.1.2.2,bk49.1.1.1.1.2.2⟩,⟨Z3437,(R (zp false [5,17,53] [] 0 0 (by decide)) u82 82),Z3437,Z3437⟩⟩,⟨⟨Z1095,(zp true [7,14,61] [] 0 0 (by decide)),Z1095,Z1095⟩,⟨Z1856,(zp true [14,31,37] [] 0 0 (by decide)),Z1856,Z1856⟩,⟨Z2801,(R (zp true [28,31,37] [] 0 0 (by decide)) u93 93),Z2801,Z2801⟩,⟨Z3653,(R (zp false [9,24,39] [] 0 0 (by decide)) u89 89),Z3653,Z3653⟩⟩⟩,⟨⟨⟨(R Z192 u67 67),(R u81 (zp true [7,14] [16] 1 0 (by decide)) 81),(R (R (zp false [18,24,29] [] 0 0 (by decide)) u83 83) u89 89),(R Z192 u67 67)⟩,⟨Z1266,(zp true [11,14,31] [] 0 0 (by decide)),Z1266,Z1266⟩,⟨Z2078,(R (zp true [19,37,47] [] 0 0 (by decide)) u112 112),Z2078,Z2078⟩,⟨bk107.2.2.2.2.2.1,(R (zp true [37,47,55] [] 0 0 (by decide)) u112 112),bk107.2.2.2.2.2.1,bk107.2.2.2.2.2.1⟩⟩,⟨⟨(R (R (R Z506 u66 66) u73 73) u78 78),(R u81 (zp true [21,22] [16] 1 0 (by decide)) 81),(R (R (zp false [23,27,51] [] 0 0 (by decide)) u88 88) u92 92),(R (R (R Z506 u66 66) u73 73) u78 78)⟩,⟨Z1427,(R (zp true [11,28,35] [] 0 0 (by decide)) u93 93),Z1427,Z1427⟩,⟨bk43.2.2.1.1.1,(R (zp true [22,25,47] [] 0 0 (by decide)) u112 112),bk43.2.2.1.1.1,bk43.2.2.1.1.1⟩,⟨Z3263,(R (R (zp false [23,24] [46] 0 0 (by decide)) u88 88) u89 89),Z3263,Z3263⟩⟩,⟨⟨(R u16 Z797 16),(R (R u81 (zp true [37,47] [16] 1 0 (by decide)) 81) u112 112),(zp false [29,57,63] [] 0 0 (by decide)),(R u16 Z797 16)⟩,⟨Z1607,(R (zp true [14,21,47] [] 0 0 (by decide)) u112 112),Z1607,Z1607⟩,⟨Z2633,(R (zp true [25,41,47] [] 0 0 (by decide)) u112 112),Z2633,Z2633⟩,⟨Z3500,(R (zp false [5,23,63] [] 0 0 (by decide)) u88 88),Z3500,Z3500⟩⟩,⟨⟨Z1111,(R (zp true [7,21,47] [] 0 0 (by decide)) u112 112),Z1111,Z1111⟩,⟨bk45.1.1.2.2.1,(zp true [14,37,55] [] 0 0 (by decide)),bk45.1.1.2.2.1,bk45.1.1.2.2.1⟩,⟨Z2848,(R (R (zp true [28,47,55] [] 0 0 (by decide)) u93 93) u112 112),Z2848,Z2848⟩,⟨Z3708,(R (R (R (zp false [17,18,27] [] 0 0 (by decide)) u82 82) u83 83) u92 92),Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R (R Z297 u69 69) u78 78),(R u81 (zp true [7,62] [16] 1 0 (by decide)) 81),(R (zp false [18,39,63] [] 0 0 (by decide)) u83 83),(R (R Z297 u69 69) u78 78)⟩,⟨Z1318,(zp true [11,21,22] [] 0 0 (by decide)),Z1318,Z1318⟩,⟨(R u45 bk43.1.2.1.2.1.2 45),(R (zp true [21,22,28] [] 0 0 (by decide)) u93 93),(R u45 bk43.1.2.1.2.1.2 45),(R u45 bk43.1.2.1.2.1.2 45)⟩,⟨Z3092,(R (zp true [41,47,61] [] 0 0 (by decide)) u112 112),Z3092,Z3092⟩⟩,⟨⟨Z579,(R u81 (zp true [22,35] [16] 1 0 (by decide)) 81),(R (zp false [23,33,51] [] 0 0 (by decide)) u88 88),Z579⟩,⟨Z1519,(zp true [11,31,62] [] 0 0 (by decide)),Z1519,Z1519⟩,⟨bk109.1.2.2.1.2,(zp true [22,31,55] [] 0 0 (by decide)),bk109.1.2.2.1.2,bk109.1.2.2.1.2⟩,⟨Z3279,(R (R (zp false [3,17,23] [] 0 0 (by decide)) u82 82) u88 88),Z3279,Z3279⟩⟩,⟨⟨Z991,(R u81 (zp true [55,62] [16] 1 0 (by decide)) 81),Z991,Z991⟩,⟨(R u16 Z1641 16),(R (zp true [14,25,28] [] 0 0 (by decide)) u93 93),(R u16 Z1641 16),(R u16 Z1641 16)⟩,⟨(R (R Z2678 u114 114) u115 115),(R (zp true [26,28,59] [] 0 0 (by decide)) u93 93),(R (R Z2678 u114 114) u115 115),(R (R Z2678 u114 114) u115 115)⟩,⟨Z3547,(R (zp false [6,20,63] [] 0 0 (by decide)) u85 85),Z3547,Z3547⟩⟩,⟨⟨Z1152,(R (zp true [7,26,28] [] 0 0 (by decide)) u93 93),Z1152,Z1152⟩,⟨Z1979,(R (zp true [14,47,61] [] 0 0 (by decide)) u112 112),Z1979,Z1979⟩,⟨Z2869,(zp true [31,35,61] [] 0 0 (by decide)),Z2869,Z2869⟩,⟨Z3758,(R (R (R (zp false [17,23,27] [] 0 0 (by decide)) u82 82) u88 88) u92 92),Z3758,Z3758⟩⟩⟩,⟨⟨⟨(R (R Z352 u67 67) u69 69),(R u81 (zp true [11,62] [16] 1 0 (by decide)) 81),(R (R (zp false [20,27,29] [] 0 0 (by decide)) u85 85) u92 92),(R (R Z352 u67 67) u69 69)⟩,⟨(R (R (R Z1357 u82 82) u89 89) u92 92),(zp true [11,22,31] [] 0 0 (by decide)),(R (R (R Z1357 u82 82) u89 89) u92 92),(R (R (R Z1357 u82 82) u89 89) u92 92)⟩,⟨bk43.2.1.1.1.1,(R (zp true [21,26,47] [] 0 0 (by decide)) u112 112),bk43.2.1.1.1.1,bk43.2.1.1.1.1⟩,⟨Z3179,(zp true [55,61,62] [] 0 0 (by decide)),Z3179,Z3179⟩⟩,⟨⟨(R u16 (R u14 Z682 14) 16),(R u81 (zp true [25,55] [16] 1 0 (by decide)) 81),(R (zp false [24,29,57] [] 0 0 (by decide)) u89 89),(R u16 (R u14 Z682 14) 16)⟩,⟨(R u14 Z1538 14),(zp true [11,38,62] [] 0 0 (by decide)),(R u14 Z1538 14),(R u14 Z1538 14)⟩,⟨bk45.2.1.2.1.2.1,(R (zp true [22,47,61] [] 0 0 (by decide)) u112 112),bk45.2.1.2.1.2.1,bk45.2.1.2.1.2.1⟩,⟨(R Z3311 u112 112),(R (zp false [3,23,30] [] 0 0 (by decide)) u88 88),(R Z3311 u112 112),(R Z3311 u112 112)⟩⟩,⟨⟨Z1007,(zp true [7,11,59] [] 0 0 (by decide)),Z1007,Z1007⟩,⟨Z1754,(R (zp true [14,26,47] [] 0 0 (by decide)) u112 112),Z1754,Z1754⟩,⟨Z2756,(R (zp true [26,37,47] [] 0 0 (by decide)) u112 112),Z2756,Z2756⟩,⟨Z3593,(R (R (zp false [9,20,23] [] 0 0 (by decide)) u85 85) u88 88),Z3593,Z3593⟩⟩,⟨⟨Z1194,(zp true [7,31,37] [] 0 0 (by decide)),Z1194,Z1194⟩,⟨Z2017,(zp true [19,22,62] [] 0 0 (by decide)),Z2017,Z2017⟩,⟨Z2947,(zp true [31,41,59] [] 0 0 (by decide)),Z2947,Z2947⟩,⟨Z3826,(R (R (zp false [17,27,39] [] 0 0 (by decide)) u82 82) u92 92),Z3826,Z3826⟩⟩⟩⟩,⟨⟨⟨⟨Z160,(zb 61 4 (by decide)),(R (R (R (zp false [18,20,27] [] 0 0 (by decide)) u83 83) u85 85) u92 92),Z160⟩,⟨Z1217,(zp true [7,55,59] [] 0 0 (by decide)),Z1217,Z1217⟩,⟨Z2057,(zp true [19,31,37] [] 0 0 (by decide)),Z2057,Z2057⟩,⟨(R (R Z2993 u114 114) u121 121),(zp true [35,41,55] [] 0 0 (by decide)),(R (R Z2993 u114 114) u121 121),(R (R Z2993 u114 114) u121 121)⟩⟩,⟨⟨bk1.2.2.2.2.1.1,(R u81 (zp true [19,25] [16] 1 0 (by decide)) 81),(R (zp false [20,57,63] [] 0 0 (by decide)) u85 85),bk1.2.2.2.2.1.1⟩,⟨Z1415,(zp true [11,25,61] [] 0 0 (by decide)),Z1415,Z1415⟩,⟨bk107.2.1.1.2.1.2,(R (zp true [21,47,55] [] 0 0 (by decide)) u112 112),bk107.2.1.1.2.1.2,bk107.2.1.1.2.1.2⟩,⟨Z3235,(R (R (zp false [20,27] [40] 1 0 (by decide)) u85 85) u92 92),Z3235,Z3235⟩⟩,⟨⟨(R u16 Z785 16),(R u81 (zp true [31,35] [16] 1 0 (by decide)) 81),(R (zp false [27,53,63] [] 0 0 (by decide)) u92 92),(R u16 Z785 16)⟩,⟨Z1585,(zp true [14,19,37] [] 0 0 (by decide)),Z1585,Z1585⟩,⟨(R u49 (R Z2505 u17 17) 49),(zp true [25,31,38] [] 0 0 (by decide)),(R u49 (R Z2505 u17 17) 49),(R u49 (R Z2505 u17 17) 49)⟩,⟨Z3456,(R (R (zp false [5,20,23] [] 0 0 (by decide)) u85 85) u88 88),Z3456,Z3456⟩⟩,⟨⟨Z1099,(zp true [7,19,26] [] 0 0 (by decide)),Z1099,Z1099⟩,⟨Z1863,(zp true [14,31,59] [] 0 0 (by decide)),Z1863,Z1863⟩,⟨Z2821,(R (zp true [28,31,55] [] 0 0 (by decide)) u93 93),Z2821,Z2821⟩,⟨Z3665,(R (zp false [9,27,39] [] 0 0 (by decide)) u92 92),Z3665,Z3665⟩⟩⟩,⟨⟨⟨bk1.2.2.1.1.1,(R u81 (zp true [7,25] [16] 1 0 (by decide)) 81),(R (R (zp false [18,27,39] [] 0 0 (by decide)) u83 83) u92 92),bk1.2.2.1.1.1⟩,⟨(R Z1279 u17 17),(zp true [11,14,41] [] 0 0 (by decide)),(R Z1279 u17 17),(R Z1279 u17 17)⟩,⟨Z2085,(zp true [19,41,61] [] 0 0 (by decide)),Z2085,Z2085⟩,⟨Z3063,(zp true [37,55,62] [] 0 0 (by decide)),Z3063,Z3063⟩⟩,⟨⟨Z512,(R u81 (zp true [21,31] [16] 1 0 (by decide)) 81),(R (R (zp false [23,27,63] [] 0 0 (by decide)) u88 88) u92 92),Z512⟩,⟨Z1433,(R (zp true [11,28,55] [] 0 0 (by decide)) u93 93),Z1433,Z1433⟩,⟨bk107.2.1.1.2.2.2,(zp true [22,26,38] [] 0 0 (by decide)),bk107.2.1.1.2.2.2,bk107.2.1.1.2.2.2⟩,⟨Z3267,(R (zp false [23,30] [40] 0 0 (by decide)) u88 88),Z3267,Z3267⟩⟩,⟨⟨(R Z906 u17 17),(R u81 (zp true [41,55] [16] 1 0 (by decide)) 81),(zp false [30,54,63] [] 0 0 (by decide)),(R Z906 u17 17)⟩,⟨Z1618,(zp true [14,22,25] [] 0 0 (by decide)),Z1618,Z1618⟩,⟨Z2646,(R (zp true [25,47,59] [] 0 0 (by decide)) u112 112),Z2646,Z2646⟩,⟨Z3512,(R (zp false [5,27,53] [] 0 0 (by decide)) u92 92),Z3512,Z3512⟩⟩,⟨⟨Z1115,(zp true [7,22,26] [] 0 0 (by decide)),Z1115,Z1115⟩,⟨Z1944,(zp true [14,38,41] [] 0 0 (by decide)),Z1944,Z1944⟩,⟨Z2856,(R (zp true [28,55,59] [] 0 0 (by decide)) u93 93),Z2856,Z2856⟩,⟨Z3715,(R (R (zp false [17,18,63] [] 0 0 (by decide)) u82 82) u83 83),Z3715,Z3715⟩⟩⟩,⟨⟨⟨Z314,(R u81 (zp true [11,21] [16] 1 0 (by decide)) 81),(R (R (zp false [20,23,29] [] 0 0 (by decide)) u85 85) u88 88),Z314⟩,⟨Z1323,(zp true [11,21,35] [] 0 0 (by decide)),Z1323,Z1323⟩,⟨Z2176,(zp true [21,22,59] [] 0 0 (by decide)),Z2176,Z2176⟩,⟨(R Z3103 u92 92),(zp true [41,55,62] [] 0 0 (by decide)),(R Z3103 u92 92),(R Z3103 u92 92)⟩⟩,⟨⟨Z606,(R (R u81 (zp true [22,47] [16] 1 0 (by decide)) 81) u112 112),(R (zp false [23,53,57] [] 0 0 (by decide)) u88 88),Z606⟩,⟨Z1524,(zp true [11,35,61] [] 0 0 (by decide)),Z1524,Z1524⟩,⟨bk109.1.2.1.2.2.1,(R (zp true [22,35,47] [] 0 0 (by decide)) u112 112),bk109.1.2.1.2.2.1,bk109.1.2.1.2.2.1⟩,⟨Z3283,(R (R (zp false [3,18,20] [] 0 0 (by decide)) u83 83) u85 85),Z3283,Z3283⟩⟩,⟨⟨Z995,(zp true [7,11,14] [] 0 0 (by decide)),Z995,Z995⟩,⟨Z1647,(zp true [14,25,41] [] 0 0 (by decide)),Z1647,Z1647⟩,⟨bk49.2.2.1.2.2.1,(zp true [26,31,37] [] 0 0 (by decide)),bk49.2.2.1.2.2.1,bk49.2.2.1.2.2.1⟩,⟨Z3566,(R (zp false [6,27,29] [] 0 0 (by decide)) u92 92),Z3566,Z3566⟩⟩,⟨⟨Z1158,(zp true [7,26,38] [] 0 0 (by decide)),Z1158,Z1158⟩,⟨Z1989,(zp true [14,55,62] [] 0 0 (by decide)),Z1989,Z1989⟩,⟨Z2877,(zp true [31,37,55] [] 0 0 (by decide)),Z2877,Z2877⟩,⟨Z3762,(R (R (zp false [17,23,51] [] 0 0 (by decide)) u82 82) u88 88),Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R u16 Z364 16),(R u81 (zp true [14,25] [16] 1 0 (by decide)) 81),(R (R (zp false [20,27,53] [] 0 0 (by decide)) u85 85) u92 92),(R u16 Z364 16)⟩,⟨Z1362,(zp true [11,22,41] [] 0 0 (by decide)),Z1362,Z1362⟩,⟨bk43.1.2.2.1.1,(R (zp true [21,28,35] [] 0 0 (by decide)) u93 93),bk43.1.2.2.1.1,bk43.1.2.2.1.1⟩,⟨Z3183,(R (zp false [5,20] [40] 1 0 (by decide)) u85 85),Z3183,Z3183⟩⟩,⟨⟨Z724,(R (R u81 (zp true [26,28] [16] 1 0 (by decide)) 81) u93 93),(R (zp false [24,33,63] [] 0 0 (by decide)) u89 89),Z724⟩,⟨Z1560,(R (zp true [11,47,55] [] 0 0 (by decide)) u112 112),Z1560,Z1560⟩,⟨bk109.2.1.2.2.2.1,(zp true [22,55,62] [] 0 0 (by decide)),bk109.2.1.2.2.2.1,bk109.2.1.2.2.2.1⟩,⟨Z3321,(R (zp false [3,27,51] [] 0 0 (by decide)) u92 92),Z3321,Z3321⟩⟩,⟨⟨Z1011,(zp true [7,14,21] [] 0 0 (by decide)),Z1011,Z1011⟩,⟨(R (R (R Z1780 u66 66) u97 97) u114 114),(zp true [14,26,62] [] 0 0 (by decide)),(R (R (R Z1780 u66 66) u97 97) u114 114),(R (R (R Z1780 u66 66) u97 97) u114 114)⟩,⟨Z2776,(zp true [26,41,59] [] 0 0 (by decide)),Z2776,Z2776⟩,⟨Z3613,(R (zp false [9,20,39] [] 0 0 (by decide)) u85 85),Z3613,Z3613⟩⟩,⟨⟨(R (R Z1198 u85 85) u88 88),(zp true [7,31,61] [] 0 0 (by decide)),(R (R Z1198 u85 85) u88 88),(R (R Z1198 u85 85) u88 88)⟩,⟨Z2022,(R (zp true [19,25,47] [] 0 0 (by decide)) u112 112),Z2022,Z2022⟩,⟨Z2956,(R (zp true [31,47,59] [] 0 0 (by decide)) u112 112),Z2956,Z2956⟩,⟨Z3833,(R (R (zp false [17,27,63] [] 0 0 (by decide)) u82 82) u92 92),Z3833,Z3833⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (splice4 (n:=217) (p:=part1) (a:=tab1) (depth:=6) (splice4 (n:=217) (p:=part0) (a:=tab0) (depth:=6) (init4 good) check0) check1) part2 check2)
