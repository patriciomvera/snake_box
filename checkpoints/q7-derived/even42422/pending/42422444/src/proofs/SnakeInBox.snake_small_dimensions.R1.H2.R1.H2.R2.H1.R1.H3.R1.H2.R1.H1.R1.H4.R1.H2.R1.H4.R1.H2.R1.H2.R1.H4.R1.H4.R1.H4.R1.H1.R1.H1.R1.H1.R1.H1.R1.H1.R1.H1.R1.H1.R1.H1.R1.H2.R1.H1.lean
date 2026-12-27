import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1
import Mathlib
namespace Q7.Orbit123555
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
def fstPort (b : Bool) : Nat := if b then 0 else 61
def sndPort (b : Bool) : Nat := if b then 6 else 56
def common (b : Bool) : List Nat := if b then [2,4] else [57,60]
def exclL (b : Bool) : List Nat := if b then [1,8,16,32] else [29,45,53,63]
def exclR (b : Bool) : List Nat := if b then [7,14,22,38] else [24,40,48,58]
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
    (degree : ∀ p ∈ [0,61,6,56], w.countP (adjacent p) ≤ 2) (b : Bool) : PoolCut w b := by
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
end Q7.Orbit123555
namespace Q7.Orbit123555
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

end Q7.Orbit123555
namespace Cert123555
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
end Cert123555
namespace Cert123555
open Q7.Orbit123555
abbrev Assignment := Nat → Bool
def slot (x s : Nat) := 1+x+64*s
def endpoint (x : Nat) := 129+x
def digit (x i : Nat) := 193+12*(odd6 x).toNat + 2*i + (x.testBit i).toNat
def ports : List Nat := [0,61,6,56]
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
  if b then [11,13,19,21,25,26,28,31,35,37,41,42,44,47,49,50,52,55,59,62]
  else [3,5,9,10,12,15,17,18,20,23,27,30,33,34,36,39,43,46,51,54]
def which (s t x : Nat) := if x = 2 ∨ x = 57 then s else t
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
end Cert123555
namespace Q7.Orbit123555
open Cert123555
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
end Q7.Orbit123555
namespace Q7.Orbit123555
open Cert123555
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
end Q7.Orbit123555
namespace Q7.Orbit123555
open Cert123555
variable {p : Path} {t : Cuts}

-- Three nonzero words supply bits 1, 2 and 4 of each column mask.
def encode (v x y : Nat) : List Nat :=
  (List.range 6).map fun i => (v.testBit i).toNat + 2*(x.testBit i).toNat + 4*(y.testBit i).toNat

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem tuple_digits : encode 61 6 56 = [1,2,3,5,5,5] := by decide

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
end Q7.Orbit123555
namespace Q7.Orbit123555
open Cert123555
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
    (ports : ∀ x, x ∈ Ports p a b c d e len ↔ x ∈ [0,61,6,56]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x ((ports x).mpr hx))
end Q7.Orbit123555
open Q7.Orbit123555 Cert123555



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
  | n + 1, v => if v == 0 then 0 else (1 <<< (v &&& 8191)) ||| mkLits n (v >>> 13)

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
  let st := stepTok depth mask st (w &&& 32767)
  let w := w >>> 15
  let st := stepTok depth mask st (w &&& 32767)
  let w := w >>> 15
  let st := stepTok depth mask st (w &&& 32767)
  stepTok depth mask st (w >>> 15)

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
  have h1 := stepTok_sound depth n hs ha (w &&& 32767)
  have h2 := stepTok_sound depth n h1.1 h1.2 ((w >>> 15) &&& 32767)
  have h3 := stepTok_sound depth n h2.1 h2.2 (((w >>> 15) >>> 15) &&& 32767)
  exact stepTok_sound depth n h3.1 h3.2 (((w >>> 15) >>> 15) >>> 15)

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
    let mask : Nat := 1152921504606846975
    .w4 (x &&& mask) ((x >>> 60) &&& mask)
      ((x >>> 120) &&& mask) (x >>> 180)
  | d + 1, x =>
    let n := 240 * 2 ^ d
    .seq (packedGroup d (x &&& ((1 <<< n) - 1))) (packedGroup d (x >>> n))

end ReplayFast

open ReplayFast ReplayFast.Store4
private abbrev w := ReplayFast.Prog.w4
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 524288 in
private def s12147 : Store4 := (node (node (node (node (node (lf 1204357) (lf 5436399685) (lf 3391829) (lf 828752501724708890)) (node (lf 5704491029) (lf 15034163412) (lf 125358553464916) (lf 5704491029)) (node (lf 843815) (lf 128108608643239) (lf 91269532549158) (lf 843815)) (node (lf 105015911276699) (lf 958549) (lf 6051198665889813790732) (lf 105015911276699))) (node (node (lf 13221666949) (lf 112713566560397) (lf 3539321) (lf 7674728330355460833316)) (node (lf 86871888846994) (lf 6241820701) (lf 9371900854828492554298) (lf 86871888846994)) (node (lf 1417261) (lf 7047274597) (lf 108860778528800) (lf 1417261)) (node (lf 140200686117039) (lf 141303956185273) (lf 855785093665898508) (lf 140200686117039))) (node (node (lf 112711552966797) (lf 14966972619) (lf 123155772080156) (lf 999900284157935664)) (node (lf 6375596059) (lf 123710025179345) (lf 123159530176596) (lf 6375596059)) (node (lf 16040468655) (lf 130857051963562) (lf 999890385868931110) (lf 16040468655)) (node (lf 140750441922736) (lf 210015244501054) (lf 882786895388737556) (lf 140750441922736))) (node (node (lf 9731940489) (lf 116562394103954) (lf 126454307012636) (lf 1071965575314260038)) (node (lf 15235063971) (lf 1876069) (lf 747674513084563468) (lf 15235063971)) (node (lf 105564995944592) (lf 17114718383) (lf 936856483760046148) (lf 105564995944592)) (node (lf 117111747289283) (lf 3449251) (lf 101166076837924) (lf 117111747289283)))) (node (node (node (lf 1597587) (lf 1477237857751449668) (lf 3440987) (lf 792723697592205344)) (node (lf 116558702747794) (lf 190221820592202) (lf 125359358771296) (lf 116558702747794)) (node (lf 15436464295) (lf 135805324288199) (lf 108861718593606) (lf 15436464295)) (node (lf 104466155454618) (lf 17114800375) (lf 7453151215494289850380) (lf 104466155454618))) (node (node (lf 9664798852) (lf 130305886822541) (lf 3416479) (lf 8560226089090658467876)) (node (lf 18143888236565) (lf 8523620447) (lf 9372062984415078187066) (lf 18143888236565)) (node (lf 97318390243469) (lf 8121032805) (lf 127552476479520) (lf 97318390243469)) (node (lf 1144019871287689390) (lf 9445854497302812360888) (lf 7674737324360576057356) (lf 1144019871287689390))) (node (node (lf 918828892453732493) (lf 16040845519) (lf 7084387479601361141788) (lf 8560172052492199690288)) (node (lf 12819095703) (lf 140752589668568) (lf 139653010145376) (lf 12819095703)) (node (lf 12819226791) (lf 7315497005) (lf 118759068074032) (lf 12819226791)) (node (lf 13624713411) (lf 140203773386943) (lf 972867689397911572) (lf 13624713411))) (node (node (lf 14026940553) (lf 119311307530437) (lf 1409068) (lf 1071984267011932264)) (node (lf 12013887651) (lf 130307497435301) (lf 693635715602530324) (lf 12013887651)) (node (lf 12550824083) (lf 2023669) (lf 936857583271673926) (lf 12550824083)) (node (lf 125907840311429) (lf 3211535) (lf 118759068188720) (lf 125907840311429)))) (node (node (node (lf 9463472261) (lf 13758980291) (lf 3514795) (lf 1044931877552914464)) (node (lf 1237138) (lf 794717) (lf 1884262) (lf 1237138)) (node (lf 7046832167) (lf 9076870068535266394310) (lf 84671522406426) (lf 7046832167)) (node (lf 4362592315) (lf 2039929) (lf 7231817308207136849932) (lf 4362592315))) (node (node (lf 9664798852) (lf 5436465227) (lf 3408255) (lf 891813892429758502)) (node (lf 10478164982626875817996) (lf 140202833862815) (lf 126456722931776) (lf 10478164982626875817996)) (node (lf 1062946280693907596) (lf 136355080093924) (lf 891802895300214820) (lf 1062946280693907596)) (node (lf 175926223028272) (lf 893021) (lf 118757323341844) (lf 175926223028272))) (node (node (lf 1433745) (lf 123709085556881) (lf 7822338307344378200092) (lf 8560226095687728234544)) (node (lf 6509830173) (lf 1876195) (lf 136354877866086) (lf 6509830173)) (node (lf 4362477615) (lf 15906676941) (lf 108864000294982) (lf 4362477615)) (node (lf 14161600707) (lf 1153061708313116862) (lf 7305793440084505690132) (lf 14161600707))) (node (node (lf 14161191059) (lf 1098997070630109380) (lf 1523770) (lf 14161191059)) (node (lf 125905692565667) (lf 9003074083391570215076) (lf 792714907404861460) (lf 125905692565667)) (node (lf 16644571321) (lf 2023635) (lf 1044946173352017994) (lf 16644571321)) (node (lf 1026932878448541828) (lf 3359031) (lf 118760544583750) (lf 1026932878448541828)))) (node (node (node (lf 10000375941) (lf 42336231399437) (lf 3424633) (lf 882806693040783396)) (node (lf 3959676955) (lf 6510321749) (lf 8486367067296275890234) (lf 3959676955)) (node (lf 11611234467) (lf 9076870068535266164902) (lf 1044919785072951322) (lf 11611234467)) (node (lf 8523341883) (lf 141303956299993) (lf 101164465258508) (lf 8523341883))) (node (node (lf 95118293082253) (lf 14027448519) (lf 7527046286976412385308) (lf 1044936279760633894)) (node (lf 10537353356) (lf 1144037465621381278) (lf 8412724216084984234060) (lf 10537353356)) (node (lf 7449468967) (lf 16040960227) (lf 792724803009511462) (lf 7449468967)) (node (lf 106115691389105) (lf 17181868268) (lf 7305604288900155785236) (lf 106115691389105))) (node (node (lf 1695919) (lf 123159329751184) (lf 8412724189696705167388) (lf 1071961177267748926)) (node (lf 2886000675) (lf 15504007363) (lf 666609719791747084) (lf 2886000675)) (node (lf 864788446912544912) (lf 17114718439) (lf 122058139828318) (lf 864788446912544912)) (node (lf 5704884293) (lf 17249018081) (lf 7674737328758622568468) (lf 5704884293))) (node (node (lf 12013756563) (lf 1098997070629994644) (lf 123158993305676) (lf 12013756563)) (node (lf 1026915284114751620) (lf 57731273252903) (lf 936830095480979476) (lf 1026915284114751620)) (node (lf 16644571321) (lf 1728691) (lf 122060287311966) (lf 16644571321)) (node (lf 13826056386) (lf 3522881) (lf 101165404782618) (lf 13826056386))))) (node (node (node (node (lf 1335429) (lf 7047012421) (lf 3490133) (lf 855785094605422618)) (node (lf 117108525670547) (lf 16644776148) (lf 126458065109076) (lf 117108525670547)) (node (lf 11678310562) (lf 135805726957799) (lf 96767090688048) (lf 11678310562)) (node (lf 105015911211163) (lf 2040053) (lf 828743704692031500) (lf 105015911211163))) (node (node (lf 13221798021) (lf 130306155323589) (lf 3187075) (lf 8560172045895129923620)) (node (lf 102265185861787) (lf 6241755165) (lf 123157785346106) (lf 102265185861787)) (node (lf 26941055082509) (lf 8121032807) (lf 111059801817120) (lf 26941055082509)) (node (lf 140200686117023) (lf 141303956054201) (lf 7305793435686459179020) (lf 140200686117023))) (node (node (lf 774704907479523460) (lf 16040714443) (lf 125354795368476) (lf 1044936280431722544)) (node (lf 10671579287) (lf 141302345441489) (lf 139652204838996) (lf 10671579287)) (node (lf 11745452199) (lf 1941613) (lf 1044926382142717990) (lf 11745452199)) (node (lf 140750441873584) (lf 141304358887615) (lf 891794094777696276) (lf 140750441873584))) (node (node (lf 11879456909) (lf 1744981) (lf 136349911810076) (lf 999913478834339920)) (node (lf 11476983971) (lf 128108474425509) (lf 101164466110476) (lf 11476983971)) (node (lf 1466419) (lf 140203773452495) (lf 118760410251332) (lf 1466419)) (node (lf 125908377182403) (lf 3514795) (lf 118758262882340) (lf 125908377182403)))) (node (node (node (lf 1597603) (lf 1663051) (lf 3490139) (lf 1044925280483049504)) (node (lf 116558232961156) (lf 190221820592154) (lf 1835104) (lf 116558232961156)) (node (lf 126455515504802) (lf 135805324288167) (lf 114359276732496) (lf 126455515504802)) (node (lf 104466155389082) (lf 16712130791) (lf 7674512144379207122956) (lf 104466155389082))) (node (node (lf 9664798852) (lf 1062963875027697860) (lf 3441021) (lf 828759099599880230)) (node (lf 18143888236557) (lf 8523620447) (lf 9371900858127027437632) (lf 18143888236557)) (node (lf 130304007577765) (lf 860261) (lf 747687707224096804) (lf 130304007577765)) (node (lf 1144019871287689374) (lf 9445854497302812229816) (lf 8560181039900245147660) (lf 1144019871287689374))) (node (node (lf 918828892453707908) (lf 1712209) (lf 9371783744745506291740) (lf 7674737344151785357360)) (node (lf 14966579351) (lf 140752589668560) (lf 126459138850916) (lf 14966579351)) (node (lf 16040452263) (lf 1941733) (lf 1044931879700856880) (lf 16040452263)) (node (lf 14161584323) (lf 1153061708850118878) (lf 882806691967041556) (lf 14161584323))) (node (node (lf 14027202705) (lf 119311307530389) (lf 125355869110316) (lf 972891881875308612)) (node (lf 15235113123) (lf 9003074085041039229124) (lf 81372987523092) (lf 15235113123)) (node (lf 102266595197074) (lf 2007267) (lf 118760544469062) (lf 102266595197074)) (node (lf 125908377182341) (lf 3326223) (lf 114361558548560) (lf 125908377182341)))) (node (node (node (lf 10000343173) (lf 113263389532354) (lf 3482023) (lf 828753601907441700)) (node (lf 1294487) (lf 761941) (lf 2031736) (lf 1294487)) (node (lf 7046832165) (lf 9076870068535266394278) (lf 101165405634586) (lf 7046832165)) (node (lf 35738356244527) (lf 206716307144808) (lf 7305604284502109274124) (lf 35738356244527))) (node (node (lf 1155085) (lf 5436465223) (lf 3441023) (lf 936849888703545382)) (node (lf 86322065875085) (lf 139653010940110) (lf 9371981922920320254016) (lf 86322065875085)) (node (lf 1062944631225090188) (lf 15638249700) (lf 118758262767652) (lf 1062944631225090188)) (node (lf 175926223028256) (lf 208914994790492) (lf 6051225691885624573972) (lf 175926223028256))) (node (node (lf 1695889) (lf 123159329751244) (lf 8412634117704157593628) (lf 882809992917844030)) (node (lf 53330676293661) (lf 15369789635) (lf 139654620758136) (lf 53330676293661)) (node (lf 4362477613) (lf 15906676909) (lf 111063023550538) (lf 4362477613)) (node (lf 15235342531) (lf 17249067257) (lf 7453367392674450538516) (lf 15235342531))) (node (node (lf 10403111059) (lf 1098997070630109332) (lf 1572928) (lf 10403111059)) (node (lf 125905692565637) (lf 9003074085041038983332) (lf 101165002981396) (lf 125905692565637)) (node (lf 16644571321) (lf 2023603) (lf 118761215557712) (lf 16644571321)) (node (lf 1026937276964839556) (lf 3391803) (lf 1044943975268286534) (lf 1026937276964839556)))) (node (node (node (lf 11074117765) (lf 44535388872717) (lf 3449251) (lf 118759605174308)) (node (lf 102815008792731) (lf 6510321741) (lf 9150449853951027707962) (lf 102815008792731)) (node (lf 12550774955) (lf 9076870067985174806694) (lf 90169080578080) (lf 12550774955)) (node (lf 106115691405487) (lf 136905775456473) (lf 882782497342226444) (lf 106115691405487))) (node (node (lf 112710479126669) (lf 14966989007) (lf 105563585773596) (lf 1071957877524906022)) (node (lf 86321998758028) (lf 139652943691934) (lf 123158993305676) (lf 86321998758028)) (node (lf 11879702699) (lf 130857723248842) (lf 101166210940966) (lf 11879702699)) (node (lf 141300197695665) (lf 69826438225983) (lf 7674539170375017906196) (lf 141300197695665))) (node (node (lf 113261375897744) (lf 123159329734800) (lf 123155772080156) (lf 118760544862278)) (node (lf 11208532131) (lf 15504007331) (lf 693631317556019212) (lf 11208532131)) (node (lf 105564995961004) (lf 16040911055) (lf 127555697967208) (lf 105564995961004)) (node (lf 6778626117) (lf 17249018049) (lf 8560181044298291658772) (lf 6778626117))) (node (node (lf 14161240211) (lf 22952001606) (lf 125358016593996) (lf 14161240211)) (node (lf 125355399856260) (lf 61029808136231) (lf 118757189025812) (lf 125355399856260)) (node (lf 34638576050203) (lf 1108019663920054450) (lf 127557845450856) (lf 34638576050203)) (node (lf 15436669122) (lf 3547567) (lf 882790193923620890) (lf 15436669122))))) (node (node (node (node (lf 1597573) (lf 7047094343) (lf 3359063) (lf 999900282681540634)) (node (lf 117108525670533) (lf 136354476007636) (lf 1736788) (lf 117108525670533)) (node (lf 126455515504802) (lf 131407277777095) (lf 12349259912) (lf 126455515504802)) (node (lf 102816351084699) (lf 2007269) (lf 7231790286609372577804) (lf 102816351084699))) (node (node (lf 7231862348606289805445) (lf 114912724033677) (lf 3219847) (lf 7674737337554715590692)) (node (lf 102265051635858) (lf 794719) (lf 125356808634426) (lf 102265051635858)) (node (lf 97318390292621) (lf 860263) (lf 114358336749600) (lf 97318390292621)) (node (lf 140200551866543) (lf 136904835801273) (lf 7674728317161321299980) (lf 140200551866543))) (node (node (lf 918820095555379332) (lf 14966972615) (lf 126454307012636) (lf 7305793455477668479024)) (node (lf 12819095707) (lf 1153045214564909264) (lf 125359358771296) (lf 12819095707)) (node (lf 12819226795) (lf 7315693645) (lf 101166882029616) (lf 12819226795)) (node (lf 5033730115) (lf 140204310388927) (lf 936830091722489876) (lf 5033730115))) (node (node (lf 14026940557) (lf 1531287651155091524) (lf 116559775957036) (lf 122060287705182)) (node (lf 12013854883) (lf 130307766132933) (lf 1044912088491556876) (lf 12013854883)) (node (lf 483379) (lf 140203773452463) (lf 999906878543347780) (lf 483379)) (node (lf 125908377247941) (lf 3178765) (lf 101166211055654) (lf 125908377247941)))) (node (node (node (lf 106663500726404) (lf 1486230763086635074) (lf 3440993) (lf 792724797103849504)) (node (lf 116558702747780) (lf 190221686226970) (lf 139653010145376) (lf 116558702747780)) (node (lf 3288653861) (lf 128108608413863) (lf 14496743560) (lf 3288653861)) (node (lf 102816283967642) (lf 17114783975) (lf 6051225687487578062860) (lf 102816283967642))) (node (node (lf 1122436) (lf 1062962225558880396) (lf 3359103) (lf 855785095410728998)) (node (lf 15944730714125) (lf 1040479) (lf 123158187999296) (lf 15944730714125)) (node (lf 130304007577741) (lf 991337) (lf 792723703497883684) (lf 130304007577741)) (node (lf 1144019871287591070) (lf 9187586568371679461560) (lf 8560226075896518934540) (lf 1144019871287591070))) (node (node (lf 1216014783430770704) (lf 6510223437) (lf 105563585773596) (lf 972886382974910512)) (node (lf 14966841503) (lf 140752589619408) (lf 136354743648356) (lf 14966841503)) (node (lf 16040583343) (lf 1941709) (lf 104465953783870) (lf 16040583343)) (node (lf 15235326147) (lf 1153061708850118846) (lf 891813891221798932) (lf 15235326147))) (node (node (lf 10134659219) (lf 117112149942421) (lf 126455380754476) (lf 10134659219)) (node (lf 8338730055520019054755) (lf 9003074085041039229092) (lf 738671711876317204) (lf 8338730055520019054755)) (node (lf 20804255794) (lf 2007219) (lf 1044943974328762438) (lf 20804255794)) (node (lf 1026937276964839618) (lf 3522845) (lf 127555698081896) (lf 1026937276964839618)))) (node (node (node (lf 11074084997) (lf 44535388921925) (lf 3375481) (lf 828759099465662500)) (node (lf 1269787) (lf 761933) (lf 2080894) (lf 1269787)) (node (lf 1400875) (lf 8781695141208057757862) (lf 882790198487318554) (lf 1400875)) (node (lf 69823350956091) (lf 206716307144808) (lf 7674539165976971395084) (lf 69823350956091))) (node (node (lf 42334217805837) (lf 7449747535) (lf 3506559) (lf 118759605190694)) (node (lf 86321998758028) (lf 123160269275294) (lf 9372062987713613070400) (lf 86321998758028)) (node (lf 1062946280693858444) (lf 16644907238) (lf 999889286357303332) (lf 1062946280693858444)) (node (lf 1441187619047604256) (lf 2105581) (lf 828747003763834900) (lf 1441187619047604256))) (node (node (lf 1433759) (lf 114912791199888) (lf 112160655638556) (lf 936853188446388286)) (node (lf 6510092321) (lf 15369789603) (lf 134702523645972) (lf 6510092321)) (node (lf 106114751783085) (lf 15906480301) (lf 114361558433872) (lf 106114751783085)) (node (lf 14161633475) (lf 17249067233) (lf 7674728321559367811092) (lf 14161633475))) (node (node (lf 12013723795) (lf 9002984002601856041108) (lf 139650862661696) (lf 12013723795)) (node (lf 94569074278532) (lf 61029942616135) (lf 882786899952435220) (lf 94569074278532)) (node (lf 2031801) (lf 1859795) (lf 999913475613114448) (lf 2031801)) (node (lf 1630279) (lf 3350935) (lf 122060287426654) (lf 1630279)))) (node (node (node (lf 13221601413) (lf 59928820162573) (lf 3473785) (lf 1044936279626416164)) (node (lf 102814874558611) (lf 6510321693) (lf 112162668904506) (lf 102814874558611)) (node (lf 12550758563) (lf 1908841) (lf 91268592222240) (lf 12550758563)) (node (lf 106115691405471) (lf 136905775325369) (lf 891789696731185164) (lf 106115691405471))) (node (node (lf 112711552868493) (lf 16040730831) (lf 112160655638556) (lf 999900283755282474)) (node (lf 10537304204) (lf 1585320401457348688) (lf 9150593979034708475980) (lf 10537304204)) (node (lf 11879702695) (lf 130857723248810) (lf 891803994811842598) (lf 11879702695)) (node (lf 1153027620231119024) (lf 210015244632158) (lf 738671705165398036) (lf 1153027620231119024))) (node (node (lf 5435957261) (lf 14295916739) (lf 9371954881531346681884) (lf 999907981276201030)) (node (lf 11476967587) (lf 1859779) (lf 76974941011980) (lf 11476967587)) (node (lf 97318457409680) (lf 16040911023) (lf 891820487486259268) (lf 97318457409680)) (node (lf 6778691653) (lf 17248821441) (lf 7674755343157132083220) (lf 6778691653))) (node (node (lf 7748434236364146507923) (lf 2801758) (lf 1671244) (lf 7748434236364146507923)) (node (lf 1026915284114751620) (lf 131407277777123) (lf 1044916486538067988) (lf 1026915284114751620)) (node (lf 1414164371814629418) (lf 991349) (lf 1044957168468295774) (lf 1414164371814629418)) (node (lf 15436726471) (lf 3457353) (lf 891797393312579610) (lf 15436726471))))) (node (node (node (node (lf 1335443) (lf 7047094341) (lf 3391835) (lf 747687700647411744)) (node (lf 85771907383428) (lf 6375956507) (lf 139652204838996) (lf 85771907383428)) (node (lf 15436406946) (lf 131407277777063) (lf 107762206965828) (lf 15436406946)) (node (lf 104466155454634) (lf 2007253) (lf 7305577262904345001996) (lf 104466155454634))) (node (node (lf 9664798852) (lf 130306155323533) (lf 3391869) (lf 8560181053094384680996)) (node (lf 102265185853586) (lf 6510338127) (lf 9371981919621785370682) (lf 102265185853586)) (node (lf 130304007577771) (lf 8121032805) (lf 122054918258720) (lf 130304007577771)) (node (lf 864796144299262110) (lf 9445854497302812360920) (lf 8560172032700990390284) (lf 864796144299262110))) (node (node (lf 918828891648401540) (lf 16040714439) (lf 1277980) (lf 7674728336952530599984)) (node (lf 14966579355) (lf 123709958062288) (lf 9371981940512506298464) (lf 14966579355)) (node (lf 16040452267) (lf 7315693613) (lf 891809492369981488) (lf 16040452267)) (node (lf 13356277955) (lf 140204310257855) (lf 828752501322055700) (lf 13356277955))) (node (node (lf 11879456905) (lf 1531287651155091476) (lf 123156845821996) (lf 127557845844072)) (node (lf 15235080355) (lf 128108474179749) (lf 82473305309204) (lf 15235080355)) (node (lf 12550824099) (lf 1144045712428351662) (lf 1044942874817134660) (lf 12550824099)) (node (lf 117111747289221) (lf 3162383) (lf 118758397100070) (lf 117111747289221)))) (node (node (node (lf 1089541) (lf 13893214411) (lf 3490145) (lf 1044926379994693664)) (node (lf 10604437650) (lf 190221820444698) (lf 1867876) (lf 10604437650)) (node (lf 7046750245) (lf 131407143297191) (lf 127553416265832) (lf 7046750245)) (node (lf 1564735) (lf 139654621749478) (lf 828747003226963980) (lf 1564735))) (node (node (lf 1179785) (lf 1062963875027648652) (lf 3383707) (lf 882806693175001126)) (node (lf 18143888187405) (lf 140202833862863) (lf 125357211287616) (lf 18143888187405)) (node (lf 1062946280693907620) (lf 136904835916005) (lf 101166076723236) (lf 1062946280693907620)) (node (lf 1144019321196232862) (lf 9445854496202495295672) (lf 101165137297428) (lf 1144019321196232862))) (node (node (lf 1302673) (lf 123709085573325) (lf 9371810766343270563868) (lf 8560181059691454447664)) (node (lf 4362346525) (lf 15504023779) (lf 139653278580836) (lf 4362346525)) (node (lf 1450033) (lf 1941677) (lf 107764488667204) (lf 1450033)) (node (lf 13624729795) (lf 1153061708849987774) (lf 936849887495585812) (lf 13624729795))) (node (node (lf 10403094675) (lf 119311307415701) (lf 105565599039546) (lf 10403094675)) (node (lf 6778363941) (lf 9003056068993060733092) (lf 747678911131074580) (lf 6778363941)) (node (lf 1573049) (lf 2023651) (lf 936859782294929482) (lf 1573049)) (node (lf 954875284410613892) (lf 3195179) (lf 118760410366020) (lf 954875284410613892)))) (node (node (node (lf 13221568645) (lf 44535388921869) (lf 3408249) (lf 8560081973902582349860)) (node (lf 3959660571) (lf 761885) (lf 7822284280641524072506) (lf 3959660571)) (node (lf 1342104577880973346) (lf 9076843046387410583718) (lf 936833394015862810) (lf 1342104577880973346)) (node (lf 8523358271) (lf 25233924212) (lf 738667307118886924) (lf 8523358271))) (node (node (lf 9887797121270329483268) (lf 14027448523) (lf 94568469331996) (lf 999900283486847014)) (node (lf 10537353364) (lf 139653010940062) (lf 8265096220299510841420) (lf 10537353364)) (node (lf 4228243499) (lf 16644907236) (lf 1044925282631090212) (lf 4228243499)) (node (lf 175926222913568) (lf 2007277) (lf 7231817312605183361044) (lf 175926222913568))) (node (node (lf 1695903) (lf 1008921229322190992) (lf 9150503880653881835548) (lf 999903583229689918)) (node (lf 53330676293649) (lf 1892579) (lf 134705745166440) (lf 53330676293649)) (node (lf 106114751766673) (lf 1957999) (lf 14497022088) (lf 106114751766673)) (node (lf 1613893) (lf 17249067201) (lf 8560172037099036901396) (lf 1613893))) (node (node (lf 14161207443) (lf 1098995421161226388) (lf 116561923440716) (lf 14161207443)) (node (lf 125355869642914) (lf 61029942616103) (lf 891794099207192596) (lf 125355869642914)) (node (lf 16644571321) (lf 1859763) (lf 1044949471886901328) (lf 16644571321)) (node (lf 843847) (lf 3440961) (lf 738675003700281370) (lf 843847)))) (node (node (node (lf 11074183301) (lf 114912724082885) (lf 3506553) (lf 7305793448880598712356)) (node (lf 837756402579759250) (lf 6241820749) (lf 116560715481146) (lf 837756402579759250)) (node (lf 837765199746654370) (lf 7047274597) (lf 12349145120) (lf 837765199746654370)) (node (lf 140200686117051) (lf 141303956185305) (lf 936825693675978764) (lf 140200686117051))) (node (node (lf 112710479093893) (lf 13893198023) (lf 116558702215196) (lf 118759605272624)) (node (lf 4228112411) (lf 1585320401323032608) (lf 139651667968076) (lf 4228112411)) (node (lf 12819243183) (lf 129757540335786) (lf 118758396985382) (lf 12819243183)) (node (lf 140750441922744) (lf 210015244632126) (lf 101165002129428) (lf 140750441922744))) (node (node (lf 5436219409) (lf 14295916691) (lf 125354795368476) (lf 1044943977549987910)) (node (lf 12013838499) (lf 1859747) (lf 738667313829806092) (lf 12013838499)) (node (lf 105564995960976) (lf 17114718415) (lf 909834885995774020) (lf 105564995960976)) (node (lf 55531042086981) (lf 1157564758855778496) (lf 8560226080294565445652) (lf 55531042086981))) (node (node (lf 1220629) (lf 136904298930389) (lf 139651667968076) (lf 1220629)) (node (lf 125355869642884) (lf 128108608643271) (lf 90170020921380) (lf 125355869642884)) (node (lf 1414164371814629402) (lf 958565) (lf 675621317361434636) (lf 1414164371814629402)) (node (lf 126457663250626) (lf 3342667) (lf 936833390257373210) (lf 126457663250626))))))
set_option maxRecDepth 524288 in
private def p12147 : Prog := (q (q (q (ReplayFast.packedGroup 6 0xee2352c6a50ce10efe0cb83be8e5b0f5c1e54723871a0c6a219c72308651cae19782cf0e51158619785608e530e2c18846898d1215ea1cbc081072d1c9e1b483b88e4b055c09a408d870602320d9c1b30ce107a60f480f381e60bc2391c41907251c8620b8392817f0e241e74061817e01822fec34f0bf919d61be86748e3f031c05046f782961bda371c34b0dc5152e1e9854a8d230f4c3484679828619e238ec373030d04f609e81088e37001c00080fa8df30b441a582ec846b1be419e405d87aa0f3a01bc05d046a00da38cc37b03960b6e16d800c8e2f0d3416e82110675110e21b80ef0885032606481ac8bfb046c0974043803a010a2cec02f005a014c00281f88b270a4c13243e187c20e4a130c26106f515de175837504ed15a62a8854f04021552275c4eb0aba15a4103856c89d713ac2b382010aed13ae10284ea8ac30b3c17541bb83760ee2161c2c307710fbe1f783928a970e241d345438526099a275c2030ac113a616782ec8633152c2a1431586320dbc18a44dd89ba17f4056859c89bb02bc0548592878306541e044db89b613ac26c80ab09d1136e26d84dd015a144226dc0af0152136a1d7c389075d1c561a983b88a9304342a4471385ae0c5a2a5c10d0a951c460cf81c08e1f0b3c18b4017802e00b213ac005001619bc13a422184421c360e482128e1703940814709839200840064707817202f403780a68e0b110c04084808e070e341e54701876a070237fc08301791bf614882a9051116fe1aa8041026116d600e804a8b2b0e2c1ed83a88b0716fc2da80ab0b0516062de80ab0b010bf617e837a81d702bc054859481d303a4075837a8df7091c0fe4585827605721f7c3ef0829085e10b82150b091be61a0834d04251bde18781048deb0d3419e46f380f2029a0c1c023001900f60ab8355007a04c2061c0c300e6023a0a2c183028905860968063008d056e0b0805102b51bc602080bc8d97124c194848e83e7070c36582cc811b0f6c1dc4089811a000404441ed83da00140f946ef80ca011a376c01d044207240f746eb88020992374c2ad051d0b161ee82c48dcf079417846e582360632371c2d10675100e201841f0ce11b861c286ba8dbf0b54169800c87ef0a4c14641b387ee06ca36ec11b067910be08d8186881310bc33840b181a602c2145c28b0812106433846db800203d236cc2d7067508b61aa822c8daf04fc0ae403180ce00c2361c34b0d85074e0ae805904a905ee0008090826f074c0e8837a80c304dc0bd80608dab019c01746d3869a0cfa368c00100551b3e16882ea82b305040ac46cd80d609520d3c0cd034d06760ce805a8d9704fc06683e48d07033434146c986ce0b5c19f46c7811e00240fc4683829a1a0a362c24503f91b0e168833e8d83071c35fc24503f11a3617381f1001603ea343c00b03e119fe0a683668853037c07e4427869a0ee2209c065044a011a0e6c34f0261072e0e681cb06f50f0e0a683c3035910461e9867e87f7007c34342678702099a132c38104c90ece21483b287f30fec1fc43ed87f60fb2207c411081d102e208840a8807104420143fd88260ff21d9c427076510ae21583b2875f0e0c34643ad87060eba176c38505d90e9e1c183a684e70e1c13942eb870a0baa179c38505e50bbe1c282ee85e30e141784279870e09e213ac38704e909c61c3827084ef0e1c13b43a987060ea21d5c383075908fe1c183aa839f073c11f46bd87aa0ee235dc35107710ffe1ef83b887eb0fd41ff46b981b619f60a58102822f013c02982ba80c3018408b4027802a19f2008c011004d1ade027802e87cb01ac11d805a806f0f9401b4449832e1122018c01700611ad60a0815e8d6704ec02d46b180a601640ae46af84760aea356c24905750fae029815e809b0fac02646ab809e01540ae46a9803e021a353c0dd02610f961f2804c8d4b0fdc0db46a382ea06fa145c291054a0a2a350c0550d410fce21483f28d43013c0af469f84721a760e381f887ef10641fb469b827a040a1cac395085f0ecc20b8429084d106e0368090872f0df41498396880f10a4203441988361062200c429080110b615583c0884b05940cc817e87df10bc21683c080c3013403083ee8847005401643e98192024a1f3c013005906be02b81ae87cb0f9c21183e481ff05240814061884a0fa2013c061004d03de07b800301fd1a660a4869781b6040a1f1c1c703f506ae002800b01e900a600b80288353019c0ae40e7835601540d440e581ca039c1bd439784ce100c1cb83e3083d1a561c383b8807700ec11743e188320f841fb81b084f707dc13d469381be00321f8c42f07e11a461c483cc880b10bc202436b86d60ee20a2c145023d1a3e1a881e5045510361c9825b857a106420d840c84a7094c029825a8d1b0f4c1d4468b800200240f742b7839e0ada344c573040a15aa1d7c3d9075d1a1e043800701f51a161eb83b886130bfc184837a81bf037c070837a847f08fc0fc46838492016a340c07104c119fe1c18389075519f6033802a856f08fc10942b387ba0ee210fc1c9043d08de15b8057056500a60348028843f087c11b82128cf708e40fc467981c6047a33bc291051519d61ca83bf082a19ce217842c80f701ec050467186fa0e5a337c25d04be0032085c0e30286042a336c291054a0a221c9c37d0725) (ReplayFast.packedGroup 6 0x14e429585390a5912862508191095514e618c8113021e14e2295c1110a55165e1b98377062116062c085b28b0f165c2fb80ad0b79137626e85868b870e3416b85c28ca70d4417546438486084a079c35303d603ca320c11b0bfa18ae099804580c60112309c29d07651226121867e88cf122407784668bf70d3c16b833c8bf31bac39045c386b20c422e0c0030d0d16e60a4870a8b6f0d4c17642498492090436c44cd871a0d641894319863214da206c2a5081912ce00d86ee82fb00841384165833205940be418b8236062c0c380790e3d0c8e259832309990bce1a882f2896702bc26644998966066424c4239847207f22cdc59b0c3a190c08686388b37166c089810f0c55166e30a81110c2516461ec827f074d163e2c780ad0152166a2c7c591015e17ea2c3c58f0b0d16662db80ab0b81163e2e180ab0b7113362cc80a90b1d0c8e05685f8823f047c190c3230652132a08fc4cd06421342074c0e9023d18f61ee81c08c6f07c400480868c0b0b2411d86cc8b7f024c2a2c04f00ae0952269c00109a505fe0b2817e8197032c04940fd804600340f180fc89a700240f844c980d200ba261c34f0e5d13061ec82cc82870b3c19782ec81c7038c0a18102897f004c04544bd8126024402786d0892f0d2c24b44b58296042207ec02301f912a6120821289470d3404640738e9e01cc00642fb85f60bdc32f449b81ca041a24bc2d10679121e16b843480bf017c0db447f84160cea22cc4350236116221ac34f0db910ce1eb874c845b010411641e986aa07a2215c3510dcd02fe1e980be88270dfc39b415782ae055402d440b852a10aa05fc3890796053405f4365871a0d941e641ef804207ba16dc3cd028e0b6c0c5807901410ffe0d181a100b50fc61ea81a1079a050438043c380721c92169c2d303c60baa146c28d09690afe006809d0e9d0a6614c82be827704ec0a0833c87430314053439f800e1b6a15cc1c9001907560ea821280c30b44030428d832212a20cec197033905b60b6852e84f708142a84257803a104a0b6c16d0a890186030833c8467052c082419d8332126a0b6c10d0a7504a6156827a81b3008404540b38332125a030c34f05a2018417680f105d6008c19f81c90486084c110800d0de201bc05c4061869e04a4059834f070a0b9c030856107fd0186168834f067e090c1b380b305a20d3c19f824306ae014402a8141029605341a785bf04ae0b4419f802b04260ae400481d5014e0b441a7833f0b7e0adc173831d00560e1414683b9073e0e84138816d033a0aac32b865d0cc618dc302863d0c8208cc02f80d900c1067625684bb0982128c0ec81950ca505b626484c3097e09340ce40b3869e00ac094816d01650ef602d80390e0d0a362498471092a11cc0ca867482db01042df814102be013c3834129826604bc01c86b4816700ac1a7872f05a20cfc12180f101661c3417540b384860b441c28213001207540b5837b06060e3a015c385069e04a4059816d005506760ec866a82db0ee41e98492805705b40ce838505a20d3c08d833d067e090c094821303920bac00283b907be15841cf83a106ce0144015855682db04a4059834f0e5e124a094c2d1069e046c19f804103d2084409980f1001a027405c40b385a20d3c08d833d067e090c10583850426072417882eb063a102c1dc83d5016604a405c80950726105c20386e908fe0a320b1c433077902ce08d82d1069e0cf40ce8385067e090c10981d503920bac20583b90786058c1ea831d0012082c0988393082a0fc421a82770166062c0c7816c878706340c3809b078510d63ae831d0726105c203809507ee1ba424342c784aa0b1a205c34f05a2046c19f833d0486084c0e4819d07220bac205835906690f161e2837a88170e441c283fe833b1d9c1c2876902360b441a7833f067a090c3b2820b06ae06743b5819b0316025404684bd051a102c21a874309a51d9e08d82d1069e0cfc19e82430eca1d9c0f4821102d1067608d82d1069e0cfc19e82430eca1d9c1bc820b070a084c0e482eb0336062c04d805b02aa04c4059827702360d3c3b2819b03160c741c98417080e02543b484b70519066e0cd819c8ed70d840cf805b0136062a3b4c34f05651d9e0c681870136066c02d47658072055c098447f852a11fa3a5c3dd0e951d26156827c8363065c0d842db834a1d240c3424f84a2093c02d42d985b20b6a3b1c29309811d861e98691049202fa3afc13703fd1d7605b80b90032022a3adc14b0e151d6603b80908eaf0b3c17744b7852612da12dc25b0ce11d56001800b03dd12de1488295096d1d4e0b481868ea30c8c248474f831205a60b3816900191d360cf81be8e97067c3514749828e0f323a3c3b507990eae19783aa8e8b0dc413483a68e870ab41de4741862e0c4c39fc24703f11cf604a828c81630f4c05844bd852a0a4425e403f807e079c117444185220a5c220473b86fa102225cc24d05790e561be839488b30ddc0c3445388b20a6c14e845288b312e4151845888f31cec23c82a308811cee14d829d08791ce6011801f04ed1cde1a383b28e6b1cd41c943ed800a00aa0dac2ab077902c61c483ca80670fb41fc80d3031a061c04a818f016206d4019814f02611c7638e83ce8e6b105c203866c836706440d9473387a602fa398c009000a022a397c38307b2)) (q (ReplayFast.packedGroup 6 0x125e29a810f0a81100e1a582d1080503b61bd80ed0cdd10262cf86b50b690f1e1ac849686bf14f4086854686430c742048320845b0b441a5838d06b208b211ac36106be016a0b0c2af06de0f1c31e812502c2001411a436587ae06841b241a786b2038c2fd81a689770c7416d4403835a0bc21e7c58f0b321362053c3a1014e031c1e8429187d2032c1e740a38146031406383ce84c313141a284ba835b072c13041a785ae0d641c686790b3e0cf40d38746833b0d3435e419185221d8a0c3c187031a06b2059c1910166100c0ce45498126015c38644c7854a131a097c62b025d14fe191819084230844369453385ba0d02263c2ad098d0a1619b86cb050913a610886c2899f1ac43494285850a199a260c605059908661438570842f086410b85d28943158c2b982070af5091e123872c85f3038c183849685ef0f6c2bb42f585ea0bdc17c866085eb18c417a863a81ff1a6c07f81c0893f14fc2a4853288df08ec16441d380d6074a22bc5550ab6081c2a7427b84f6156a226c1e504a510fe1a88694887b094c21b42978d8a1bec05841af80b206ba14ac297052910ee14b8293087d10c604b845e8083150c2c9807f008106561d88194884b0e4419a4031802200c409a4295852a10f21f2c297088d033e06780d4870300441f380bc86e7000c016436d81221412041c08501061b7a06ac44d01aa116a189c3dd05990a7614884e88443088419e4033853a00ca03bc32f00ed0bce1a7864080c30d3c03042a386e211ba0f7c37b039609b40f7404183ae0102036c06d01210a861f481be832b0a5c0ca429f854210fc14f843c85430a841518476832b0a541c040b3893e12840ca80b2851b0de41b9870b0625065e0cb828c85db0db417642eb8876109206dc1e501b509ee13d855484af0b3412b80bc85a7105c338401f8036007c05e42a9859e1c3c0e387408467079432940db863a0d4406d82f301060c74169838505d60dd41b783e48217042c1194131829e04bc225813082fb05f4139425b85220aa412d43e58cea09da1e0c2ad078106660cc842d0552025c33b843083e707cc266435b86b60d7402d422d845a1b621aac4d308ad069626782b1033e13041eb81c100d60f94359835503491b6e337827286870d0c34a46d7803a0582368c6d7037d1b3e1c383d7084d1b36139827904ba07c400e80bc8c7305d40e143bd855e0ac40d083bc881b0a44206446f86ea0de423745c38836030c05b435586e618e218dc4cd06360ac41f2404980c6012218dc3d5059908b60e7831a81770d540464041808208b405d820b0e790ade19b85c308120adc10a45b585ae0d641a0404b80ca095200cc04b0b6a006413b46b986b2121a2e2c3590e05167e16b8359067a0ed4381459787ba070a219c175086516361c386bc8b0f164413f837104e513be27785288b030d4c34a440388060a8413240d984de03622bbc38b047d0dde1ac872285db0ddc1b98379062e1d6c2cb42d581960fa439940db86a207942bb40ad85aa036c17640ab8b0e1602054c0a9015a02ac2e240a989b202a42cf445d855a11722c3c587015e02a42c64669854a19a235bc6cb09ad1ad612081d488af19bc13b4451814601f21c0c45108ae0a4c1c046ad802a03ea267c3d50591090e29c82430869112e00d80fa8893131415584ce85bf0d3c16f81190679073608d81cc813f03140c0809e84b3013c02b8258832311240c8844a8cd30ab42464639833e061a17dc66905f618e2349c06b04b11a1e1eb87108cff046c24b431386e60ddc189446f826e0c6a21dc43b012e11ba33bc4070ced19ee1ac86d88c6b0c9c252c3450729127630d863f021a18d2241c6c30c86125a227c49d068a1292224c449032306440cc844e884b1094237417f832205fa03cc0790149085616b8482838b08540e244cd87ba0b220acc06b02b1102616b84cc86c70f541b142db86961b3a0d2c1a505b50e061c08408841b071c1064675803e1a4a335c08501060b62309c149021113a615e82890496082c115407787161cac38786b909d101b6036807704e507ce1ee81f30b1114ae1aa869489730e1438a448386b21b641a0834f0cf1051e1a4861281170cfc19d814706cd0086010826f0d16022a172c2e50665111613f83ac87970d2c295429b853612e21e4c3c9019a1ab2183c30709690d8e1c682af06c60f2a09bc13703f1069e0a481a68103111404084828cc702e400c80b68cbf007c00d80ba8cbb0d3c04645f780de0282110c33f0266090c11045dd869e046c09945bd833e1d822d9c009000a021a2c5c4850102111a119c233067916261ee81be886f10dc2b5458586aa09522c1c415080a1d222bfc20b06ae1b8a0efc1df053e099229cc34f02360cfa297c0c50169049603181250b0914b61a686d88307036c0c144d989b215fa295c2d105e1147602c810489b3024c35b84d8841b074413b41c58462071410644a780ce016a24cc1370cf5060e0e5818288cb02f405042fd86060bf221bc563040215ca191c3230b050a3624c8191094d065e0cb8498833b0674146421b886e02042324217842e175210cc21b0bba08642c5421b843608542c4430f848e1bdc187800b03fd146e2ad853b021e14ba0c6c18d018a061a278c4c9063113be28d810f0a3912ae27884ab09f9027e03c809e8957044427743198632) (ReplayFast.packedGroup 6 0x60c3a0402b8056051a0c1c69700b21a720bec17d095d050e12e837106ea0cbc3a0825f06f20e1c1d38279076a060c0a141a985c61c6a0c6c3b5045d035605e80b900de12fa067c0d501a2033c2564133876a056c35086b3026505ce19785b6829b154c2ac82870a2504561c282d10cfe046c0f481150ea605a40a686e5031a05cc03d83c48183105c20a84070ce603020d3c3050df504de0c086f281d704dc24c80ea834b01641f541a3892e15f20d0c3250656132a00ec011003a00ba0cdc02f00d20b320ccc13f0d21065630984b50d21062e0fe81fb00a60fb20c3c23d016105fe2e785cb040217320bec15308d503ae12282ca81530f3c26e8201015217fc05480eb0b7505de2d9827482cf0d2c159416182a611a20aac0ef08d104e62d9820c82630ed40e140e183ba11da01fc00f00660b840708329072205dc19b803f0992156a01fc34d007e00b413d8457039e07841f1873f0a5903861c8800f02ee03841c882e1066e0c9c33340e187220a0a007c327001d025e1a6820f047a08aa007c0e1001e0e4c20a8405012d003e09886cf001d047638b86f5023a0032098c39101c20b840ba828481c3003c1c882e107ba109c19b817509ad037609881550635025e04b8495055609f204bc7490919003e00782e10066007c07d80dd01c2002c04b834f05be190c19f4131899a18f434383bc823f058415f409781ee003a019c32702720e4c21084170262047c1bf8097088e00cc1f283b280670fe41a682e1068e11cc234811b02ce00cc2454167869a16341cb8484812f04e42238393082e0fcc2398471012e05fa098c139026212541c9842107f2105433982e102ce11cc0d883bf029e0d5c2fe81cd05be112a0b3c393082e11a41f28412826304e41c9841707e605f4238817f012e111a019c0d3006606dc0b3813082fb0bac23a41738236061a0b0c11d0ea504e6193813882bf17dc13b413b890a0e5c2234139823e04ec1c38139069a1a1424a413b88760e4c24284170802162c13340c1836a030437e403d823610bc121803d033504e609d844102760e4c20a867302be111c2458199036a10b409c847082bf0e4c20b841308d104ee08f813b069a0acc097839102ea02242c584d482770e4c20b837f02760ecc08f83dd069a1a5421d413b868e11a2092c11b090e0d740c3411f88fa0a5431a411984e605f431b8270822b0b7410840a38b7a069201cc3dd04ad003e0078121023e028c08a81250232067c0d18039046904660078121023e028c08a8119024900e601c80b9017a01bc1d0411987ae0d3c1e183ff023209041b5833a82330d3c1eb87270e59045608a812107220d641b0812502ea0462092c12107220f5c3514115801e048408f80a3072204540d0819f02ea0adc08cc00f0722184c19881190352166a08ac3d7022a0f341e886ab0d620da415a874b0e0e058435e41198662046208fc3d70722047c190838d06b20b5c07183cd08120cf41db85b88147048405181250276003c2298395001e057c130844f08620a2a092c12502ca028c097829f072905961a2847c82bf0f5c0cf81478236062c38e40a38242057c1c68147072204941eb846901de028c2388447012e05d4300415f8722003c198812508d203bc0ba861c828f04841c88432827711f423c84a48273063c1ab8458825f0e1c3b44125801e123a090c32d092a160c1c941198c26146a08ac175037903ce0a681c081cf11bc16640c186ae11fa059c35f0a61020e1ba808304ed01e61eb8694806b05d42824031814a102c23e400f816600c41c8800f006a1be419a82f9045a030201ac6f907960cd40f581e305a20be41a58079006a056c09d815f071e00e437f800c806302cc26284850726105c2008031096e0f2c0eb826480c302941ca40318722003c0b882d10df20be41e5834b070a039c01580310d7a0cd4345875502d605b40308125017a07bc38483030db1039e37c82f90a6a0f2a059c34b070a0acc05984850d2a0f5c060c48b08fa1254126825a8167098c1a58385056612dc1e581d7098a17e2052c469069211f203cc3630e1a19ea007c3cb001e13141c984170802075c024c593090900d60ba84d8803b019c09a400f88fa0e4401a800f098a0e4c20e83fd082e0fcc1a982d107961be417c824d01e6075c00e8335025e0824238811503ea05941bb8494801f003c2454035801e0df42628393082e122c2238469028e11f2007c00f07ba12e41c8807900921b540ba8469088e11f401a84e280f3003c1ee800f072218e2022c5430909003e1c883cb0df214f4007804502e207940eb834b05a200dc07380b300621532022c2f9045a0cd201bc11b0441003e0d383cb0a7a00741c880e70242075c37c82d1098a0e1402287550d1605ac0528403035a0c2c18181710dc602cc0ca81c9043e12a437682b90cae168431686550c0619641ca800f0182087409c8036808b0f2c0f1848305a214f40798119008a19bc1c8827302e60f9c2ab4045872214f408c82d101e60f2c0f1817304de003433781a7003a039c37c82f9066a005c179807902da1534022853e85e709bc0f1838505fa1b8c109854900ae11420d3c3cb0a7a069c00ec2f3003a17720d3c425034e08b229ec6f907960be41c8853582e2056c26cc01702d9109621286f8871f046403041ad871e06b2262c31d0df1))) (q (q (ReplayFast.packedGroup 6 0x1432009c045004602f41ed803f007212f402280130082007407880e8803b00e41a7801c8073008c022803907b600fc1c5850d0186032c14880b509b602042bc4023802206b40098039007e004425183db04a601040f6838b074e002401182370cd215e2022c3e70836143201fc03f097a00b421186d5000617a408385e3021a179a01fc0c1008a0c7401f8490808b128c01c804a8027004c2e180448097094c06b4023814a10da009c0130846004c251804b00461a34009804b07b61d1413983fb05d20232025c177002600e425183db00960fec13c404b8082028a009c06d04f2012c009841b0109028e0fd843c810b00e433485f481030a9422e406d802e01b4286407188ce03442214013809603042a58733016206e4183849f002e030402587330372152c0588307093e09e400980708097032c022c0db0a1900e61ed82c9010204bc1ed8081059a039c251825500a2036c01c84c1008a0104084849f073e1aa42c380e104f101161ed8081059a039c251825501b600e4260811901ee075424f8117032a028c10a403989460f6c18980e70072012c05c4039810200e404284a307b6130405380dd0d0e0112053c4cd018e1abc18940398102128c1ed8279007212e4366408189460f6c040831301ce029c02580bc814f02041ed80e70626133425183830566130401881c100de0f240158687014d020625180810126032c0278057058d020625183db010201040f680b3013217ba059c08907b60402040c0810d8a08e4162408181120f6c05980810203066c27d40b38166132428640b389460f6c08080170eaa041c06b81f703161304059410187b6066c21b403d89ca00f426f40f18b6203be10d80ef0e0903a62c585c881c30b9c19940db802e0f9c13c40d78d120f8c25040d58446094a069c1fb03fa002c28e40c185ee12441ed82f7020201a4309813d037902b609c81f8814b0c1435f80b0813b05040cc409b8136027430681130c1d0276087810d0c21026e30486070222182a038c07104f1021e03b808681331c140ed80e0812f01dc0304095860e02b2045c0750121021e16781728107003c2494079818a04da030c32f0ead017e2c584f2809b118418f845e809309141234045899a0c4c15886ef0e0d010619781b0807f07dc0b4403d821e138201dc2f505f500de20d875904ed00ce10384f4806302e43318065010d00ae06682ba803f004406a400f801e1214149801f08e200ac2398031091619c420b841f08421004203840f07f2012401b8033007a00ec153828904620af201dc099052601341fa803b0cd900f606b805f053100ce019800f005619c420b84010092075c25d801f08e611c40c9815107c100ee14381c5057900de018828b091500c6090803306960e1435e402b8066007c090802b00620f5c1c2835906ca17141c680e8806300ac090800f090a0a4c0198751028e0182015c12107ae12e4019401f80660b4400f8539048610d41ab802b092a00f438684bb055a058a015c01f006600dc07882d106960e4435c8491021604040348171033e0f5c015401f80660df400f8671083200ec370803080770df40208030803f00fc019834b092a01e4168800f090a0a4c338873b082e02942008407009201140eb807f079600ec00f80b7012a027404d83f7023a0d6c1058097011501e601982d10696122c0608670807f003c09d4033801e12142478671082e10040ef803f08f9003e019848b001e11f41968393083e103c152829a806704841ea800f06fa19c420c8033091e12e40184033801e11f41be81650815003e1c88083069a003c02080790a5605e2007c083091e003c24a8033070e0e441ef8426806700cc1c8834d070e0acc06d8393082a1014339808308e60e441e08743025211c41ab8491090e05e2019c033010704540b0849503ca12ec0698393082a19cc20b8407010610ac0b3847303220ab43a183ef06ae063c08d8717023e025432f4191892a0f04238416186a2010434a403b84a200ea069c1e507ca12ec0698394822b122c0f284bb081a1cd4125820b0d1d034e0f284bb01a612541d88393082a19cc20b8407055a1d0c2bf8288806700cc24740d387ca01041a1873a80830774169848501a60f540c8848b076a100420380490082075c2348413091e0b6c18e8393083e103c0e640d387aa0f5c2458473088e034c01f81b3091e1a94238811502c1077601f848f05a208cc18e83d503ba122a06dc49301b600fc24741dd876a0e4c20f840f082e101c01f848f03ca0736152829c8393040403440e986960f1c1248679054603a200ec423003905e6247815501ee056c239816102f218520dbc3b50da204c2043c2270b0a1bba038c089010e01c413840698a7600bc0348053009e07e4004808f0bc901a603486330a7618c410080170c5d01a6034853a815b02b433e41b5874a19320d8c38b074d059e1c2816683170b9c0f64183866e1ada0b4c183074a062c0b484bd0ad5062e0c581fb001206b6048850c8307060c0c581fb00120244287418382d212f42b641698be60e942f84147870a0f5c35d412587160eaa08dc35707761b8c105828e807b0b440f4811b086a14e4274875302d2122401e8124806f0d4c1688037079501de03b835303560b3c197838b0e821a5c02c814b03f21caa03bc38b065e0b3c2b08077038e) (ReplayFast.packedGroup 6 0x1ac42c08332801f020c046834b01060f6c08580830056004c007839d004a09bc13484d30b820b5c05b80dd05da05ac0e781c70e7e06141a0402b8106012c06a802507c60e042e185090a1e0814285400f810600942ca83e30702156c2a8800f00550096041800b05c9008e05e803f0dad002e025800b0026094c05d84cf07b60e940e1400b8026008c005832f006a0e941ed808d036e14ac269836c8047002c01a8013074a0f6c1c58569039e070c0df813f004609ac0368111004a16cc04f86bf0299009605c8181018a016c02481ae80470f6c00983a5071600d40058569061a0bfc01181c304ee023403683790256049c01280ec804706dc34a400b806a004c1d283db009e014c023826f0ad2069c0e781f9015a002c34a81bf004601b405c81450a65011e00983a5006a011c030804f0125011e0298569041a07e201ac01300630e941ed86d5038500ae2ad82050aa9006e2b782870ae9001600280310b15001603f800501ae0f7405e82cb00ca133406c806d044e004402384b30006020c1d281d301fe0c62002c07f017a0f7400d805300c6070401a8005005500d61ee807f017a006c0318638803701fc05b80bd00f2006c06180110069006e05e83dd00da01bc1c0868301ae02f41ee81b9074a0e7406c801b0632184c0848149021a0dd40758728803703dc00d8351008d01e603f80b7018e035c1ee81c10d62057406c82bb014e0fc2037c1f3002605d2036c1c301c2018c09681b680d715f410c851880bb149429082050a5100c60258082805300c40f1831d00520e2c18e81f905520164074403184da09a40a1402987161c3c39582cf05da02541da874501b9003e18e800f00ba0e2c2c8844d0d3e00a4035800f00da0b643358031044a02f2036c05d00da0c74007838b06220c5c0a580e880db003c02e838b063a0dd43a283b507a61a7c10f8311062e038c11e814b0d9100a602e802904760c74007838b0b22096415a40298d3e0174035800f07160c7401481f105da039a014c02900da017403c806f002501e618e805d001e0e2c2c880ce80df09bc134822300ba01ac18e800f0716165405d80f105da036c079807d00de024a036c05d00d60c74007838b00d900a602e806b063a003c1c5802900db01b400983db04d20bb407984d304460382037c05501d213c2014c029043e149c28882870a4501b618e805d001e0e2c2c880d504b201ac050800700de1b6c01480cf0d2a0e8c28f406b863a0174007838b0b22079c129405d80d605d402e406b889a1b2a02ec05d00d5003e007844d0341003e18e800f00960302007c325001d0176014850502f60c74222826f0052141403680290a0a030c02e80310a8a023a036c1e50b7d01761128323016a0172035c0290aad01a628784ff021e1402030c0170a09017e07b84ef00e213b200ec0df0039003e00784d080bb003c23140398022009c01c404588da054c25840338e7e02c42244031800e0d5200fc30106160372002c0450062017c00f806d0066007c02e84c30d7e002c00281d100c20e2407a8319061e04243484061808a017435f800500161b14019801f09860e94197830d01f205b2019c09d00ba0ac4157805b00c6007c02f8045006209fc261806d0d8a1afc0058009000a1cc404080b500d200cc07a806080d3011413f805d00be007c018806d0d7e1cc4362811509860e9419784f301ee01aa00fc05d055e0ac400f809d094d007e022805f022a00c413f84c300d20e94211859d07ce05fc00f83cb00d703bc04c4069808a004402f811500ba0abc018827f09860ebc211859d00d200b41f38001000a020410980b50152086c10b843880d301ac03c8207040216ac313812300d101e608d811f040a169c091862280d701ac03c82030c8e188409185a480f3194431481230b5901ae2d4864b0246189202fc045022a09fc08b81ec806703dc04480330e0a03bc195853680bb00c41ec82ca8063017c022827f0e621a0404482c1016208f41c4805d0e5e00c403c833901b9017e035804507120b0402f805d017e044c11380fa822714bc127406b808a017c08c80bc80bf130c1c4804505820174058806b04fe017c1f484c90a1e140c2c584ab02261a64276405f808a09fc1d2805e80d708f403583ff02b1017e264805e823f187c09185a281030204232411d8a2a0a1c2af411b8c920814322403389fa00cc27c4119858201940c38254822f0d2c39740c981921262075c0c901d503b606480ec822b03240ce411181920c22086c0c90519042e0648426821303242dc41078192126a080c0c90ebd03ee06482c281e7032438c40f1819206ea072c0c901c903a6064870a81cf03240e540df8192037a070c0c907710376064837a81b7032439c842881b3032415940d781921da2068c16f01970e0428240c981920e141c1818281930e0c0ba40c182de1112059c6170daa14da04cc0890c3202642e340a78712020a036c06d09d502960a080f280e7032403940a38846005c17840858dc20cca040c0c5018e1cca036c3a50ad101a60da864e809709fc00940458822004c0b7403980721ab2020c3db0b2a01040e1813d00d2011425e8027021e1782022c3db05421412020c3db054217b201fc229017202f403780d880731a9c09a402382ae04c200ec73901f5004e1ed803f0082004c38d80910846)) (q (ReplayFast.packedGroup 5 0x2c0448281000a006c2eb84f50b3a13242e882050ba9006e041801300320e941ce8003001602241408005003613f4101820709ee13e411c80c90116025c012401b81060e942ce84c90036176c10385d88037080c10085de8033020c001800b0112004c14080050032172c279859d0992173410085ce8033020c001800b0112004c1408005002e13ca005c0830006004c140800f07b6035c1c0800b0b2e162439781d30596033400c85690042008a00cc2450d8e1412005c0190106003c0018013050200141d2872f0036170c1c0800b003a01dc012c00f00060cac23d848103b2141a00ec00b06561d5c247401b81060e04001801307b600843aa802301fe12aa00cc0830026170c1d283810a1d003e251808280170c9424840038106003c009800b074a0e74001826907b6006402c869d014a011c18a40198106004c005800f0032021c00183db0a56134c048839d04d200741d2801701d201a200cc083001e004c00583a5073a000c00c80910126001c02a805702061a7438940198106003c001801300160e941ce804b0106005c134801b0d3a071c36080590032143c19580290065006600c80e90345006e17682d701b9003e041865d0106002c0098003002e0e941ce8269020e003c18c8019873e037c07e400f8016006c01f814f01e20d2c04180030026002c00b83a507c601741ce8269020e003c00c826f009603dc038805f004a00f200dc0830016004c0018017074a0e7413481e501ee006c11180f10069006e0418013001e000c134826f00160e741d283e303ca03dc00d80170096041c02e80710632017c01e814f004b02bc02680b28037005c02180630069002e0418003011a002c17280408017020c00585948007020c00980030062020c001800b00260e94007804b004a08dc00d8569039e07f40fd8057001202840a6401b8106000c005804b07b6006c19940258106004c001800b074a012c1ed8297066615a400dc43f04a5000e041800f0096006c00883e7005a132401786d50b3a108c001800100a2013c050810304ee0dd4177865d013601c405580250656117a012c6230c520804313401b801e00dc01584eb039e02b41228057004a057c00d403f8106012c1294025801e015c12e807b004a1afc27540258036073c2858025040e08142ae40258ace08042b6400f804a0e042e1850f0702170c007803f0a0d011e04183db01ca03fa01fc3810056170c103850a803701ac01f80470036145a023c207023900fe2ba82070ac900d608383188057020c1ed804b0216094a012c08300960f6c0058025010a094a012c08300260e041ed83a50016003c2b481fd0386) (q (ReplayFast.packedGroup 4 0x24403a80030eb2004401180dd05ae002c04880090002001c0498055000600d4008804300460fa402b8075001a04141b38101001d0046005809100ea0024003809300ae01541f480350186003400d8021020a0d9c0ff8189001f00ec019854c801b12f4005c0cb001a141400883e7005e005c01684c9009e000400580a1064601240c6810a801b000c0098047011216bc0018013008e162a001c027001e155c00181ab073e0054022800c8007003c00e863f093a000c069804a801f009c2ab800f005200ac00c833306de0d4c051402780420064014800f8062009c0108019076a00dc2ab863f0022003c30d813502aa00fa013c0310042006401e855700ce009c0088040806300c402682370cc9013601884c70096034c0e4404b83ee196a022c3730089012622d824d08a9011600285568007000c022404780060342021c00300e501060018132807f000c0be403d8006069201cc0030d4100de0928082806b0b5404140338006065a018c411010500ae1d6808280530f6404140258736020a011c399010500861c58082803b000c0ad401b8752020a00cc23f0105004e13f8082801f00e407b400b8aaa00b40178001009e023c2f5400582de000e041800f0006004c14080050016022400c80170d16024427340198106004c00c83a50006) (ReplayFast.packedGroup 1 0xa002c3ac80930122015400380750002000c00f81048007002c04980910002000c005875900ea009406e800d007206a40b640018016)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok12147 : (runProg 5 (evenMask 217) (s12147,get4 s12147 0) p12147).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2676 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2682 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2746 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2949 := (m.upC 56 1 [57, 58] (by decide))
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
  have Z2953 := (m.upC 56 1 [57, 24] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z4301 := (m.poolC true [25, 55] [2] 0 0 (by decide))
  have Z4302 := (m.poolC true [25, 55] [2] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  intro h4 h26 h28 h30 h56 h64 h76 h80 h84 h90 h91 h94 h100 h107 h109 h110 h117 h120
  have u4 := negOk (f:=f) (i:=4) (fun eq => h4 ((cell (p:=z) (x:=3) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u53 := (R u117 Z2719 117)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u3 := (R (R (R (R Z4301 u26 26) u56 56) u90 90) u120 120)
  have u67 := (R (R (R (R Z4302 u26 26) u56 56) u90 90) u120 120)
  have u5 := (R (R (R (R Z4303 u26 26) u56 56) u90 90) u120 120)
  have u69 := (R (R (R (R Z4304 u26 26) u56 56) u90 90) u120 120)
  have u12 := (R (R (R (R (R Z4796 u26 26) u56 56) u76 76) u90 90) u120 120)
  have u20 := (R (R (R (R (R Z5085 u26 26) u56 56) u84 84) u90 90) u120 120)
  have u27 := (R (R (R (R (R Z5324 u26 26) u56 56) u90 90) u91 91) u120 120)
  have u36 := (R (R (R (R (R Z5360 u26 26) u56 56) u90 90) u100 100) u120 120)
  have u43 := (R (R (R (R (R Z5387 u26 26) u56 56) u90 90) u107 107) u120 120)
  have u45 := (R (R (R (R (R Z5394 u26 26) u56 56) u90 90) u109 109) u120 120)
  have u11 := (R u43 (R u27 (R u12 Z503 12) 27) 43)
  have u41 := (R u57 (R u45 (R u43 Z2095 43) 45) 57)
  have u44 := (R u43 (R u36 (R u12 Z2251 12) 36) 43)
  have u59 := (R u57 (R u43 (R u27 Z3034 27) 43) 57)
  have u61 := (R u62 (R u57 (R u45 Z3130 45) 57) 62)
  have u125 := (R u126 (R u121 (R u117 Z3155 117) 121) 126)
  have good : Claims4 f s12147 := ⟨⟨⟨⟨⟨(R u65 Z21 65),(R u36 Z1819 36),Z3708,(R Z7310 u28 28)⟩,⟨(R u12 Z453 12),(R (R (R Z2290 u76 76) u100 100) u107 107),(R (R Z5376 u26 26) u90 90),(R u12 Z453 12)⟩,⟨(R u27 (R u20 Z926 20) 27),Z2643,(R (R Z6751 u4 4) u11 11),(R u27 (R u20 Z926 20) 27)⟩,⟨Z1485,(R u62 (R u57 Z2971 57) 62),Z6887,Z1485⟩⟩,⟨⟨(R u65 Z70 65),Z1957,Z3864,Z7541⟩,⟨(R (R Z647 u69 69) u109 109),(R u62 Z2367 62),Z5550,(R (R Z647 u69 69) u109 109)⟩,⟨Z1076,(R u20 Z2670 20),(R (R Z6786 u4 4) u80 80),Z1076⟩,⟨Z1588,Z3115,(R Z6992 u28 28),Z1588⟩⟩,⟨⟨Z293,(R u71 Z2018 71),(R (R Z4945 u26 26) u90 90),(R Z7694 u28 28)⟩,⟨(R u7 Z720 7),Z2485,(R (R Z5771 u56 56) u120 120),(R u7 Z720 7)⟩,⟨(R u71 Z1165 71),(R (R u117 Z2771 117) u125 125),(R Z6815 u4 4),(R u71 Z1165 71)⟩,⟨(R (R Z1656 u80 80) u94 94),(R (R (R Z3234 u59 59) u61 61) u64 64),(R Z7074 u80 80),(R (R Z1656 u80 80) u94 94)⟩⟩,⟨⟨(R u71 Z361 71),(R (R Z2131 u107 107) u109 109),(R (R Z5048 u56 56) u120 120),(R Z7753 u28 28)⟩,⟨(R u65 Z847 65),Z2560,(R Z6718 u4 4),(R u65 Z847 65)⟩,⟨(R (R Z1234 u84 84) u120 120),(R u117 Z2866 117),(R Z6858 u4 4),(R (R Z1234 u84 84) u120 120)⟩,⟨Z1743,Z3333,(R (R Z7205 u11 11) u28 28),Z1743⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R u36 Z1839 36) u44 44),Z3737,(R Z7400 u80 80)⟩,⟨(R (R Z489 u76 76) u90 90),(R (R u45 (R Z2316 u41 41) 45) u61 61),(R (R Z5397 u26 26) u90 90),(R (R Z489 u76 76) u90 90)⟩,⟨(R (R (R Z968 u67 67) u84 84) u91 91),Z2647,(R (R Z6757 u4 4) u11 11),(R (R (R Z968 u67 67) u84 84) u91 91)⟩,⟨(R (R Z1496 u94 94) u125 125),(R u121 Z3045 121),Z6895,(R (R Z1496 u94 94) u125 125)⟩⟩,⟨⟨(R (R (R Z189 u67 67) u76 76) u100 100),Z1969,Z3875,Z7559⟩,⟨Z653,(R u45 Z2404 45),Z5586,Z653⟩,⟨Z1114,(R u20 Z2681 20),(R (R Z6791 u4 4) u80 80),Z1114⟩,⟨(R Z1601 u91 91),Z3119,Z7017,(R Z1601 u91 91)⟩⟩,⟨⟨(R Z297 u69 69),(R u71 Z2023 71),Z4966,Z7710⟩,⟨(R u71 Z748 71),(R (R Z2503 u80 80) u110 110),(R (R Z5851 u56 56) u120 120),(R u71 Z748 71)⟩,⟨(R u71 Z1172 71),(R u62 Z2792 62),(R (R Z6835 u4 4) u44 44),(R u71 Z1172 71)⟩,⟨(R u65 Z1692 65),Z3257,(R Z7091 u44 44),(R u65 Z1692 65)⟩⟩,⟨⟨(R u71 Z367 71),Z2164,(R (R (R (R Z5205 u26 26) u56 56) u90 90) u120 120),(R Z7768 u28 28)⟩,⟨(R u65 Z854 65),Z2605,(R Z6732 u4 4),(R u65 Z854 65)⟩,⟨(R u121 Z1280 121),(R u121 Z2949 121),(R Z6864 u4 4),(R u121 Z1280 121)⟩,⟨Z1757,Z3384,(R (R Z7244 u11 11) u44 44),Z1757⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R u117 Z1903 117),Z3763,(R Z7442 u80 80)⟩,⟨(R (R (R (R Z543 u67 67) u76 76) u91 91) u107 107),(R u62 (R u45 Z2351 45) 62),(R (R (R (R Z5409 u26 26) u56 56) u90 90) u120 120),(R (R (R (R Z543 u67 67) u76 76) u91 91) u107 107)⟩,⟨(R u20 Z977 20),Z2660,(R (R Z6764 u4 4) u80 80),(R u20 Z977 20)⟩,⟨(R u27 Z1554 27),Z3071,Z6924,(R u27 Z1554 27)⟩⟩,⟨⟨(R (R (R Z193 u76 76) u84 84) u100 100),(R u7 Z1981 7),Z3882,(R Z7590 u28 28)⟩,⟨(R Z676 u30 30),Z2437,(R (R Z5644 u56 56) u120 120),(R Z676 u30 30)⟩,⟨(R Z1126 u94 94),(R (R Z2714 u84 84) u120 120),(R Z6799 u4 4),(R Z1126 u94 94)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R u62 Z3191 62),(R (R Z7049 u11 11) u44 44),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩⟩,⟨⟨(R u71 Z321 71),Z2071,Z5002,Z7725⟩,⟨(R u12 Z771 12),(R u121 (R u117 Z2538 117) 121),(R (R Z5866 u56 56) u120 120),(R u12 Z771 12)⟩,⟨(R u20 Z1187 20),(R u126 Z2815 126),(R (R Z6841 u4 4) u28 28),(R u20 Z1187 20)⟩,⟨(R u65 Z1700 65),(R Z3261 u125 125),Z7145,(R u65 Z1700 65)⟩⟩,⟨⟨(R u65 Z422 65),(R Z2183 u110 110),(R (R (R (R Z5337 u26 26) u56 56) u90 90) u120 120),(R u65 Z422 65)⟩,⟨Z897,Z2611,(R Z6737 u4 4),Z897⟩,⟨(R (R (R Z1442 u84 84) u90 90) u91 91),(R u121 Z2956 121),(R Z6872 u4 4),(R (R (R Z1442 u84 84) u90 90) u91 91)⟩,⟨(R Z1761 u100 100),Z3572,(R (R Z7274 u11 11) u44 44),(R Z1761 u100 100)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z1931,Z3860,(R Z7523 u28 28)⟩,⟨(R u45 Z615 45),(R u62 Z2360 62),Z5516,(R u45 Z615 45)⟩,⟨(R u117 Z1056 117),Z2664,(R Z6777 u4 4),(R u117 Z1056 117)⟩,⟨(R u27 Z1566 27),Z3103,(R (R Z6936 u28 28) u80 80),(R u27 Z1566 27)⟩⟩,⟨⟨Z287,(R u71 Z2010 71),Z4926,(R Z7595 u28 28)⟩,⟨(R (R (R Z702 u80 80) u94 94) u110 110),(R Z2451 u109 109),Z5732,(R (R (R Z702 u80 80) u94 94) u110 110)⟩,⟨(R u7 Z1148 7),(R u117 Z2746 117),(R Z6807 u4 4),(R u7 Z1148 7)⟩,⟨Z1637,(R u126 (R (R (R Z3210 u94 94) u110 110) u125 125) 126),Z7061,Z1637⟩⟩,⟨⟨(R u71 Z332 71),(R (R Z2081 u100 100) u120 120),Z5036,(R Z7740 u28 28)⟩,⟨(R u1 Z823 1),(R u121 Z2547 121),(R Z6713 u4 4),(R u1 Z823 1)⟩,⟨(R Z1229 u84 84),(R u117 Z2862 117),(R (R Z6845 u4 4) u28 28),(R Z1229 u84 84)⟩,⟨(R u36 Z1723 36),(R u126 Z3302 126),Z7153,(R u36 Z1723 36)⟩⟩,⟨⟨(R u65 Z430 65),(R Z2188 u110 110),(R (R Z5366 u26 26) u90 90),(R u65 Z430 65)⟩,⟨(R Z913 u84 84),Z2623,(R Z6743 u4 4),(R Z913 u84 84)⟩,⟨(R (R (R Z1446 u76 76) u84 84) u90 90),(R u121 Z2963 121),(R (R Z6878 u4 4) u44 44),(R (R (R Z1446 u76 76) u84 84) u90 90)⟩,⟨(R (R (R Z1813 u67 67) u100 100) u107 107),Z3619,(R (R Z7297 u28 28) u80 80),(R (R (R Z1813 u67 67) u100 100) u107 107)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u36 Z1821 36),Z3713,(R Z7353 u28 28)⟩,⟨Z473,(R (R (R Z2292 u76 76) u100 100) u107 107),(R (R Z5377 u26 26) u90 90),Z473⟩,⟨(R (R (R Z964 u67 67) u84 84) u91 91),Z2644,(R (R Z6753 u4 4) u11 11),(R (R (R Z964 u67 67) u84 84) u91 91)⟩,⟨Z1487,(R u126 (R u121 Z2992 121) 126),(R Z6891 u28 28),Z1487⟩⟩,⟨⟨(R u65 Z71 65),Z1962,Z3866,Z7544⟩,⟨(R (R Z649 u69 69) u109 109),(R u62 Z2368 62),(R (R Z5569 u56 56) u120 120),(R (R Z649 u69 69) u109 109)⟩,⟨Z1088,(R u20 Z2675 20),(R (R Z6787 u4 4) u80 80),Z1088⟩,⟨Z1589,Z3116,Z7009,Z1589⟩⟩,⟨⟨(R Z294 u69 69),(R u71 Z2019 71),(R (R Z4946 u26 26) u90 90),(R Z7695 u28 28)⟩,⟨(R u71 Z742 71),Z2497,(R (R Z5787 u56 56) u120 120),(R u71 Z742 71)⟩,⟨(R u71 Z1167 71),Z2772,(R Z6816 u4 4),(R u71 Z1167 71)⟩,⟨(R (R Z1658 u80 80) u94 94),Z3246,(R Z7075 u80 80),(R (R Z1658 u80 80) u94 94)⟩⟩,⟨⟨(R u71 Z363 71),Z2136,(R (R Z5054 u56 56) u120 120),(R Z7760 u28 28)⟩,⟨(R u65 Z849 65),Z2590,(R (R Z6721 u4 4) u28 28),(R u65 Z849 65)⟩,⟨Z1235,Z2868,(R (R Z6859 u4 4) u44 44),Z1235⟩,⟨Z1746,Z3337,(R (R Z7211 u11 11) u44 44),Z1746⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z1871,Z3739,(R Z7409 u80 80)⟩,⟨(R (R Z490 u76 76) u90 90),(R (R u45 (R Z2318 u41 41) 45) u61 61),(R (R (R (R Z5400 u26 26) u56 56) u90 90) u120 120),(R (R Z490 u76 76) u90 90)⟩,⟨(R (R Z969 u67 67) u91 91),Z2648,(R (R Z6759 u4 4) u11 11),(R (R Z969 u67 67) u91 91)⟩,⟨(R (R Z1497 u94 94) u125 125),(R u121 Z3046 121),Z6896,(R (R Z1497 u94 94) u125 125)⟩⟩,⟨⟨(R (R (R Z190 u67 67) u84 84) u100 100),(R Z1971 u110 110),Z3876,(R Z7578 u28 28)⟩,⟨Z654,(R u43 Z2407 43),Z5616,Z654⟩,⟨Z1115,(R u36 (R u20 Z2682 20) 36),(R Z6793 u4 4),Z1115⟩,⟨(R Z1602 u91 91),Z3120,Z7020,(R Z1602 u91 91)⟩⟩,⟨⟨(R Z298 u69 69),Z2030,Z4978,Z7713⟩,⟨(R u71 Z749 71),(R (R Z2504 u80 80) u110 110),(R (R Z5854 u56 56) u120 120),(R u71 Z749 71)⟩,⟨(R u71 Z1174 71),(R u126 (R u117 Z2803 117) 126),(R Z6837 u4 4),(R u71 Z1174 71)⟩,⟨(R u65 Z1694 65),(R Z3258 u125 125),(R Z7129 u28 28),(R u65 Z1694 65)⟩⟩,⟨⟨(R u71 Z370 71),Z2166,(R (R Z5300 u56 56) u120 120),(R Z7808 u44 44)⟩,⟨(R u65 Z856 65),Z2607,(R (R Z6733 u4 4) u80 80),(R u65 Z856 65)⟩,⟨(R (R Z1282 u90 90) u91 91),(R u121 Z2951 121),(R (R Z6865 u4 4) u44 44),(R (R Z1282 u90 90) u91 91)⟩,⟨Z1758,Z3390,(R (R Z7252 u11 11) u28 28),Z1758⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z1919 u69 69) u109 109),Z3830,(R Z7491 u28 28)⟩,⟨(R (R (R (R Z544 u67 67) u76 76) u91 91) u107 107),(R u62 (R u45 Z2354 45) 62),(R (R (R (R Z5415 u26 26) u56 56) u90 90) u120 120),(R (R (R (R Z544 u67 67) u76 76) u91 91) u107 107)⟩,⟨(R u20 Z983 20),Z2661,(R (R Z6769 u4 4) u28 28),(R u20 Z983 20)⟩,⟨Z1555,(R (R (R Z3092 u44 44) u59 59) u64 64),Z6925,Z1555⟩⟩,⟨⟨Z247,(R u7 Z1984 7),Z3883,(R Z7592 u28 28)⟩,⟨Z683,(R (R Z2448 u107 107) u109 109),Z5646,Z683⟩,⟨(R Z1127 u94 94),(R (R (R Z2715 u84 84) u100 100) u120 120),(R (R Z6802 u4 4) u44 44),(R Z1127 u94 94)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R u62 (R (R Z3194 u30 30) u61 61) 62) u64 64),Z7054,(R (R (R Z1629 u28 28) u30 30) u64 64)⟩⟩,⟨⟨(R u71 Z322 71),(R (R Z2077 u100 100) u120 120),Z5006,(R Z7733 u28 28)⟩,⟨Z774,(R u121 Z2541 121),(R (R Z5872 u56 56) u120 120),Z774⟩,⟨(R u20 Z1193 20),(R u126 Z2816 126),(R (R Z6842 u4 4) u28 28),(R u20 Z1193 20)⟩,⟨(R u65 Z1701 65),(R u126 Z3291 126),Z7146,(R u65 Z1701 65)⟩⟩,⟨⟨(R u65 Z424 65),(R Z2185 u110 110),(R (R (R (R Z5349 u26 26) u56 56) u90 90) u120 120),(R u65 Z424 65)⟩,⟨Z909,Z2612,(R (R Z6738 u4 4) u28 28),Z909⟩,⟨(R (R (R Z1443 u76 76) u90 90) u91 91),(R u121 Z2957 121),(R (R Z6874 u4 4) u44 44),(R (R (R Z1443 u76 76) u90 90) u91 91)⟩,⟨(R Z1764 u100 100),Z3591,(R Z7276 u11 11),(R Z1764 u100 100)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z1937,Z3861,(R (R Z7527 u28 28) u44 44)⟩,⟨Z628,(R u62 Z2362 62),Z5519,Z628⟩,⟨(R u117 Z1058 117),Z2665,(R (R Z6779 u4 4) u80 80),(R u117 Z1058 117)⟩,⟨Z1581,Z3105,(R Z6938 u80 80),Z1581⟩⟩,⟨⟨Z288,(R u71 Z2012 71),(R (R Z4939 u26 26) u90 90),(R Z7596 u28 28)⟩,⟨(R (R Z703 u94 94) u110 110),(R (R Z2453 u107 107) u109 109),(R (R Z5735 u56 56) u120 120),(R (R Z703 u94 94) u110 110)⟩,⟨(R u71 Z1158 71),(R (R u117 Z2766 117) u125 125),(R (R Z6808 u4 4) u28 28),(R u71 Z1158 71)⟩,⟨Z1650,Z3231,Z7063,Z1650⟩⟩,⟨⟨(R u71 (R (R Z333 u67 67) u69 69) 71),(R (R Z2082 u100 100) u120 120),(R (R Z5039 u56 56) u120 120),(R (R Z7750 u28 28) u44 44)⟩,⟨(R u65 Z840 65),(R u121 Z2548 121),(R Z6715 u4 4),(R u65 Z840 65)⟩,⟨(R (R Z1230 u84 84) u120 120),(R u117 Z2863 117),(R (R Z6846 u4 4) u28 28),(R (R Z1230 u84 84) u120 120)⟩,⟨(R u36 Z1724 36),(R u126 Z3303 126),Z7156,(R u36 Z1724 36)⟩⟩,⟨⟨(R u65 Z431 65),(R (R (R u43 (R Z2210 u41 41) 43) u44 44) u59 59),(R (R Z5367 u26 26) u90 90),(R u65 Z431 65)⟩,⟨(R (R Z914 u84 84) u90 90),Z2632,(R (R Z6744 u4 4) u44 44),(R (R Z914 u84 84) u90 90)⟩,⟨Z1461,(R (R u121 Z2964 121) u125 125),(R (R Z6879 u4 4) u44 44),Z1461⟩,⟨(R (R (R Z1815 u67 67) u100 100) u107 107),Z3620,(R Z7299 u80 80),(R (R (R Z1815 u67 67) u100 100) u107 107)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R u36 Z1824 36),Z3716,(R Z7359 u28 28)⟩,⟨Z484,(R (R Z2294 u76 76) u100 100),(R (R (R (R Z5379 u26 26) u56 56) u90 90) u120 120),Z484⟩,⟨(R (R Z966 u67 67) u84 84),Z2645,(R (R (R Z6754 u4 4) u11 11) u28 28),(R (R Z966 u67 67) u84 84)⟩,⟨Z1490,(R u126 (R u121 Z2996 121) 126),Z6893,Z1490⟩⟩,⟨⟨Z87,Z1963,Z3868,Z7547⟩,⟨(R (R Z650 u69 69) u109 109),(R u45 (R u43 Z2402 43) 45),(R (R Z5574 u56 56) u120 120),(R (R Z650 u69 69) u109 109)⟩,⟨Z1105,(R u36 (R u20 Z2676 20) 36),(R (R Z6788 u4 4) u80 80),Z1105⟩,⟨Z1594,Z3117,Z7011,Z1594⟩⟩,⟨⟨(R Z295 u69 69),(R u71 Z2021 71),(R (R Z4947 u26 26) u90 90),Z7705⟩,⟨(R u71 Z745 71),(R Z2501 u110 110),(R (R Z5840 u56 56) u120 120),(R u71 Z745 71)⟩,⟨(R u71 Z1169 71),(R u62 Z2789 62),(R (R Z6829 u4 4) u28 28),(R u71 Z1169 71)⟩,⟨(R u1 Z1666 1),Z3255,(R Z7077 u80 80),(R u1 Z1666 1)⟩⟩,⟨⟨(R u71 Z364 71),(R (R Z2157 u41 41) u44 44),(R (R Z5198 u26 26) u90 90),(R (R Z7763 u28 28) u44 44)⟩,⟨(R u65 Z851 65),Z2598,(R Z6729 u4 4),(R u65 Z851 65)⟩,⟨(R u57 (R u27 Z1248 27) 57),Z2869,(R Z6860 u4 4),(R u57 (R u27 Z1248 27) 57)⟩,⟨Z1755,Z3372,(R (R Z7217 u11 11) u28 28),Z1755⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u69 69),(R (R Z1894 u5 5) u53 53),Z3760,(R Z7412 u80 80)⟩,⟨(R (R Z492 u76 76) u90 90),(R (R u45 (R Z2320 u41 41) 45) u61 61),(R (R Z5402 u26 26) u90 90),(R (R Z492 u76 76) u90 90)⟩,⟨(R u20 Z971 20),Z2649,(R (R (R Z6760 u4 4) u11 11) u44 44),(R u20 Z971 20)⟩,⟨(R (R Z1498 u94 94) u125 125),(R u121 Z3055 121),Z6918,(R (R Z1498 u94 94) u125 125)⟩⟩,⟨⟨(R (R (R (R Z191 u67 67) u76 76) u84 84) u100 100),(R Z1975 u110 110),Z3880,(R Z7588 u28 28)⟩,⟨Z657,(R u45 (R u43 Z2413 43) 45),(R (R Z5635 u56 56) u120 120),Z657⟩,⟨Z1118,(R u36 (R u20 Z2686 20) 36),(R Z6795 u4 4),Z1118⟩,⟨(R Z1604 u91 91),Z3121,Z7029,(R Z1604 u91 91)⟩⟩,⟨⟨(R u7 (R (R Z317 u3 3) u5 5) 7),(R u36 Z2041 36),(R (R Z4988 u56 56) u120 120),(R Z7714 u44 44)⟩,⟨(R u71 Z751 71),(R (R Z2506 u80 80) u110 110),(R (R Z5860 u56 56) u120 120),(R u71 Z751 71)⟩,⟨(R u71 Z1175 71),(R u126 (R u117 Z2806 117) 126),(R (R Z6839 u4 4) u28 28),(R u71 Z1175 71)⟩,⟨(R u65 Z1695 65),(R Z3259 u125 125),(R Z7130 u28 28),(R u65 Z1695 65)⟩⟩,⟨⟨(R u65 Z415 65),Z2171,(R (R Z5304 u56 56) u120 120),(R u65 Z415 65)⟩,⟨Z859,Z2608,(R Z6734 u4 4),Z859⟩,⟨(R (R (R u27 (R Z1364 u11 11) 27) u28 28) u59 59),(R u121 Z2953 121),(R Z6867 u4 4),(R (R (R u27 (R Z1364 u11 11) 27) u28 28) u59 59)⟩,⟨(R Z1759 u100 100),Z3458,(R (R Z7255 u11 11) u28 28),(R Z1759 u100 100)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z1925,Z3858,(R Z7512 u28 28)⟩,⟨Z599,(R u62 (R u45 Z2356 45) 62),(R (R (R (R Z5416 u26 26) u56 56) u90 90) u120 120),Z599⟩,⟨Z1023,Z2662,(R Z6771 u4 4),Z1023⟩,⟨Z1557,(R (R (R Z3093 u28 28) u59 59) u64 64),Z6927,Z1557⟩⟩,⟨⟨Z267,(R u7 Z1987 7),Z3885,(R (R Z7593 u28 28) u44 44)⟩,⟨(R (R Z700 u80 80) u110 110),(R (R Z2449 u107 107) u109 109),Z5652,(R (R Z700 u80 80) u110 110)⟩,⟨(R Z1128 u94 94),(R (R (R Z2717 u84 84) u100 100) u120 120),(R Z6803 u4 4),(R Z1128 u94 94)⟩,⟨(R (R Z1630 u30 30) u64 64),(R u126 Z3201 126),(R Z7058 u28 28),(R (R Z1630 u30 30) u64 64)⟩⟩,⟨⟨(R u71 Z330 71),(R (R Z2079 u100 100) u120 120),(R (R Z5009 u56 56) u120 120),(R Z7736 u28 28)⟩,⟨(R u12 Z777 12),(R u121 Z2542 121),(R Z6130 u28 28),(R u12 Z777 12)⟩,⟨Z1210,(R u126 Z2818 126),(R (R Z6843 u4 4) u28 28),Z1210⟩,⟨(R u65 Z1703 65),(R u126 Z3293 126),Z7147,(R u65 Z1703 65)⟩⟩,⟨⟨(R u65 Z427 65),Z2186,(R (R Z5351 u26 26) u90 90),(R u65 Z427 65)⟩,⟨(R (R Z911 u84 84) u90 90),Z2619,(R Z6740 u4 4),(R (R Z911 u84 84) u90 90)⟩,⟨(R (R (R (R Z1444 u76 76) u84 84) u90 90) u91 91),(R u121 Z2961 121),(R Z6875 u4 4),(R (R (R (R Z1444 u76 76) u84 84) u90 90) u91 91)⟩,⟨Z1765,Z3613,(R (R Z7287 u11 11) u44 44),Z1765⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z1940,Z3862,(R Z7529 u28 28)⟩,⟨Z631,(R u62 Z2364 62),(R (R Z5539 u56 56) u120 120),Z631⟩,⟨(R u117 Z1067 117),Z2666,(R (R Z6780 u4 4) u80 80),(R u117 Z1067 117)⟩,⟨Z1582,Z3107,(R Z6939 u80 80),Z1582⟩⟩,⟨⟨Z289,(R u71 Z2013 71),(R (R Z4941 u26 26) u90 90),(R Z7649 u28 28)⟩,⟨(R (R (R Z704 u80 80) u94 94) u110 110),(R (R Z2475 u44 44) u64 64),Z5736,(R (R (R Z704 u80 80) u94 94) u110 110)⟩,⟨(R u71 Z1161 71),(R (R u117 Z2767 117) u125 125),(R Z6811 u4 4),(R u71 Z1161 71)⟩,⟨(R Z1654 u94 94),(R (R (R Z3232 u59 59) u61 61) u64 64),(R Z7068 u80 80),(R Z1654 u94 94)⟩⟩,⟨⟨(R u7 Z338 7),(R u121 Z2117 121),Z5041,(R Z7751 u28 28)⟩,⟨(R u65 Z843 65),(R u121 (R u117 Z2550 117) 121),(R (R Z6716 u4 4) u80 80),(R u65 Z843 65)⟩,⟨(R (R Z1231 u84 84) u120 120),(R u117 Z2864 117),(R Z6856 u4 4),(R (R Z1231 u84 84) u120 120)⟩,⟨(R u36 Z1726 36),(R u126 Z3306 126),Z7158,(R u36 Z1726 36)⟩⟩,⟨⟨Z436,(R (R (R u43 (R (R Z2212 u11 11) u41 41) 43) u44 44) u59 59),(R (R (R (R Z5370 u26 26) u56 56) u90 90) u120 120),Z436⟩,⟨(R Z915 u90 90),Z2640,(R Z6746 u4 4),(R Z915 u90 90)⟩,⟨(R (R Z1469 u30 30) u61 61),(R u62 (R u57 Z2966 57) 62),(R Z6881 u4 4),(R (R Z1469 u30 30) u61 61)⟩,⟨(R (R (R Z1816 u67 67) u100 100) u107 107),Z3656,(R Z7300 u80 80),(R (R (R Z1816 u67 67) u100 100) u107 107)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R u36 Z1830 36),Z3735,(R Z7398 u80 80)⟩,⟨(R (R Z487 u76 76) u90 90),(R u45 Z2310 45),(R (R Z5381 u26 26) u90 90),(R (R Z487 u76 76) u90 90)⟩,⟨(R (R (R Z967 u67 67) u84 84) u91 91),Z2646,(R (R Z6756 u4 4) u11 11),(R (R (R Z967 u67 67) u84 84) u91 91)⟩,⟨(R (R Z1495 u94 94) u125 125),(R u126 (R u121 Z2997 121) 126),Z6894,(R (R Z1495 u94 94) u125 125)⟩⟩,⟨⟨(R (R (R Z188 u67 67) u76 76) u84 84),Z1966,Z3874,Z7550⟩,⟨(R (R Z651 u69 69) u109 109),(R u45 Z2403 45),Z5580,(R (R Z651 u69 69) u109 109)⟩,⟨Z1106,(R u36 Z2680 36),(R (R Z6790 u4 4) u80 80),Z1106⟩,⟨(R Z1600 u91 91),Z3118,Z7014,(R Z1600 u91 91)⟩⟩,⟨⟨(R Z296 u69 69),(R u71 Z2022 71),(R (R (R (R Z4949 u26 26) u56 56) u90 90) u120 120),Z7707⟩,⟨(R u71 Z746 71),(R (R Z2502 u80 80) u110 110),Z5846,(R u71 Z746 71)⟩,⟨(R u71 Z1171 71),(R u62 Z2790 62),(R Z6832 u4 4),(R u71 Z1171 71)⟩,⟨(R u65 Z1689 65),Z3256,(R Z7085 u28 28),(R u65 Z1689 65)⟩⟩,⟨⟨(R u71 Z366 71),(R (R Z2159 u41 41) u44 44),(R (R Z5201 u26 26) u90 90),(R (R Z7764 u28 28) u44 44)⟩,⟨(R u65 Z853 65),Z2602,(R (R Z6731 u4 4) u11 11),(R u65 Z853 65)⟩,⟨(R u121 Z1279 121),(R Z2876 u120 120),(R Z6861 u4 4),(R u121 Z1279 121)⟩,⟨Z1756,Z3382,(R (R Z7223 u11 11) u44 44),Z1756⟩⟩⟩,⟨⟨⟨Z35,(R u117 Z1900 117),Z3762,(R Z7421 u80 80)⟩,⟨(R (R (R Z541 u67 67) u76 76) u107 107),(R (R u45 (R Z2321 u41 41) 45) u61 61),(R (R (R (R Z5405 u26 26) u56 56) u90 90) u120 120),(R (R (R Z541 u67 67) u76 76) u107 107)⟩,⟨(R u20 Z974 20),Z2658,(R (R Z6762 u4 4) u11 11),(R u20 Z974 20)⟩,⟨Z1553,(R (R Z3069 u91 91) u107 107),(R Z6922 u28 28),Z1553⟩⟩,⟨⟨(R (R (R (R Z192 u67 67) u76 76) u84 84) u100 100),(R Z1976 u110 110),Z3881,(R Z7589 u28 28)⟩,⟨Z663,Z2435,(R (R Z5640 u56 56) u120 120),Z663⟩,⟨(R Z1124 u94 94),Z2694,(R (R Z6796 u4 4) u28 28),(R Z1124 u94 94)⟩,⟨(R Z1605 u91 91),Z3123,(R (R Z7043 u11 11) u28 28),(R Z1605 u91 91)⟩⟩,⟨⟨(R u71 Z320 71),Z2058,Z4990,Z7716⟩,⟨(R u12 Z770 12),(R u121 Z2535 121),(R (R Z5861 u56 56) u120 120),(R u12 Z770 12)⟩,⟨Z1182,(R u126 (R u117 Z2807 117) 126),(R (R Z6840 u4 4) u28 28),Z1182⟩,⟨(R u65 Z1698 65),(R Z3260 u125 125),(R Z7132 u28 28),(R u65 Z1698 65)⟩⟩,⟨⟨(R u65 Z418 65),Z2177,(R (R Z5327 u26 26) u90 90),(R u65 Z418 65)⟩,⟨(R u20 Z877 20),Z2610,(R Z6735 u4 4),(R u20 Z877 20)⟩,⟨(R (R (R (R Z1441 u76 76) u84 84) u90 90) u91 91),(R u121 Z2955 121),(R Z6869 u4 4),(R (R (R (R Z1441 u76 76) u84 84) u90 90) u91 91)⟩,⟨(R Z1760 u100 100),Z3519,(R (R Z7268 u11 11) u44 44),(R Z1760 u100 100)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z1928,Z3859,Z7520⟩,⟨(R u45 Z609 45),(R u62 (R u45 Z2358 45) 62),Z5511,(R u45 Z609 45)⟩,⟨(R (R Z1049 u5 5) u53 53),Z2663,(R Z6774 u4 4),(R (R Z1049 u5 5) u53 53)⟩,⟨(R u27 Z1560 27),(R (R (R (R Z3094 u28 28) u44 44) u59 59) u64 64),(R Z6932 u80 80),(R u27 Z1560 27)⟩⟩,⟨⟨(R Z270 u5 5),(R u71 Z2007 71),(R (R Z4921 u26 26) u90 90),(R Z7594 u28 28)⟩,⟨(R (R (R Z701 u80 80) u94 94) u110 110),(R (R Z2450 u107 107) u109 109),Z5710,(R (R (R Z701 u80 80) u94 94) u110 110)⟩,⟨(R u7 Z1143 7),(R (R (R Z2718 u84 84) u100 100) u120 120),(R Z6804 u4 4),(R u7 Z1143 7)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R u126 Z3204 126),Z7060,(R (R (R Z1632 u28 28) u30 30) u64 64)⟩⟩,⟨⟨(R u71 Z331 71),(R Z2080 u120 120),Z5010,(R Z7738 u28 28)⟩,⟨Z778,(R u121 (R u117 Z2544 117) 121),(R Z6562 u28 28),Z778⟩,⟨Z1222,Z2825,(R (R (R Z6844 u4 4) u28 28) u44 44),Z1222⟩,⟨Z1712,(R u126 Z3294 126),Z7150,Z1712⟩⟩,⟨⟨(R u65 Z428 65),(R Z2187 u110 110),(R (R Z5363 u26 26) u90 90),(R u65 Z428 65)⟩,⟨(R (R Z912 u84 84) u90 90),Z2620,(R Z6741 u4 4),(R (R Z912 u84 84) u90 90)⟩,⟨(R (R (R Z1445 u76 76) u84 84) u91 91),(R u121 Z2962 121),(R Z6876 u4 4),(R (R (R Z1445 u76 76) u84 84) u91 91)⟩,⟨(R u43 (R u36 Z1773 36) 43),Z3616,(R Z7293 u80 80),(R u43 (R u36 Z1773 36) 43)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z1951,Z3863,Z7539⟩,⟨(R Z646 u69 69),(R u62 Z2365 62),(R (R Z5548 u56 56) u120 120),(R Z646 u69 69)⟩,⟨(R Z1070 u69 69),(R u36 Z2669 36),(R (R (R Z6783 u4 4) u28 28) u80 80),(R Z1070 u69 69)⟩,⟨Z1583,Z3114,(R Z6941 u80 80),Z1583⟩⟩,⟨⟨Z291,(R u71 Z2016 71),(R (R Z4942 u26 26) u90 90),(R (R Z7693 u28 28) u44 44)⟩,⟨(R u7 Z719 7),(R (R Z2480 u44 44) u64 64),(R (R Z5751 u56 56) u120 120),(R u7 Z719 7)⟩,⟨(R u71 Z1163 71),(R (R u117 Z2770 117) u125 125),(R (R Z6814 u4 4) u44 44),(R u71 Z1163 71)⟩,⟨(R (R Z1655 u80 80) u94 94),(R (R (R Z3233 u59 59) u61 61) u64 64),(R (R Z7072 u28 28) u80 80),(R (R Z1655 u80 80) u94 94)⟩⟩,⟨⟨(R u7 Z344 7),(R u121 Z2119 121),(R (R Z5044 u56 56) u120 120),(R Z7752 u28 28)⟩,⟨(R u65 Z845 65),(R u121 (R u117 Z2551 117) 121),(R Z6717 u4 4),(R u65 Z845 65)⟩,⟨(R (R Z1233 u84 84) u120 120),(R u117 Z2865 117),(R Z6857 u4 4),(R (R Z1233 u84 84) u120 120)⟩,⟨Z1729,(R Z3315 u120 120),Z7165,Z1729⟩⟩,⟨⟨Z440,Z2280,(R (R Z5372 u26 26) u90 90),Z440⟩,⟨(R (R Z916 u84 84) u90 90),Z2642,(R (R Z6750 u4 4) u11 11),(R (R Z916 u84 84) u90 90)⟩,⟨(R (R Z1470 u30 30) u61 61),(R u62 (R u57 Z2970 57) 62),(R Z6884 u11 11),(R (R Z1470 u30 30) u61 61)⟩,⟨(R (R Z1817 u67 67) u107 107),Z3670,(R Z7302 u80 80),(R (R Z1817 u67 67) u107 107)⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p12147 ok12147)
