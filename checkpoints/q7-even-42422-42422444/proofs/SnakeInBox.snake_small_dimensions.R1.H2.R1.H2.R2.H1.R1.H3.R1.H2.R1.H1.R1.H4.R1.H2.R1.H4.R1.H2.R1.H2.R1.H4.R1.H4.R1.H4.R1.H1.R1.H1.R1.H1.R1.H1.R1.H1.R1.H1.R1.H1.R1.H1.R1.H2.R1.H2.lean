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
private def s34584 : Store4 := (node (node (node (node (node (node (lf 155659) (lf 3244383) (lf 7969876226739257507860) (lf 155659)) (node (lf 6778298373) (lf 116553870278680) (lf 6778298373) (lf 6778298373)) (node (lf 927853687049044106) (lf 105557948629046) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 16644907236) (lf 134704134160464) (lf 16644907236) (lf 16644907236))) (node (node (lf 42334217707533) (lf 6039994379) (lf 114361557975072) (lf 42334217707533)) (node (lf 97318390243469) (lf 954848888547098652) (lf 97318390243469) (lf 97318390243469)) (node (lf 6107619411) (lf 954865381221662778) (lf 6107619411) (lf 6107619411)) (node (lf 8121147447) (lf 1044917586049695766) (lf 8121147447) (lf 8121147447))) (node (node (lf 10403111059) (lf 125353386082358) (lf 7969885249331675054128) (lf 10403111059)) (node (lf 16644571321) (lf 1144008871808172072) (lf 16644571321) (lf 16644571321)) (node (lf 104576584825607806998102042) (lf 1117004865827602504) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 1157564758855778496) (lf 108864000294982) (lf 1157564758855778496) (lf 1157564758855778496))) (node (node (lf 10478164982626875818004) (lf 15435874315) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 14161584323) (lf 94564040228908) (lf 14161584323) (lf 14161584323)) (node (lf 13134568226422340206628) (lf 1008922871206723668) (lf 13134568226422340206628) (lf 13134568226422340206628)) (node (lf 3506477) (lf 936825693675978764) (lf 3506477) (lf 3506477)))) (node (node (node (lf 1335435) (lf 3228009) (lf 7305658333195195957270) (lf 1335435)) (node (lf 56628540137507) (lf 1026937269984591896) (lf 56628540137507) (lf 56628540137507)) (node (lf 130306155323533) (lf 589878) (lf 130306155323533) (lf 130306155323533)) (node (lf 1941733) (lf 1103509465208782916) (lf 1941733) (lf 1941733))) (node (node (lf 7527046286980976582794) (lf 1026906483658555403) (lf 8560081973902582349860) (lf 7527046286980976582794)) (node (lf 7449468971) (lf 918820090991411228) (lf 7449468971) (lf 7449468971)) (node (lf 119311307415701) (lf 8412670162993851039802) (lf 119311307415701) (lf 119311307415701)) (node (lf 141303956299993) (lf 90169080578080) (lf 141303956299993) (lf 141303956299993))) (node (node (lf 116558232961156) (lf 12885426187) (lf 1044942878038360132) (lf 116558232961156)) (node (lf 104466155454634) (lf 1026922976333217832) (lf 104466155454634) (lf 104466155454634)) (node (lf 69825364451415) (lf 737352) (lf 69825364451415) (lf 69825364451415)) (node (lf 3326221) (lf 999906878543347780) (lf 3326221) (lf 3326221))) (node (node (lf 6375596059) (lf 1008892084880637976) (lf 6375596059) (lf 6375596059)) (node (lf 117111747289283) (lf 954857684640268332) (lf 117111747289283) (lf 117111747289283)) (node (lf 61029942616135) (lf 123151745499222) (lf 61029942616135) (lf 61029942616135)) (node (lf 3522871) (lf 7305793435686459179020) (lf 3522871) (lf 3522871)))) (node (node (node (lf 13221568645) (lf 3473785) (lf 8191327228716233981974) (lf 13221568645)) (node (lf 1400875) (lf 1035951066443415576) (lf 1400875) (lf 1400875)) (node (lf 7449731143) (lf 1144030862041055286) (lf 7449731143) (lf 7449731143)) (node (lf 140203773452495) (lf 1044912088491556876) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 1433735) (lf 327691) (lf 8560289139485441769508) (lf 1433735)) (node (lf 91880723694654925561987088) (lf 8412670146501176623132) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 48934106603593) (lf 139650460008506) (lf 48934106603593) (lf 48934106603593)) (node (lf 1007725) (lf 891802895300214820) (lf 1007725) (lf 1007725))) (node (node (lf 86871553228934) (lf 1026932871938015243) (lf 7969885257028256448574) (lf 86871553228934)) (node (lf 140200686117039) (lf 13690830888) (lf 140200686117039) (lf 140200686117039)) (node (lf 53332689952801) (lf 8486457149184428113996) (lf 53332689952801) (lf 53332689952801)) (node (lf 3522841) (lf 5534689831825006821388) (lf 3522841) (lf 3522841))) (node (node (lf 53330676293661) (lf 918828887084204056) (lf 53330676293661) (lf 53330676293661)) (node (lf 56630151028807) (lf 8412670155297269645356) (lf 56630151028807) (lf 56630151028807)) (node (lf 135805324288199) (lf 17046683734) (lf 135805324288199) (lf 135805324288199)) (node (lf 3211591) (lf 6051225691885624573972) (lf 3211591) (lf 3211591)))) (node (node (node (lf 79174032212100) (lf 3506559) (lf 747687700647411744) (lf 79174032212100)) (node (lf 26941055131661) (lf 85767947091996) (lf 26941055131661) (lf 26941055131661)) (node (lf 53331750395921) (lf 1035953265466703926) (lf 53331750395921) (lf 53331750395921)) (node (lf 2007251) (lf 1044916486538067988) (lf 2007251) (lf 2007251))) (node (node (lf 11879456905) (lf 102263909990454) (lf 8191327237512327004198) (lf 11879456905)) (node (lf 12550824099) (lf 123155772080156) (lf 12550824099) (lf 12550824099)) (node (lf 53332287234073) (lf 123158187999296) (lf 53332287234073) (lf 53332287234073)) (node (lf 141304358756543) (lf 1071947979906990118) (lf 141304358756543) (lf 141304358756543))) (node (node (lf 85232590957989897477251082) (lf 136348502523990) (lf 8560226107782356140102) (lf 85232590957989897477251082)) (node (lf 141300197744825) (lf 139646433181736) (lf 141300197744825) (lf 141300197744825)) (node (lf 6778806307) (lf 8486511192379956658252) (lf 6778806307) (lf 6778806307)) (node (lf 3162407) (lf 8781316788803793485836) (lf 3162407) (lf 3162407))) (node (node (lf 11476967587) (lf 442392) (lf 11476967587) (lf 11476967587)) (node (lf 57729796874311) (lf 125355869110316) (lf 57729796874311) (lf 57729796874311)) (node (lf 57731273498665) (lf 136354475212896) (lf 57731273498665) (lf 57731273498665)) (node (lf 3375445) (lf 7674584206371291693076) (lf 3375445) (lf 3375445))))) (node (node (node (node (lf 548899) (lf 3408225) (lf 7674755343157132083220) (lf 548899)) (node (lf 94569074278532) (lf 589848) (lf 94569074278532) (lf 94569074278532)) (node (lf 44535388921869) (lf 1008911876090232886) (lf 44535388921869) (lf 44535388921869)) (node (lf 16040878251) (lf 666609718919331852) (lf 16040878251) (lf 16040878251))) (node (node (lf 81000834017446539126980612) (lf 1105944) (lf 936856480001851424) (lf 81000834017446539126980612)) (node (lf 792728653582860428) (lf 1026906483658768412) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 14295916691) (lf 1026922976333332538) (lf 14295916691) (lf 14295916691)) (node (lf 7986798679) (lf 747682209665957914) (lf 7986798679) (lf 7986798679))) (node (node (lf 14161240211) (lf 442379) (lf 8191327243009885143088) (lf 14161240211)) (node (lf 16644571321) (lf 116553870131240) (lf 16644571321) (lf 16644571321)) (node (lf 6241869853) (lf 1035944469373550664) (lf 6241869853) (lf 6241869853)) (node (lf 3260675) (lf 122058139828318) (lf 3260675) (lf 3260675))) (node (node (lf 86321998758028) (lf 16644137080) (lf 86321998758028) (lf 86321998758028)) (node (lf 15235342531) (lf 1144008871808253996) (lf 15235342531) (lf 15235342531)) (node (lf 128108474425541) (lf 1144030862041104468) (lf 128108474425541) (lf 128108474425541)) (node (lf 3309873) (lf 828753600296828940) (lf 3309873) (lf 3309873)))) (node (node (node (lf 1597603) (lf 3285391) (lf 7305703369191469744150) (lf 1597603)) (node (lf 127005338427555) (lf 1144030862041055256) (lf 127005338427555) (lf 127005338427555)) (node (lf 1062963875027697804) (lf 112156226453558) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 15906676909) (lf 1103509466953613406) (lf 15906676909) (lf 15906676909))) (node (node (lf 385035) (lf 3624206347) (lf 972878685588357156) (lf 385035)) (node (lf 11879702699) (lf 1026906483658915868) (lf 11879702699) (lf 11879702699)) (node (lf 1098995421161226388) (lf 1026922976333447226) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 141303956185305) (lf 107761266884640) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 30238247673875) (lf 123154362794056) (lf 1044943977549987910) (lf 30238247673875)) (node (lf 1564735) (lf 12885426216) (lf 1564735) (lf 1564735)) (node (lf 105785658223678075989245982) (lf 15033172040) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (node (lf 3260687) (lf 972886380290703430) (lf 3260687) (lf 3260687))) (node (node (lf 10671579287) (lf 1116978477548142616) (lf 10671579287) (lf 10671579287)) (node (lf 117111747289221) (lf 1116987273641525292) (lf 117111747289221) (lf 117111747289221)) (node (lf 56631493189671) (lf 136347495645270) (lf 56631493189671) (lf 56631493189671)) (node (lf 3522875) (lf 8560181039900245147660) (lf 3522875) (lf 3522875)))) (node (node (node (lf 11074183301) (lf 3219847) (lf 101165404782618) (lf 11074183301)) (node (lf 10994520702001000833034) (lf 15301640216) (lf 10994520702001000833034) (lf 10994520702001000833034)) (node (lf 14966989007) (lf 126450683002934) (lf 14966989007) (lf 14966989007)) (node (lf 974947) (lf 738671711876317204) (lf 974947) (lf 974947))) (node (node (lf 1695919) (lf 94561624227851) (lf 891813892429758502) (lf 1695919)) (node (lf 106114751783085) (lf 85767947468828) (lf 106114751783085) (lf 106114751783085)) (node (lf 66526963769431) (lf 1144019866924679232) (lf 66526963769431) (lf 66526963769431)) (node (lf 2105589) (lf 1044925282631090212) (lf 2105589) (lf 2105589))) (node (node (lf 48929945346069) (lf 116554273030155) (lf 7674737355146901635140) (lf 48929945346069)) (node (lf 864796144299262110) (lf 1008922871206674472) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 12986944727638820388896) (lf 112156226535500) (lf 12986944727638820388896) (lf 12986944727638820388896)) (node (lf 3375389) (lf 6124985642184786214924) (lf 3375389) (lf 3375389))) (node (node (lf 87046201075363972919820312) (lf 1008900880973791256) (lf 87046201075363972919820312) (lf 87046201075363972919820312)) (node (lf 98531217821735768226848774) (lf 1008900880974135340) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 135805726941383) (lf 15033172058) (lf 135805726941383) (lf 135805726941383)) (node (lf 3342663) (lf 7305604288900155785236) (lf 3342663) (lf 3342663)))) (node (node (node (lf 9664798854) (lf 105562176487435) (lf 1044925280483049504) (lf 9664798854)) (node (lf 26941055082509) (lf 1144000075715117084) (lf 26941055082509) (lf 26941055082509)) (node (lf 12396644407632502292496) (lf 1144040757645852726) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 2023603) (lf 738672811387944982) (lf 2023603) (lf 2023603))) (node (node (lf 1204243) (lf 112155286749195) (lf 999900283755282474) (lf 1204243)) (node (lf 20669939732) (lf 126454307012636) (lf 20669939732) (lf 20669939732)) (node (lf 136904298930389) (lf 126456722931776) (lf 136904298930389) (lf 136904298930389)) (node (lf 140203773386943) (lf 936842190108885034) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 6862900449933387776138) (lf 737291) (lf 8560262138778398425162) (lf 6862900449933387776138)) (node (lf 1153027620231119024) (lf 15301640232) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 15369789603) (lf 9371972922318135263308) (lf 15369789603) (lf 15369789603)) (node (lf 3326247) (lf 6125012663782550487052) (lf 3326247) (lf 3326247))) (node (node (lf 12013854883) (lf 102260353220632) (lf 12013854883) (lf 12013854883)) (node (lf 57730333745221) (lf 136350985551916) (lf 57730333745221) (lf 57730333745221)) (node (lf 66527500738633) (lf 136354743648356) (lf 66527500738633) (lf 66527500738633)) (node (lf 3490133) (lf 7305658332095684329492) (lf 3490133) (lf 3490133))))) (node (node (node (node (lf 1204357) (lf 3375461) (lf 8191327227616722354196) (lf 1204357)) (node (lf 1026915284114751620) (lf 112155958018072) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 59928820162573) (lf 1116998268757737526) (lf 59928820162573) (lf 59928820162573)) (node (lf 130857723248810) (lf 134702523662358) (lf 130857723248810) (lf 130857723248810))) (node (node (lf 112711552868493) (lf 837755296490422283) (lf 999917870841004064) (lf 112711552868493)) (node (lf 1062946280693858444) (lf 8412553052910864777244) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 12544200349672429731908) (lf 1144016568389795898) (lf 12544200349672429731908) (lf 12544200349672429731908)) (node (lf 16712130791) (lf 882790198487318554) (lf 16712130791) (lf 16712130791))) (node (node (lf 46731190542357) (lf 102263910219834) (lf 972881985465417790) (lf 46731190542357)) (node (lf 32439015923739) (lf 126450682740776) (lf 32439015923739) (lf 32439015923739)) (node (lf 6241820749) (lf 6040502344) (lf 6241820749) (lf 6241820749)) (node (lf 3449251) (lf 891817188951375934) (lf 3449251) (lf 3449251))) (node (node (lf 10537304204) (lf 774704900767711256) (lf 10537304204) (lf 10537304204)) (node (lf 1613893) (lf 102266124582956) (lf 1613893) (lf 1613893)) (node (lf 128108474179749) (lf 9150593983432754987092) (lf 128108474179749) (lf 128108474179749)) (node (lf 3424565) (lf 7969759128750899150860) (lf 3424565) (lf 3424565)))) (node (node (node (lf 2483134469) (lf 3359091) (lf 1044936278686892054) (lf 2483134469)) (node (lf 126455515504774) (lf 704536) (lf 126455515504774) (lf 126455515504774)) (node (lf 5436465227) (lf 13690830902) (lf 5436465227) (lf 5436465227)) (node (lf 1648378493358686254) (lf 738667313829806092) (lf 1648378493358686254) (lf 1648378493358686254))) (node (node (lf 1187975) (lf 116553870016523) (lf 7969876235535350530084) (lf 1187975)) (node (lf 11745452199) (lf 918820091930968092) (lf 11745452199) (lf 11745452199)) (node (lf 48934106488855) (lf 1144016568389943354) (lf 48934106488855) (lf 48934106488855)) (node (lf 9445854497302812360920) (lf 118756383326240) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 47832447000599) (lf 1105992) (lf 999913478834339920) (lf 47832447000599)) (node (lf 69823350956087) (lf 5771952168) (lf 69823350956087) (lf 69823350956087)) (node (lf 123160269275294) (lf 1117018059967332424) (lf 123160269275294) (lf 123160269275294)) (node (lf 3195157) (lf 999910177078231114) (lf 3195157) (lf 3195157))) (node (node (lf 14966579351) (lf 4832165912) (lf 14966579351) (lf 14966579351)) (node (lf 954875284410613892) (lf 8265060173910305767468) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 108203214782563847118798918) (lf 1117015860944044118) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3408193) (lf 5682272796012252938260) (lf 3408193) (lf 3408193)))) (node (node (node (lf 1105927) (lf 3441021) (lf 828753601236353050) (lf 1105927)) (node (lf 11611234467) (lf 17046683672) (lf 11611234467) (lf 11611234467)) (node (lf 16040714443) (lf 123151745499190) (lf 16040714443) (lf 16040714443)) (node (lf 1007699) (lf 101165002981396) (lf 1007699) (lf 1007699))) (node (node (lf 3288473613) (lf 94564040146951) (lf 999900283486847014) (lf 3288473613)) (node (lf 97318457409680) (lf 1116978477548617756) (lf 97318457409680) (lf 97318457409680)) (node (lf 66526426882073) (lf 954868679890862144) (lf 66526426882073) (lf 66526426882073)) (node (lf 2089087) (lf 855775197792813094) (lf 2089087) (lf 2089087))) (node (node (lf 1261056275853262868) (lf 14227767307) (lf 7969930296323065118788) (lf 1261056275853262868)) (node (lf 1144019871287591070) (lf 1117009263874179112) (lf 1144019871287591070) (lf 1144019871287591070)) (node (lf 141302345441489) (lf 1117004865827684428) (lf 141302345441489) (lf 141302345441489)) (node (lf 3522845) (lf 7010429357724455305228) (lf 3522845) (lf 3522845))) (node (node (lf 1335331) (lf 105557411676184) (lf 1335331) (lf 1335331)) (node (lf 1035941177349128326) (lf 1008900880974168108) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 9076870068535266394278) (lf 15435874394) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3342667) (lf 101165002129428) (lf 3342667) (lf 3342667)))) (node (node (node (lf 221195) (lf 9328574488) (lf 972868784883023904) (lf 221195)) (node (lf 11068262641749675245580) (lf 7822194192156302082076) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 123159329751244) (lf 864793387868880954) (lf 123159329751244) (lf 123159329751244)) (node (lf 1108019663920054450) (lf 101165137199126) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 5570207763) (lf 5771804683) (lf 936849889374634032) (lf 5570207763)) (node (lf 34638307581975) (lf 837764092583575592) (lf 34638307581975) (lf 34638307581975)) (node (lf 16644776148) (lf 9372062987713613070400) (lf 16644776148) (lf 16644776148)) (node (lf 1153061708313116862) (lf 101166882029616) (lf 1153061708313116862) (lf 1153061708313116862))) (node (node (lf 837756402512576650) (lf 15033171979) (lf 8781695132953935151192) (lf 837756402512576650)) (node (lf 1597507) (lf 16643981352) (lf 1597507) (lf 1597507)) (node (lf 1859779) (lf 9372062994310682837068) (lf 1859779) (lf 1859779)) (node (lf 3195179) (lf 7305604284502109274124) (lf 3195179) (lf 3195179))) (node (node (lf 8338730055520019054755) (lf 1144016568389681176) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 1663051) (lf 918836583665713206) (lf 1663051) (lf 1663051)) (node (lf 13282128667113555558440) (lf 139654620758136) (lf 13282128667113555558440) (lf 13282128667113555558440)) (node (lf 3490135) (lf 855785094202769428) (lf 3490135) (lf 3490135))))) (node (node (node (node (lf 1204359) (lf 3506533) (lf 828752501456273430) (lf 1204359)) (node (lf 56627600613411) (lf 1144026463994478616) (lf 56627600613411) (lf 56627600613411)) (node (lf 130305886871749) (lf 5771952182) (lf 130305886871749) (lf 130305886871749)) (node (lf 1941613) (lf 1044925281758674980) (lf 1941613) (lf 1941613))) (node (node (lf 112711552966797) (lf 954848892238331932) (lf 7969759141945038684196) (lf 112711552966797)) (node (lf 4228259887) (lf 864776896133988380) (lf 4228259887) (lf 4228259887)) (node (lf 12544200349672429617172) (lf 8486421110491804434490) (lf 12544200349672429617172) (lf 12544200349672429617172)) (node (lf 1693419988264484952) (lf 972862191034892314) (lf 1693419988264484952) (lf 1693419988264484952))) (node (node (lf 117108525670547) (lf 12483387450) (lf 909834889216999492) (lf 117108525670547)) (node (lf 105015911276715) (lf 864793387331960872) (lf 105015911276715) (lf 105015911276715)) (node (lf 53332690034775) (lf 136347495612488) (lf 53332690034775) (lf 53332690034775)) (node (lf 3178765) (lf 891820487486259268) (lf 3178765) (lf 3178765))) (node (node (lf 4228128799) (lf 918820090991050776) (lf 4228128799) (lf 4228128799)) (node (lf 55531042054213) (lf 105564659515436) (lf 55531042054213) (lf 55531042054213)) (node (lf 9003056068993060733092) (lf 126458065109076) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 3359031) (lf 882806691430170636) (lf 3359031) (lf 3359031)))) (node (node (node (lf 4630814725) (lf 3375481) (lf 7969876227838769135638) (lf 4630814725)) (node (lf 57727649128487) (lf 125351037190168) (lf 57727649128487) (lf 57727649128487)) (node (lf 5302214727) (lf 1026937269984591926) (lf 5302214727) (lf 5302214727)) (node (lf 16040911055) (lf 101164466110476) (lf 16040911055) (lf 16040911055))) (node (node (lf 1302667) (lf 125351036780555) (lf 8560181053094384680996) (lf 1302667)) (node (lf 16040452263) (lf 112160655638556) (lf 16040452263) (lf 16040452263)) (node (lf 103367511432038939215151174) (lf 125356808634426) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 9445854496202495295672) (lf 765702105733611556) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 84023517438318590189256710) (lf 112159246434380) (lf 1071975470918910040) (lf 84023517438318590189256710)) (node (lf 96114251527134608588390430) (lf 954875276826345512) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 139652943691934) (lf 17046683720) (lf 139652943691934) (lf 139652943691934)) (node (lf 3277079) (lf 1044949471886901328) (lf 3277079) (lf 3277079))) (node (node (lf 53330676293663) (lf 327704) (lf 53330676293663) (lf 53330676293663)) (node (lf 1026937276964839556) (lf 9371864818334892130348) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 128108608643239) (lf 15435874390) (lf 128108608643239) (lf 128108608643239)) (node (lf 3547567) (lf 7305586274501646270484) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1122439) (lf 3359103) (lf 972878684917268506) (lf 1122439)) (node (lf 12550758563) (lf 864776894657396764) (lf 12550758563) (lf 12550758563)) (node (lf 8781650092566125297862) (lf 1035951066443415606) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 679987) (lf 909808497716707348) (lf 679987) (lf 679987))) (node (node (lf 5436219409) (lf 1035922481624170540) (lf 7674737338654227218470) (lf 5436219409)) (node (lf 450611) (lf 10469720092) (lf 450611) (lf 450611)) (node (lf 66526426865737) (lf 12885606464) (lf 66526426865737) (lf 66526426865737)) (node (lf 14093884496544902398014) (lf 936839991085629478) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 32437673631771) (lf 123154362794070) (lf 8560262135479863541828) (lf 32437673631771)) (node (lf 175926223028272) (lf 136347495612456) (lf 175926223028272) (lf 175926223028272)) (node (lf 140752589668560) (lf 13690945612) (lf 140752589668560) (lf 140752589668560)) (node (lf 3277089) (lf 7674512144379207122956) (lf 3277089) (lf 3277089))) (node (node (lf 2886000675) (lf 6040240152) (lf 2886000675) (lf 2886000675)) (node (lf 44535120453701) (lf 8486511174787770613804) (lf 44535120453701) (lf 44535120453701)) (node (lf 9076870067985174806694) (lf 8486529217773582450784) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3211601) (lf 999880487445200916) (lf 3211601) (lf 3211601)))) (node (node (node (lf 1269899) (lf 112155286503435) (lf 936845484885409824) (lf 1269899)) (node (lf 97318390292645) (lf 94568469331996) (lf 97318390292645) (lf 97318390292645)) (node (lf 123159329734800) (lf 8412580091001303466042) (lf 123159329734800) (lf 123159329734800)) (node (lf 2023543) (lf 909809597228335126) (lf 2023543) (lf 2023543))) (node (node (lf 10134659219) (lf 9328869430) (lf 7305793455477668479024) (lf 10134659219)) (node (lf 11437512784544503578646) (lf 1008900880973791272) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 104576584825608357357961290) (lf 1008918473160097864) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 17249067201) (lf 972874285662797872) (lf 17249067201) (lf 17249067201))) (node (node (lf 15944730714125) (lf 15301640203) (lf 15944730714125) (lf 15944730714125)) (node (lf 6644359235) (lf 94562832269356) (lf 6644359235) (lf 6644359235)) (node (lf 55531981545509) (lf 1035944469373567060) (lf 55531981545509) (lf 55531981545509)) (node (lf 3326251) (lf 792710503452639244) (lf 3326251) (lf 3326251))) (node (node (lf 3020234789) (lf 1035933474257109016) (lf 3020234789) (lf 3020234789)) (node (lf 12175202411205714526218) (lf 1026922976333217846) (lf 12175202411205714526218) (lf 12175202411205714526218)) (node (lf 136355080093924) (lf 134701315588134) (lf 136355080093924) (lf 136355080093924)) (node (lf 3440987) (lf 972878684514615316) (lf 3440987) (lf 3440987)))))) (node (node (node (node (node (lf 286731) (lf 3318163) (lf 7674737328758622568468) (lf 286731)) (node (lf 88255274378863047984037892) (lf 5771952152) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1679437) (lf 918839882200645686) (lf 1679437) (lf 1679437)) (node (lf 16040960227) (lf 134704671031384) (lf 16040960227) (lf 16040960227))) (node (node (lf 42334217805837) (lf 9328869400) (lf 118759604551712) (lf 42334217805837)) (node (lf 130304007577765) (lf 85767678771228) (lf 130304007577765) (lf 130304007577765)) (node (lf 5839151171) (lf 102260353335354) (lf 5839151171) (lf 5839151171)) (node (lf 8523800679) (lf 1071939183813967894) (lf 8523800679) (lf 8523800679))) (node (node (lf 12013723795) (lf 125351036895243) (lf 8560181059691454447664) (lf 12013723795)) (node (lf 16644571321) (lf 102258474139688) (lf 16644571321) (lf 16644571321)) (node (lf 6510321755) (lf 116554273030216) (lf 6510321755) (lf 6510321755)) (node (lf 3162371) (lf 111063023550538) (lf 3162371) (lf 3162371))) (node (node (lf 10478164980977407000588) (lf 15436177510) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 15235326147) (lf 1008900880973873196) (lf 15235326147) (lf 15235326147)) (node (lf 13134550210374361710628) (lf 1026937269984641108) (lf 13134550210374361710628) (lf 13134550210374361710628)) (node (lf 3178801) (lf 828752500785184780) (lf 3178801) (lf 3178801)))) (node (node (node (lf 1597579) (lf 3162479) (lf 7674593214670058078230) (lf 1597579)) (node (lf 88858040197222780681601030) (lf 1035944469373550616) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 130305886822541) (lf 139646433034294) (lf 130305886822541) (lf 130305886822541)) (node (lf 1941709) (lf 1103509465611436106) (lf 1941709) (lf 1941709))) (node (node (lf 7527046286980775231620) (lf 10469212171) (lf 882806693040783396) (lf 7527046286980775231620)) (node (lf 4228243495) (lf 954848888547246108) (lf 4228243495) (lf 4228243495)) (node (lf 1098997070630109380) (lf 116560715481146) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 136905775456473) (lf 91268592222240) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 954848892909928580) (lf 9060401224) (lf 936857586492899398) (lf 954848892909928580)) (node (lf 104466155454618) (lf 12482723880) (lf 104466155454618) (lf 104466155454618)) (node (lf 69825364418639) (lf 139646433181768) (lf 69825364418639) (lf 69825364418639)) (node (lf 3162383) (lf 1044942874817134660) (lf 3162383) (lf 3162383))) (node (node (lf 4228112407) (lf 1026906483658555416) (lf 4228112407) (lf 4228112407)) (node (lf 125907840311491) (lf 94563771940908) (lf 125907840311491) (lf 125907840311491)) (node (lf 61029942616103) (lf 125351037190230) (lf 61029942616103) (lf 61029942616103)) (node (lf 3359035) (lf 7674728317161321299980) (lf 3359035) (lf 3359035)))) (node (node (node (lf 10000375941) (lf 3506553) (lf 8560262110191096102934) (lf 10000375941)) (node (lf 32438747504683) (lf 15033171992) (lf 32438747504683) (lf 32438747504683)) (node (lf 7449862223) (lf 6040502326) (lf 7449862223) (lf 7449862223)) (node (lf 140203773452463) (lf 675621317093015572) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 1695879) (lf 1138728) (lf 828759099599880230) (lf 1695879)) (node (lf 11215841098488869093392) (lf 8486457122796149047324) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 66526426882133) (lf 9372062984415078187066) (lf 66526426882133) (lf 66526426882133)) (node (lf 1007709) (lf 936838891574001700) (lf 1007709) (lf 1007709))) (node (node (lf 10134634630) (lf 1035940073810214988) (lf 8191246185913173721150) (lf 10134634630)) (node (lf 140200686117023) (lf 1144026463994478632) (lf 140200686117023) (lf 140200686117023)) (node (lf 53332287299617) (lf 116561923440716) (lf 53332287299617) (lf 53332287299617)) (node (lf 3195163) (lf 5682263784414951669772) (lf 3195163) (lf 3195163))) (node (node (lf 53330676293657) (lf 954857684640038936) (lf 53330676293657) (lf 53330676293657)) (node (lf 56630687899719) (lf 8486457131592242069548) (lf 56630687899719) (lf 56630687899719)) (node (lf 135805324288167) (lf 1144050653250650198) (lf 135805324288167) (lf 135805324288167)) (node (lf 3227975) (lf 6125012668180596998164) (lf 3227975) (lf 3227975)))) (node (node (node (lf 79174032212100) (lf 3539327) (lf 792723697592205344) (lf 79174032212100)) (node (lf 59926672416811) (lf 1008892084880736284) (lf 59926672416811) (lf 59926672416811)) (node (lf 53331750363153) (lf 15301640246) (lf 53331750363153) (lf 53331750363153)) (node (lf 2007219) (lf 1071938084302340116) (lf 2007219) (lf 2007219))) (node (node (lf 14026940553) (lf 105562176487478) (lf 828759099868315690) (lf 14026940553)) (node (lf 12550824083) (lf 9371954881531346681884) (lf 12550824083) (lf 12550824083)) (node (lf 66526963769369) (lf 9371954901322555981888) (lf 66526963769369) (lf 66526963769369)) (node (lf 140204310388959) (lf 792727002032767018) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 87421711769747) (lf 139647037456470) (lf 8191327255104513048646) (lf 87421711769747)) (node (lf 141300197744817) (lf 1026943867054456872) (lf 141300197744817) (lf 141300197744817)) (node (lf 15504023779) (lf 123158993305676) (lf 15504023779) (lf 15504023779)) (node (lf 3211559) (lf 6124994649384040972300) (lf 3211559) (lf 3211559))) (node (node (lf 12013838499) (lf 139646432886808) (lf 12013838499) (lf 12013838499)) (node (lf 57730333745223) (lf 9150611975841031946284) (lf 57730333745223) (lf 57730333745223)) (node (lf 66527500755017) (lf 139653010145376) (lf 66527500755017) (lf 66527500755017)) (node (lf 3391829) (lf 7969732111551181389844) (lf 3391829) (lf 3391829))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3440993) (lf 7969930269934786052116) (lf 77978150488493595035746308)) (node (lf 125355869642914) (lf 136347495497752) (lf 125355869642914) (lf 125355869642914)) (node (lf 59928551710789) (lf 1026926274868150326) (lf 59928551710789) (lf 59928551710789)) (node (lf 16040681643) (lf 792710508485935116) (lf 16040681643) (lf 16040681643))) (node (node (lf 86321394720901) (lf 774704900767711243) (lf 972885277557686304) (lf 86321394720901)) (node (lf 1062946280693907620) (lf 10469425180) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 116562394103954) (lf 1035930175722291258) (lf 116562394103954) (lf 116562394103954)) (node (lf 7986798647) (lf 765696608175472666) (lf 7986798647) (lf 7986798647))) (node (node (lf 7748434236364146507923) (lf 1138742) (lf 882809992917844030) (lf 7748434236364146507923)) (node (lf 1531963) (lf 5771804712) (lf 1531963) (lf 1531963)) (node (lf 6510321749) (lf 14227767368) (lf 6510321749) (lf 6510321749)) (node (lf 3293443) (lf 127555697967208) (lf 3293443) (lf 3293443))) (node (node (lf 10537353364) (lf 17046683659) (lf 10537353364) (lf 10537353364)) (node (lf 14161633475) (lf 7084387488397454164012) (lf 14161633475) (lf 14161633475)) (node (lf 128108474425509) (lf 8412724220483030745172) (lf 128108474425509) (lf 128108474425509)) (node (lf 3326257) (lf 7305658327697637818380) (lf 3326257) (lf 3326257)))) (node (node (node (lf 7158066364012550996100) (lf 3309935) (lf 7674638250666331865110) (lf 7158066364012550996100)) (node (lf 95668720124038) (lf 6040502296) (lf 95668720124038) (lf 95668720124038)) (node (lf 1062962225558880396) (lf 1008918473160097846) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 15906480301) (lf 666609719791747084) (lf 15906480301) (lf 15906480301))) (node (node (lf 385055) (lf 9060286504) (lf 1044936279626416164) (lf 385055)) (node (lf 11879702695) (lf 10469572636) (lf 11879702695) (lf 11879702695)) (node (lf 1098997070629994644) (lf 12482953274) (lf 1098997070629994644) (lf 1098997070629994644)) (node (lf 141303956185273) (lf 108860778528800) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 47830433718291) (lf 125353386082376) (lf 1071965575314260038) (lf 47830433718291)) (node (lf 35738356244535) (lf 1144019866924613672) (lf 35738356244535) (lf 35738356244535)) (node (lf 140202833862863) (lf 1117015860944044104) (lf 140202833862863) (lf 140202833862863)) (node (lf 3293455) (lf 999907978054975558) (lf 3293455) (lf 3293455))) (node (node (lf 12819095707) (lf 1144000075715018776) (lf 12819095707) (lf 12819095707)) (node (lf 125907840311429) (lf 7822338316140471222316) (lf 125907840311429) (lf 125907840311429)) (node (lf 65428391780423) (lf 1026943867054456918) (lf 65428391780423) (lf 65428391780423)) (node (lf 3244351) (lf 7969930265536739541004) (lf 3244351) (lf 3244351)))) (node (node (node (lf 13221666949) (lf 3375485) (lf 882790193923620890) (lf 13221666949)) (node (lf 10994520702000933650442) (lf 1144039658134208536) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 16040730831) (lf 704566) (lf 16040730831) (lf 16040730831)) (node (lf 974931) (lf 747678911131074580) (lf 974931) (lf 974931))) (node (node (lf 7600842271574581133446) (lf 918828891043889196) (lf 909828290939273254) (lf 7600842271574581133446)) (node (lf 106114751766673) (lf 1008892084881113116) (lf 106114751766673) (lf 106114751766673)) (node (lf 53332287348761) (lf 918839882871832640) (lf 53332287348761) (lf 53332287348761)) (node (lf 2105581) (lf 765703205245239334) (lf 2105581) (lf 2105581))) (node (node (lf 48930482233367) (lf 1026937269984591883) (lf 7969885260326791331908) (lf 48930482233367)) (node (lf 1144019871287689390) (lf 1026937269984591912) (lf 1144019871287689390) (lf 1144019871287689390)) (node (lf 123710025179345) (lf 1008918473160179788) (lf 123710025179345) (lf 123710025179345)) (node (lf 3391773) (lf 6272559594774731063308) (lf 3391773) (lf 3391773))) (node (node (lf 87046201075363972919820304) (lf 11543085080) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 98531217821735768159698950) (lf 11543429164) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 135805726941351) (lf 1117015860944044122) (lf 135805726941351) (lf 135805726941351)) (node (lf 3408201) (lf 7674539170375017906196) (lf 3408201) (lf 3408201)))) (node (node (node (lf 9664798852) (lf 9060401163) (lf 792724797103849504) (lf 9664798852)) (node (lf 59926672416805) (lf 774704901438930972) (lf 59926672416805) (lf 59926672416805)) (node (lf 12396644407632502259728) (lf 16643981366) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 1859795) (lf 747680010642702358) (lf 1859795) (lf 1859795))) (node (node (lf 1543675923) (lf 116553870131211) (lf 8560172049193664806954) (lf 1543675923)) (node (lf 169328146415636) (lf 136349911810076) (lf 169328146415636) (lf 169328146415636)) (node (lf 136354476007636) (lf 9371981922920320254016) (lf 136354476007636) (lf 136354476007636)) (node (lf 1153061708850118878) (lf 972870987127914538) (lf 1153061708850118878) (lf 1153061708850118878))) (node (node (lf 711654513434574986) (lf 1138778) (lf 8191327260602071187536) (lf 711654513434574986)) (node (lf 140750441922744) (lf 1117018059967332392) (lf 140750441922744) (lf 140750441922744)) (node (lf 1892579) (lf 126457528238156) (lf 1892579) (lf 1892579)) (node (lf 3457321) (lf 6272586616372495335436) (lf 3457321) (lf 3457321))) (node (node (lf 15235080355) (lf 1008908577555300376) (lf 15235080355) (lf 15235080355)) (node (lf 57730333810761) (lf 139649520484396) (lf 57730333810761) (lf 57730333810761)) (node (lf 66527500738601) (lf 139653278580836) (lf 66527500738601) (lf 66527500738601)) (node (lf 3539285) (lf 7674593213570546450452) (lf 3539285) (lf 3539285))))) (node (node (node (node (lf 1335429) (lf 3391845) (lf 8560262109091584475156) (lf 1335429)) (node (lf 125355869642884) (lf 1026932871938015256) (lf 125355869642884) (lf 125355869642884)) (node (lf 100344827939107644646129676) (lf 1144019866924613686) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 130857723052202) (lf 936831194120192022) (lf 130857723052202) (lf 130857723052202))) (node (node (lf 95118293049477) (lf 837755301926486044) (lf 1044953867785797664) (lf 95118293049477)) (node (lf 1433647) (lf 102265050841116) (lf 1433647) (lf 1433647)) (node (lf 12544200349672429731860) (lf 7822338323837052616762) (lf 12544200349672429731860) (lf 12544200349672429731860)) (node (lf 17114783975) (lf 891797397742075930) (lf 17114783975) (lf 17114783975))) (node (node (lf 5704458261) (lf 102260621656075) (lf 999903583229689918) (lf 5704458261)) (node (lf 11585104751532957909034) (lf 442408) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 6241820701) (lf 123151745466440) (lf 6241820701) (lf 6241820701)) (node (lf 3514795) (lf 936853185225162814) (lf 3514795) (lf 3514795))) (node (node (lf 1302559) (lf 85765531074584) (lf 1302559) (lf 1302559)) (node (lf 46734412161093) (lf 9150422824656682041388) (lf 46734412161093) (lf 46734412161093)) (node (lf 130307497435301) (lf 125358553464916) (lf 130307497435301) (lf 130307497435301)) (node (lf 3473717) (lf 828759097855049740) (lf 3473717) (lf 3473717)))) (node (node (node (lf 4630618117) (lf 3391859) (lf 7305766419586253045782) (lf 4630618117)) (node (lf 1035923583015338118) (lf 136347495612440) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 5436465223) (lf 1117004865827602486) (lf 5436465223) (lf 5436465223)) (node (lf 13503584176538181550126) (lf 747674513084563468) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 1302673) (lf 9060401192) (lf 8560172045895129923620) (lf 1302673)) (node (lf 12819226795) (lf 8265060165114212745244) (lf 12819226795) (lf 12819226795)) (node (lf 47834326425623) (lf 8412724206189379584058) (lf 47834326425623) (lf 47834326425623)) (node (lf 9445854497302812360888) (lf 122054918258720) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 47832446984211) (lf 589835) (lf 1044949475108126800) (lf 47832446984211)) (node (lf 69823216705591) (lf 123151745351720) (lf 69823216705591) (lf 69823216705591)) (node (lf 139653010940062) (lf 1144039658134208584) (lf 139653010940062) (lf 139653010940062)) (node (lf 3227925) (lf 1044946173352017994) (lf 3227925) (lf 3227925))) (node (node (lf 14966841503) (lf 112155286634520) (lf 14966841503) (lf 14966841503)) (node (lf 1026932878448541828) (lf 8412634126500250615852) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 108203214755541699262988326) (lf 1144037459110920278) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (node (lf 3440961) (lf 675621310113693716) (lf 3440961) (lf 3440961)))) (node (node (node (lf 188423) (lf 3473789) (lf 828755800259641370) (lf 188423)) (node (lf 12550774955) (lf 774704900767809564) (lf 12550774955) (lf 12550774955)) (node (lf 14966972615) (lf 125351037190198) (lf 14966972615) (lf 14966972615)) (node (lf 1007667) (lf 855765302188163092) (lf 1007667) (lf 1007667))) (node (node (lf 5435957261) (lf 94564040146955) (lf 1044936279760633894) (lf 5435957261)) (node (lf 105564995960976) (lf 1144000075715493916) (lf 105564995960976) (lf 105564995960976)) (node (lf 53332287332425) (lf 116561118134336) (lf 53332287332425) (lf 53332287332425)) (node (lf 69826438225983) (lf 882796795557085222) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 1261056276323049494) (lf 1144030862041055243) (lf 8191291225207982391364) (lf 1261056276323049494)) (node (lf 1144019321196232862) (lf 123151745466408) (lf 1144019321196232862) (lf 1144019321196232862)) (node (lf 1153045214564909264) (lf 1144026463994560588) (lf 1153045214564909264) (lf 1153045214564909264)) (node (lf 3178785) (lf 7231790286609372577804) (lf 3178785) (lf 3178785))) (node (node (lf 2617548835) (lf 112155286749208) (lf 2617548835) (lf 2617548835)) (node (lf 126457193447558) (lf 1026915279752085548) (lf 126457193447558) (lf 126457193447558)) (node (lf 8781695141208057757862) (lf 1144040757645852762) (lf 8781695141208057757862) (lf 8781695141208057757862)) (node (lf 3391821) (lf 882786895388737556) (lf 3391821) (lf 3391821)))) (node (node (node (lf 352267) (lf 102263909990424) (lf 1044926379994693664) (lf 352267)) (node (lf 11068532859376786292772) (lf 774704903854850076) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 114912791199888) (lf 7527136375461634375738) (lf 114912791199888) (lf 114912791199888)) (node (lf 2040053) (lf 855766401699790870) (lf 2040053) (lf 2040053))) (node (node (lf 1812127763) (lf 9328836662) (lf 972878686393663536) (lf 1812127763)) (node (lf 65424633159703) (lf 864785690750451752) (lf 65424633159703) (lf 65424633159703)) (node (lf 16644833497) (lf 954875276826345544) (lf 16644833497) (lf 16644833497)) (node (lf 1148553160883421374) (lf 882802293115224112) (lf 1148553160883421374) (lf 1148553160883421374))) (node (node (lf 1286173) (lf 1144037459110920203) (lf 1286173) (lf 1286173)) (node (lf 4765294659) (lf 17046683688) (lf 4765294659) (lf 4765294659)) (node (lf 1859747) (lf 116554273046612) (lf 1859747) (lf 1859747)) (node (lf 3244331) (lf 7674539165976971395084) (lf 3244331) (lf 3244331))) (node (node (lf 1351717) (lf 954868679756480536) (lf 1351717) (lf 1351717)) (node (lf 50033081294923) (lf 954865381221548086) (lf 50033081294923) (lf 50033081294923)) (node (lf 13282196222757367775272) (lf 134700107628564) (lf 13282196222757367775272) (lf 13282196222757367775272)) (node (lf 3342681) (lf 882806691967041556) (lf 3342681) (lf 3342681))))) (node (node (node (node (lf 1335431) (lf 3539301) (lf 7969732112650693017622) (lf 1335431)) (node (lf 30239724216359) (lf 116554004594712) (lf 30239724216359) (lf 30239724216359)) (node (lf 112713566560397) (lf 123151745351734) (lf 112713566560397) (lf 112713566560397)) (node (lf 7315693645) (lf 114361558327376) (lf 7315693645) (lf 7315693645))) (node (node (lf 6346382602072256233604) (lf 85771235803164) (lf 828759099465662500) (lf 6346382602072256233604)) (node (lf 7449485359) (lf 8486367050803601473564) (lf 7449485359) (lf 7449485359)) (node (lf 119311307530437) (lf 112162668904506) (lf 119311307530437) (lf 119311307530437)) (node (lf 206716307161192) (lf 999883788799164442) (lf 206716307161192) (lf 206716307161192))) (node (node (lf 117108525670533) (lf 105562176553024) (lf 936856486981271620) (lf 117108525670533)) (node (lf 105015911276699) (lf 102259413696552) (lf 105015911276699) (lf 105015911276699)) (node (lf 69825498701915) (lf 139646433149000) (lf 69825498701915) (lf 69825498701915)) (node (lf 3195149) (lf 909834885995774020) (lf 3195149) (lf 3195149))) (node (node (lf 6375612447) (lf 954848888546885656) (lf 6375612447) (lf 6375612447)) (node (lf 55531042086981) (lf 9150449846254446313516) (lf 55531042086981) (lf 55531042086981)) (node (lf 9003074083391570215076) (lf 136353669906516) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3408183) (lf 909828289194442764) (lf 3408183) (lf 3408183)))) (node (node (node (lf 9463472261) (lf 3408249) (lf 7969885235038023893014) (lf 9463472261)) (node (lf 57727649128485) (lf 737304) (lf 57727649128485) (lf 57727649128485)) (node (lf 6375989323) (lf 1035944469373550646) (lf 6375989323) (lf 6375989323)) (node (lf 16040911023) (lf 891789701160681484) (lf 16040911023) (lf 16040911023))) (node (node (lf 1433739) (lf 126453166161960) (lf 7969930278730879074340) (lf 1433739)) (node (lf 16040583343) (lf 9150503880653881835548) (lf 16040583343) (lf 16040583343)) (node (lf 103367511432038939215151126) (lf 9371972912422530613306) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 1040507) (lf 792723703497883684) (lf 1040507) (lf 1040507))) (node (node (lf 84023517546408279848181766) (lf 112156226453515) (lf 1044957171689521246) (lf 84023517546408279848181766)) (node (lf 106115691405487) (lf 112156226453544) (lf 106115691405487) (lf 106115691405487)) (node (lf 1843297) (lf 954875277229064268) (lf 1843297) (lf 1843297)) (node (lf 3326231) (lf 999917873659625560) (lf 3326231) (lf 3326231))) (node (node (lf 35736342732825) (lf 139646432772120) (lf 35736342732825) (lf 35736342732825)) (node (lf 47833655337027) (lf 954857684774584364) (lf 47833655337027) (lf 47833655337027)) (node (lf 135805726957799) (lf 1117019159478976598) (lf 135805726957799) (lf 135805726957799)) (node (lf 3195205) (lf 7674521155976508391444) (lf 3195205) (lf 3195205)))) (node (node (node (lf 1237127) (lf 3383707) (lf 999900282681540634) (lf 1237127)) (node (lf 6862972516324592599178) (lf 918820090991149084) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 1712209) (lf 15033172022) (lf 1712209) (lf 1712209)) (node (lf 13651140118577370775602) (lf 936830095480979476) (lf 13651140118577370775602) (lf 13651140118577370775602))) (node (node (lf 9731940489) (lf 11543085067) (lf 7969885243834116915238) (lf 9731940489)) (node (lf 483379) (lf 1144000075715526684) (lf 483379) (lf 483379)) (node (lf 48933972287513) (lf 1116998268757917760) (lf 48933972287513) (lf 48933972287513)) (node (lf 14093884496544365527102) (lf 972868788104658982) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 50031738724379) (lf 125353654517846) (lf 8560289157077627813956) (lf 50031738724379)) (node (lf 175926223028256) (lf 139646433148968) (lf 175926223028256) (lf 175926223028256)) (node (lf 140752589619408) (lf 1117004865827717196) (lf 140752589619408) (lf 140752589619408)) (node (lf 3293473) (lf 7969660049559096819724) (lf 3293473) (lf 3293473))) (node (node (lf 3422871587) (lf 123151745204248) (lf 3422871587) (lf 3422871587)) (node (lf 48933166964805) (lf 123156845821996) (lf 48933166964805) (lf 48933166964805)) (node (lf 1908841) (lf 125359358771296) (lf 1908841) (lf 1908841)) (node (lf 3244369) (lf 1044916484389994516) (lf 3244369) (lf 3244369)))) (node (node (node (lf 1400971) (lf 116557561364504) (lf 972874282441244704) (lf 1400971)) (node (lf 97318390292621) (lf 837755296490635292) (lf 97318390292621) (lf 97318390292621)) (node (lf 1728595) (lf 8486367067296275890234) (lf 1728595) (lf 1728595)) (node (lf 8523817079) (lf 936831194992607254) (lf 8523817079) (lf 8523817079))) (node (node (lf 10403094675) (lf 123154362794038) (lf 7674728336952530599984) (lf 10403094675)) (node (lf 11437512780695877238806) (lf 1026915279751708712) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 104576584825608357357961242) (lf 1026932871938015304) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 17249018081) (lf 1044931879700856880) (lf 17249018081) (lf 17249018081))) (node (node (lf 18143888187405) (lf 15301959780) (lf 18143888187405) (lf 18143888187405)) (node (lf 6644392003) (lf 918828887084285996) (lf 6644392003) (lf 6644392003)) (node (lf 57731139018789) (lf 14227783764) (lf 57731139018789) (lf 57731139018789)) (node (lf 3391789) (lf 101164465258508) (lf 3391789) (lf 3391789))) (node (node (lf 55528357437477) (lf 12885426200) (lf 55528357437477) (lf 55528357437477)) (node (lf 12175256455500754599946) (lf 1035930175722176566) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 15638249700) (lf 16443179144) (lf 15638249700) (lf 15638249700)) (node (lf 3490139) (lf 1044936278552674324) (lf 3490139) (lf 3490139)))))) (node (node (node (node (node (lf 548875) (lf 3342687) (lf 7969885233938512265236) (lf 548875)) (node (lf 125905692565667) (lf 123151745351704) (lf 125905692565667) (lf 125905692565667)) (node (lf 44535388921925) (lf 954868679756480566) (lf 44535388921925) (lf 44535388921925)) (node (lf 16040960171) (lf 134705073684574) (lf 16040960171) (lf 16040960171))) (node (node (lf 80999653353768227677749252) (lf 123154362794008) (lf 127555697704992) (lf 80999653353768227677749252)) (node (lf 130304007577741) (lf 85767947206684) (lf 130304007577741) (lf 130304007577741)) (node (lf 6107586627) (lf 102260621770810) (lf 6107586627) (lf 6107586627)) (node (lf 8523800663) (lf 84671522406426) (lf 8523800663) (lf 8523800663))) (node (node (lf 14161207443) (lf 126453166161974) (lf 7969930285327948841008) (lf 14161207443)) (node (lf 2031801) (lf 105557411676200) (lf 2031801) (lf 2031801)) (node (lf 6241869909) (lf 1008922871206674504) (lf 6241869909) (lf 6241869909)) (node (lf 3195139) (lf 114361558433872) (lf 3195139) (lf 3195139))) (node (node (lf 10478164982626875768844) (lf 16644104312) (lf 10478164982626875768844) (lf 10478164982626875768844)) (node (lf 13624729795) (lf 1026915279751790636) (lf 13624729795) (lf 13624729795)) (node (lf 13134568224772871192612) (lf 14227816532) (lf 13134568224772871192612) (lf 13134568224772871192612)) (node (lf 3211569) (lf 7969732107153134878732) (lf 3211569) (lf 3211569)))) (node (node (node (lf 1335443) (lf 3211631) (lf 7969741119849947774998) (lf 1335443)) (node (lf 88859811084653856798556166) (lf 14227767320) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1062963875027697860) (lf 954875276826345526) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 1941677) (lf 972891876976427088) (lf 1941677) (lf 1941677))) (node (node (lf 139275) (lf 10470121500) (lf 891813892295540772) (lf 139275)) (node (lf 7449468967) (lf 85767947354140) (lf 7449468967) (lf 7449468967)) (node (lf 1098997070630109332) (lf 9371900854828492554298) (lf 1098997070630109332) (lf 1098997070630109332)) (node (lf 136905775456441) (lf 96766150443040) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 116558702747780) (lf 9328836680) (lf 972886383511928902) (lf 116558702747780)) (node (lf 104466155389082) (lf 1144016568389681192) (lf 104466155389082) (lf 104466155389082)) (node (lf 105784551419033653416149022) (lf 1026943867054456904) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3211535) (lf 909835985507401798) (lf 3211535) (lf 3211535))) (node (node (lf 6375596055) (lf 1035913683047514136) (lf 6375596055) (lf 6375596055)) (node (lf 125908377182403) (lf 1008900880974020652) (lf 125908377182403) (lf 125908377182403)) (node (lf 57731273252903) (lf 126450683035734) (lf 57731273252903) (lf 57731273252903)) (node (lf 3391803) (lf 8560172032700990390284) (lf 3391803) (lf 3391803)))) (node (node (node (lf 11074117765) (lf 3539321) (lf 738675003700281370) (lf 11074117765)) (node (lf 90067113590792198824411146) (lf 1117015860944044056) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 14027448523) (lf 123151745466422) (lf 14027448523) (lf 14027448523)) (node (lf 1144045712428351662) (lf 693635715602530324) (lf 1144045712428351662) (lf 1144045712428351662))) (node (node (lf 1433759) (lf 136348502523944) (lf 855785095410728998) (lf 1433759)) (node (lf 11215908654132681342992) (lf 116558702215196) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 48934106603545) (lf 954868679756546112) (lf 48934106603545) (lf 48934106603545)) (node (lf 893021) (lf 972867688593031204) (lf 893021) (lf 893021))) (node (node (lf 10604437638) (lf 13691314252) (lf 8191327250706466537534) (lf 10604437638)) (node (lf 140200551866543) (lf 116554004594728) (lf 140200551866543) (lf 140200551866543)) (node (lf 12986944728738600517712) (lf 9150539935839179931724) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3244315) (lf 666609712812425228) (lf 3244315) (lf 3244315))) (node (node (lf 87045020344130017658339344) (lf 94563771711512) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 98530627489893313900199942) (lf 116559775957036) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 128108608413863) (lf 1026943867054456922) (lf 128108608413863) (lf 128108608413863)) (node (lf 3260743) (lf 828747003763834900) (lf 3260743) (lf 3260743)))) (node (node (node (lf 79174032212100) (lf 9059893259) (lf 101166075904032) (lf 79174032212100)) (node (lf 24741897609229) (lf 1026906483658653724) (lf 24741897609229) (lf 24741897609229)) (node (lf 101553310987325458780586000) (lf 1144039658134208566) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 2023651) (lf 693636815114158102) (lf 2023651) (lf 2023651))) (node (node (lf 14027202705) (lf 9060286518) (lf 7969786166841337839658) (lf 14027202705)) (node (lf 102266595197074) (lf 125354795368476) (lf 102266595197074) (lf 102266595197074)) (node (lf 66526426767385) (lf 125357211287616) (lf 66526426767385) (lf 66526426767385)) (node (lf 140204310388927) (lf 101166479376426) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 102815008792731) (lf 125353386082394) (lf 8560262136579375169606) (lf 102815008792731)) (node (lf 141300197695665) (lf 15033172008) (lf 141300197695665) (lf 141300197695665)) (node (lf 1876195) (lf 9150593979034708475980) (lf 1876195) (lf 1876195)) (node (lf 3227943) (lf 6493929530858903093260) (lf 3227943) (lf 3227943))) (node (node (lf 15235063971) (lf 864793387331960856) (lf 15235063971) (lf 15235063971)) (node (lf 48933703852101) (lf 9371972904725949218860) (lf 48933703852101) (lf 48933703852101)) (node (lf 66527500754985) (lf 9372063005305799114848) (lf 66527500754985) (lf 66527500754985)) (node (lf 3424597) (lf 8560027921910960783380) (lf 3424597) (lf 3424597))))) (node (node (node (node (lf 1106053) (lf 3490145) (lf 8191291198819703324692) (lf 1106053)) (node (lf 1026915284114751620) (lf 139646433034264) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 42336231399437) (lf 1035933474257109046) (lf 42336231399437) (lf 42336231399437)) (node (lf 15235375275) (lf 936825696562053132) (lf 15235375275) (lf 15235375275))) (node (node (lf 95118293082253) (lf 85765531074571) (lf 999906875724562464) (lf 95118293082253)) (node (lf 1062946280693907596) (lf 1144000075715231772) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 1744981) (lf 12482838586) (lf 1744981) (lf 1744981)) (node (lf 7986667575) (lf 792718205939744794) (lf 7986667575) (lf 7986667575))) (node (node (lf 1220629) (lf 954865381221548043) (lf 891817192172601406) (lf 1220629)) (node (lf 34638576115739) (lf 6040240168) (lf 34638576115739) (lf 34638576115739)) (node (lf 6510321741) (lf 1117009263874179144) (lf 6510321741) (lf 6510321741)) (node (lf 3318163) (lf 130854232850542) (lf 3318163) (lf 3318163))) (node (node (lf 10537353356) (lf 1144050654123114616) (lf 10537353356) (lf 10537353356)) (node (lf 15235375299) (lf 837764094462738476) (lf 15235375299) (lf 15235375299)) (node (lf 130307766132933) (lf 8486511196778003169364) (lf 130307766132933) (lf 130307766132933)) (node (lf 3375413) (lf 7969741114352389636108) (lf 3375413) (lf 3375413)))) (node (node (node (lf 1089541) (lf 3342703) (lf 7969786155846221561878) (lf 1089541)) (node (lf 1035923583015338118) (lf 123151745466392) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 1062963875027648652) (lf 1026932871938015286) (lf 1062963875027648652) (lf 1062963875027648652)) (node (lf 1957999) (lf 693631317556019212) (lf 1957999) (lf 1957999))) (node (node (lf 81605370723245044590002182) (lf 4832165899) (lf 7305793448880598712356) (lf 81605370723245044590002182)) (node (lf 12819243183) (lf 7822338307344378200092) (lf 12819243183) (lf 12819243183)) (node (lf 52232775721031) (lf 1026922976333479994) (lf 52232775721031) (lf 52232775721031)) (node (lf 141303956054201) (lf 111059801817120) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 30238650343447) (lf 126452897726536) (lf 936859785516154954) (lf 30238650343447)) (node (lf 69823350956091) (lf 112155286896680) (lf 69823350956091) (lf 69823350956091)) (node (lf 140202833862815) (lf 1144037459110920264) (lf 140202833862815) (lf 140202833862815)) (node (lf 3326223) (lf 1044943974328762438) (lf 3326223) (lf 3326223))) (node (node (lf 14966579355) (lf 94560953106456) (lf 14966579355) (lf 14966579355)) (node (lf 125908377182341) (lf 918828887755554860) (lf 125908377182341) (lf 125908377182341)) (node (lf 61029808136231) (lf 1035951066443415638) (lf 61029808136231) (lf 61029808136231)) (node (lf 3350935) (lf 8560226075896518934540) (lf 3350935) (lf 3350935)))) (node (node (node (lf 13221798021) (lf 3391869) (lf 891797393312579610) (lf 13221798021)) (node (lf 11745468587) (lf 15435874328) (lf 11745468587) (lf 11745468587)) (node (lf 13893198023) (lf 136347495612470) (lf 13893198023) (lf 13893198023)) (node (lf 974899) (lf 765693309640589332) (lf 974899) (lf 974899))) (node (node (lf 1187857) (lf 918828887084204043) (lf 936849888703545382) (lf 1187857)) (node (lf 864788446912544912) (lf 1026906483659030556) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 66526426882121) (lf 8486421113790339317824) (lf 66526426882121) (lf 66526426882121)) (node (lf 2007277) (lf 792724803009511462) (lf 2007277) (lf 2007277))) (node (node (lf 48930482233365) (lf 14227767303) (lf 8560181070686570725444) (lf 48930482233365)) (node (lf 1144019871287689374) (lf 1035944469373550632) (lf 1144019871287689374) (lf 1144019871287689374)) (node (lf 141302345490649) (lf 1026932871938097228) (lf 141302345490649) (lf 141302345490649)) (node (lf 3440925) (lf 6493920523659648335884) (lf 3440925) (lf 3440925))) (node (node (lf 87046201075363972919787536) (lf 1144008871808172056) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 127007486173379) (lf 1116987273641639980) (lf 127007486173379) (lf 127007486173379)) (node (lf 131407143297191) (lf 15301640282) (lf 131407143297191) (lf 131407143297191)) (node (lf 3457353) (lf 738671705165398036) (lf 3457353) (lf 3457353)))) (node (node (node (lf 1138699) (lf 85771235328024) (lf 101166210138144) (lf 1138699)) (node (lf 59926672416781) (lf 774704902646890524) (lf 59926672416781) (lf 59926672416781)) (node (lf 123709085573325) (lf 17046683702) (lf 123709085573325) (lf 123709085573325)) (node (lf 1859763) (lf 765694409152217110) (lf 1859763) (lf 1859763))) (node (node (lf 1812111379) (lf 116557561364534) (lf 882806693846089776) (lf 1812111379)) (node (lf 20669825044) (lf 139648446742556) (lf 20669825044) (lf 20669825044)) (node (lf 15034163412) (lf 136352327729216) (lf 15034163412) (lf 15034163412)) (node (lf 1153061708850118846) (lf 999892584892186666) (lf 1153061708850118846) (lf 1153061708850118846))) (node (node (lf 837756402579759242) (lf 139646433181707) (lf 8560262142076933308496) (lf 837756402579759242)) (node (lf 140750441922736) (lf 1144039658134208552) (lf 140750441922736) (lf 140750441922736)) (node (lf 15504007363) (lf 136353133035596) (lf 15504007363) (lf 15504007363)) (node (lf 3522857) (lf 828747003226963980) (lf 3522857) (lf 3522857))) (node (node (lf 12013887651) (lf 1026922976333217816) (lf 12013887651) (lf 12013887651)) (node (lf 99135754527527676485877828) (lf 9372062976718496792620) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 57731139051561) (lf 136354877866086) (lf 57731139051561) (lf 57731139051561)) (node (lf 3359063) (lf 7969741118750436147220) (lf 3359063) (lf 3359063))))) (node (node (node (node (lf 1597573) (lf 3424613) (lf 828747003898052630) (lf 1597573)) (node (lf 1368103) (lf 1035940071326973976) (lf 1368103) (lf 1368103)) (node (lf 114912724082885) (lf 112155286896694) (lf 114912724082885) (lf 114912724082885)) (node (lf 129757540335786) (lf 1103509462390210586) (lf 129757540335786) (lf 129757540335786))) (node (node (lf 112710479093893) (lf 85771235688476) (lf 828753601907441700) (lf 112710479093893)) (node (lf 3288719403) (lf 9371783744745506291740) (lf 3288719403) (lf 3288719403)) (node (lf 12544182333624451366932) (lf 918836584336949306) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 139654621749478) (lf 909811796251590682) (lf 139654621749478) (lf 139654621749478))) (node (node (lf 5704491029) (lf 1026922976333217803) (lf 1071961177267748926) (lf 5704491029)) (node (lf 11585104751532957909018) (lf 136347495350312) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 6241755165) (lf 125351037157448) (lf 6241755165) (lf 6241755165)) (node (lf 3547567) (lf 972881982244192318) (lf 3547567) (lf 3547567))) (node (node (lf 2214846491) (lf 864776894657298456) (lf 2214846491) (lf 2214846491)) (node (lf 55530505183301) (lf 9371783753541599313964) (lf 55530505183301) (lf 55530505183301)) (node (lf 9003074085041039229124) (lf 9150611997831264501844) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 3506485) (lf 7969786150348663422988) (lf 3506485) (lf 3506485)))) (node (node (node (lf 2483200005) (lf 3539315) (lf 7969849206241004863510) (lf 2483200005)) (node (lf 26940786663461) (lf 139646433148952) (lf 26940786663461) (lf 26940786663461)) (node (lf 6376005711) (lf 1144026463994478646) (lf 6376005711) (lf 6376005711)) (node (lf 13503584176538181550126) (lf 765688911594078220) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 1433745) (lf 6040125451) (lf 7674737337554715590692) (lf 1433745)) (node (lf 16040452267) (lf 8412634117704157593628) (lf 16040452267) (lf 16040452267)) (node (lf 52232641372183) (lf 123157785346106) (lf 52232641372183) (lf 52232641372183)) (node (lf 9445854497302812229816) (lf 127552476479520) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 47832447049751) (lf 1138760) (lf 999917876880851032) (lf 47832447049751)) (node (lf 69823216672815) (lf 589864) (lf 69823216672815) (lf 69823216672815)) (node (lf 1144037465621381278) (lf 15435874376) (lf 1144037465621381278) (lf 1144037465621381278)) (node (lf 3211543) (lf 972891877848842320) (lf 3211543) (lf 3211543))) (node (node (lf 999903581552459926) (lf 116553870016536) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 1026937276495052932) (lf 112161729380396) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 131407277777123) (lf 15301640278) (lf 131407277777123) (lf 131407277777123)) (node (lf 3506497) (lf 6272568606372032331796) (lf 3506497) (lf 3506497)))) (node (node (node (lf 319495) (lf 3506557) (lf 7453250302382673575962) (lf 319495)) (node (lf 11745452195) (lf 85765531172892) (lf 11745452195) (lf 11745452195)) (node (lf 16040714439) (lf 737334) (lf 16040714439) (lf 16040714439)) (node (lf 811091) (lf 882786899952435220) (lf 811091) (lf 811091))) (node (node (lf 3288604689) (lf 1008900883591462956) (lf 1071957877524906022) (lf 3288604689)) (node (lf 105564995944592) (lf 1008892084881145884) (lf 105564995944592) (lf 105564995944592)) (node (lf 66526963769429) (lf 9371900858127027437632) (lf 66526963769429) (lf 66526963769429)) (node (lf 14093884496544902529118) (lf 891803994811842598) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 1261056276323049492) (lf 6040502283) (lf 8560226106682844512324) (lf 1261056276323049492)) (node (lf 1581121) (lf 125351037157416) (lf 1581121) (lf 1581121)) (node (lf 123709958062288) (lf 1008918473160212556) (lf 123709958062288) (lf 123709958062288)) (node (lf 3211553) (lf 7305577262904345001996) (lf 3211553) (lf 3211553))) (node (node (lf 2885984291) (lf 116553870131224) (lf 2885984291) (lf 2885984291)) (node (lf 126457663250566) (lf 11543461932) (lf 126457663250566) (lf 126457663250566)) (node (lf 9076843046387410583718) (lf 16643981402) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3490125) (lf 891794094777696276) (lf 3490125) (lf 3490125)))) (node (node (node (lf 614411) (lf 9060286488) (lf 882802288551657504) (lf 614411)) (node (lf 11068532857727317475340) (lf 8264916049926136627228) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 1008921229322190992) (lf 7822284280641524072506) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 2007269) (lf 882787999464062998) (lf 2007269) (lf 2007269))) (node (node (lf 3422740499) (lf 9060433974) (lf 999900284157935664) (lf 3422740499)) (node (lf 11437260579116744491030) (lf 918828887084204072) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 136354476007636) (lf 112155958018120) (lf 136354476007636) (lf 136354476007636)) (node (lf 17249067257) (lf 891809492369981488) (lf 17249067257) (lf 17249067257))) (node (node (lf 18143888236565) (lf 1035953267949748324) (lf 18143888236565) (lf 18143888236565)) (node (lf 5033746499) (lf 837764092583657516) (lf 5033746499) (lf 5033746499)) (node (lf 1876069) (lf 1008922871206690900) (lf 1876069) (lf 1876069)) (node (lf 3260715) (lf 738667307118886924) (lf 3260715) (lf 3260715))) (node (node (lf 3020202019) (lf 105558888153112) (lf 3020202019) (lf 3020202019)) (node (lf 50032947060803) (lf 102260621656118) (lf 50032947060803) (lf 50032947060803)) (node (lf 136904835916005) (lf 81372988268564) (lf 136904835916005) (lf 136904835916005)) (node (lf 3359067) (lf 891813891221798932) (lf 3359067) (lf 3359067))))) (node (node (node (node (lf 1597575) (lf 3457383) (lf 828753600967917590) (lf 1597575)) (node (lf 56628003282983) (lf 116554273030168) (lf 56628003282983) (lf 56628003282983)) (node (lf 130306155323589) (lf 125351037042742) (lf 130306155323589) (lf 130306155323589)) (node (lf 7315693613) (lf 134705745166440) (lf 7315693613) (lf 7315693613))) (node (node (lf 7526974222789667537028) (lf 85771235835932) (lf 7305703376888051138596) (lf 7526974222789667537028)) (node (lf 3154468903) (lf 105563585773596) (lf 3154468903) (lf 3154468903)) (node (lf 119311307530389) (lf 9371864826031473524794) (lf 119311307530389) (lf 119311307530389)) (node (lf 206716307161176) (lf 1044919785072951322) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 85771907383428) (lf 105562176667712) (lf 972885284000301124) (lf 85771907383428)) (node (lf 105015911211163) (lf 918836583665713192) (lf 105015911211163) (lf 105015911211163)) (node (lf 69825498701911) (lf 123151745499208) (lf 69825498701911) (lf 69825498701911)) (node (lf 3244301) (lf 936856483760046148) (lf 3244301) (lf 3244301))) (node (node (lf 2080595991) (lf 85767678558232) (lf 2080595991) (lf 2080595991)) (node (lf 97926090784102505085681668) (lf 9371810775139363586092) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 9003074085041038983332) (lf 139652204838996) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 3424567) (lf 936849886958714892) (lf 3424567) (lf 3424567)))) (node (node (node (lf 10000343173) (lf 3424633) (lf 8560181045397803286550) (lf 10000343173)) (node (lf 10920940892388331929636) (lf 139646433181720) (lf 10920940892388331929636) (lf 10920940892388331929636)) (node (lf 7449731147) (lf 14227767350) (lf 7449731147) (lf 7449731147)) (node (lf 17114718415) (lf 936825697434468364) (lf 17114718415) (lf 17114718415))) (node (node (lf 1695883) (lf 327687) (lf 8560226089090658467876) (lf 1695883)) (node (lf 1450033) (lf 954848888949997596) (lf 1450033) (lf 1450033)) (node (lf 1777753) (lf 9371981919621785370682) (lf 1777753) (lf 1777753)) (node (lf 1007707) (lf 101166076723236) (lf 1007707) (lf 1007707))) (node (node (lf 84023517546408279781031942) (lf 1008918475777507404) (lf 1071984267011932264) (lf 84023517546408279781031942)) (node (lf 106115691405471) (lf 1008918473160097832) (lf 106115691405471) (lf 106115691405471)) (node (lf 53332690018385) (lf 8265096220299510841420) (lf 53332690018385) (lf 53332690018385)) (node (lf 3408153) (lf 1044953869933412440) (lf 3408153) (lf 3408153))) (node (node (lf 53328528777241) (lf 864785690750451736) (lf 53328528777241) (lf 53328528777241)) (node (lf 56629748359235) (lf 954857685043019820) (lf 56629748359235) (lf 56629748359235)) (node (lf 131407277777095) (lf 1144040757645852758) (lf 131407277777095) (lf 131407277777095)) (node (lf 3342661) (lf 7969669061156398088212) (lf 3342661) (lf 3342661)))) (node (node (node (lf 1368199) (lf 3408255) (lf 8560172040397571784730) (lf 1368199)) (node (lf 1417261) (lf 954848888546983964) (lf 1417261) (lf 1417261)) (node (lf 53331750412365) (lf 1117015860944044086) (lf 53331750412365) (lf 53331750412365)) (node (lf 2023669) (lf 972858892500008980) (lf 2023669) (lf 2023669))) (node (node (lf 11879456909) (lf 11543863340) (lf 8191246172719034187814) (lf 11879456909)) (node (lf 3959873587) (lf 8412724189696705167388) (lf 3959873587) (lf 3959873587)) (node (lf 66526426865689) (lf 12885639232) (lf 66526426865689) (lf 66526426865689)) (node (lf 141304358887647) (lf 999890385868931110) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 85231410240267290920763402) (lf 126453166162006) (lf 8781695121958818873412) (lf 85231410240267290920763402)) (node (lf 175926222913568) (lf 123151745499176) (lf 175926222913568) (lf 175926222913568)) (node (lf 1859683) (lf 1144026463994593356) (lf 1859683) (lf 1859683)) (node (lf 3326241) (lf 8191020978444014092300) (lf 3326241) (lf 3326241))) (node (node (lf 6644097059) (lf 125351036895256) (lf 6644097059) (lf 6644097059)) (node (lf 57729259987013) (lf 9150593961442522431532) (lf 57729259987013) (lf 57729259987013)) (node (lf 66527500755045) (lf 126458870415456) (lf 66527500755045) (lf 66527500755045)) (node (lf 3293521) (lf 828752501322055700) (lf 3293521) (lf 3293521)))) (node (node (node (lf 1663115) (lf 9060401176) (lf 1044931877552914464) (lf 1663115)) (node (lf 130304007577771) (lf 864776894657511452) (lf 130304007577771) (lf 130304007577771)) (node (lf 5839167571) (lf 105565599039546) (lf 5839167571) (lf 5839167571)) (node (lf 8121147495) (lf 972859992011636758) (lf 8121147495) (lf 8121147495))) (node (node (lf 12013707411) (lf 123151745204235) (lf 8560172052492199690288) (lf 12013707411)) (node (lf 11437512784544503480342) (lf 11543085096) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 104576584825608357357895706) (lf 1035940071326974024) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 17249018049) (lf 104465953783870) (lf 17249018049) (lf 17249018049))) (node (node (lf 51129505521685) (lf 1117018060974129252) (lf 51129505521685) (lf 51129505521685)) (node (lf 13356277955) (lf 954857684640120876) (lf 13356277955) (lf 13356277955)) (node (lf 59930162274341) (lf 1117009263874195540) (lf 59930162274341) (lf 59930162274341)) (node (lf 3440941) (lf 882782497342226444) (lf 3440941) (lf 3440941))) (node (node (lf 6778331173) (lf 1144019866924613656) (lf 6778331173) (lf 6778331173)) (node (lf 13893214411) (lf 12482723894) (lf 13893214411) (lf 13893214411)) (node (lf 136355080093924) (lf 134703328854084) (lf 136355080093924) (lf 136355080093924)) (node (lf 3162463) (lf 7453367392674450538516) (lf 3162463) (lf 3162463)))))) (node (node (node (node (node (lf 548883) (lf 3375457) (lf 8560181044298291658772) (lf 548883)) (node (lf 125905692565637) (lf 125351037042712) (lf 125905692565637) (lf 125905692565637)) (node (lf 59928820162635) (lf 105558888153142) (lf 59928820162635) (lf 59928820162635)) (node (lf 15906463915) (lf 1103463281961631756) (lf 15906463915) (lf 15906463915))) (node (node (lf 81000833945388945089052676) (lf 126453166161944) (lf 936853181466918944) (lf 81000833945388945089052676)) (node (lf 130303739076749) (lf 1008892084880850972) (lf 130303739076749) (lf 130303739076749)) (node (lf 14295916739) (lf 1008908577555415098) (lf 14295916739) (lf 14295916739)) (node (lf 8523800631) (lf 738675010411200538) (lf 8523800631) (lf 8523800631))) (node (node (lf 12013756563) (lf 1105974) (lf 8560226095687728234544) (lf 12013756563)) (node (lf 16644571321) (lf 4832280616) (lf 16644571321) (lf 16644571321)) (node (lf 6241869901) (lf 1026937269984591944) (lf 6241869901) (lf 6241869901)) (node (lf 3227907) (lf 118759604944984) (lf 3227907) (lf 3227907))) (node (node (lf 86322065875085) (lf 16643981323) (lf 86322065875085) (lf 86322065875085)) (node (lf 14161600707) (lf 11543167020) (lf 14161600707) (lf 14161600707)) (node (lf 13134568226422339960868) (lf 1117009263874228308) (lf 13134568226422339960868) (lf 13134568226422339960868)) (node (lf 3244337) (lf 8560027917512914272268) (lf 3244337) (lf 3244337)))) (node (node (node (lf 1597587) (lf 3244399) (lf 7231916392896497319958) (lf 1597587)) (node (lf 88859811120685952352403462) (lf 1117009263874179096) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 936861435992506508) (lf 112155958018102) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 15906676941) (lf 1044949471014486096) (lf 15906676941) (lf 15906676941))) (node (node (lf 253969) (lf 9060139048) (lf 936849888569327652) (lf 253969)) (node (lf 7449600047) (lf 1008892084880998428) (lf 7449600047) (lf 7449600047)) (node (lf 9002984002601856041108) (lf 1008908577555529786) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 136905775325369) (lf 12349145120) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 1237015) (lf 6040387595) (lf 999907981276201030) (lf 1237015)) (node (lf 102816283967642) (lf 1008911876090232872) (lf 102816283967642) (lf 102816283967642)) (node (lf 105785658228184424395685918) (lf 1035951066443415624) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (node (lf 3244303) (lf 936857583271673926) (lf 3244303) (lf 3244303))) (node (node (lf 6375858207) (lf 10469212184) (lf 6375858207) (lf 6375858207)) (node (lf 125908377247941) (lf 11543314476) (lf 125908377247941) (lf 125908377247941)) (node (lf 61029808365607) (lf 737366) (lf 61029808365607) (lf 61029808365607)) (node (lf 3440955) (lf 7674737324360576057356) (lf 3440955) (lf 3440955)))) (node (node (node (lf 13221601413) (lf 3187075) (lf 747682203089240090) (lf 13221601413)) (node (lf 10994466657705893576714) (lf 1144037459110920216) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 14027448519) (lf 125351037157430) (lf 14027448519) (lf 14027448519)) (node (lf 1007735) (lf 81372987523092) (lf 1007735) (lf 1007735))) (node (node (lf 1695903) (lf 139647037456424) (lf 882806693175001126) (lf 1695903)) (node (lf 11215908654132681310224) (lf 9371900838335818137628) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 53332287348809) (lf 12885491776) (lf 53332287348809) (lf 53332287348809)) (node (lf 208915397443676) (lf 999889286357303332) (lf 208915397443676) (lf 208915397443676))) (node (node (lf 18143619768341) (lf 13690830859) (lf 8560262132181328658494) (lf 18143619768341)) (node (lf 140200551866527) (lf 116554273030184) (lf 140200551866527) (lf 140200551866527)) (node (lf 12986944728738600517664) (lf 9371900864724097204300) (lf 12986944728738600517664) (lf 12986944728738600517664)) (node (lf 3277083) (lf 6051198665889813790732) (lf 3277083) (lf 3277083))) (node (node (lf 87046200935750735069642768) (lf 94564040146968) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 98531217785703672605851654) (lf 94564040491052) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 131407143526567) (lf 1035951066443415642) (lf 131407143526567) (lf 131407143526567)) (node (lf 3293511) (lf 7231817312605183361044) (lf 3293511) (lf 3293511)))) (node (node (node (lf 9195012228) (lf 9060024331) (lf 972867685371379744) (lf 9195012228)) (node (lf 59926403964941) (lf 10469310492) (lf 59926403964941) (lf 59926403964941)) (node (lf 12396576851988690042896) (lf 15435874358) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 2023635) (lf 82472499150870) (lf 2023635) (lf 2023635))) (node (node (lf 936845489248239752) (lf 112159246352438) (lf 972878685991010346) (lf 936845489248239752)) (node (lf 20669939748) (lf 9371972895929856196636) (lf 20669939748) (lf 20669939748)) (node (lf 103972048137830297584173080) (lf 9371972915721065496640) (lf 103972048137830297584173080) (lf 103972048137830297584173080)) (node (lf 140204310257855) (lf 909820592344612906) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 102814874558611) (lf 125351037190155) (lf 8560289158177139441734) (lf 102814874558611)) (node (lf 106115624272048) (lf 1117015860944044072) (lf 106115624272048) (lf 106115624272048)) (node (lf 15369789635) (lf 125358016593996) (lf 15369789635) (lf 15369789635)) (node (lf 3309863) (lf 6051225687487578062860) (lf 3309863) (lf 3309863))) (node (node (lf 11476983971) (lf 918836583665713176) (lf 11476983971) (lf 11476983971)) (node (lf 57729796874309) (lf 126455380754476) (lf 57729796874309) (lf 57729796874309)) (node (lf 57731273269289) (lf 126459138850916) (lf 57731273269289) (lf 57731273269289)) (node (lf 3473749) (lf 7231871355800711905300) (lf 3473749) (lf 3473749))))) (node (node (node (node (lf 1138821) (lf 3514795) (lf 8560226080294565445652) (lf 1138821)) (node (lf 125355399856260) (lf 954875276826345496) (lf 125355399856260) (lf 125355399856260)) (node (lf 44535388872717) (lf 12885426230) (lf 44535388872717) (lf 44535388872717)) (node (lf 130857723248842) (lf 134702523645972) (lf 130857723248842) (lf 130857723248842))) (node (node (lf 112710479126669) (lf 85771235541020) (lf 972891874627551264) (lf 112710479126669)) (node (lf 1062944631225090188) (lf 7084387479601361141788) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 48933972254741) (lf 1116994970222919738) (lf 48933972254741) (lf 48933972254741)) (node (lf 17114800375) (lf 101165405634586) (lf 17114800375) (lf 17114800375))) (node (node (lf 1946361877) (lf 102263641784378) (lf 936853188446388286) (lf 1946361877)) (node (lf 34638576050203) (lf 125351036895272) (lf 34638576050203) (lf 34638576050203)) (node (lf 6510321693) (lf 1144030862041055304) (lf 6510321693) (lf 6510321693)) (node (lf 3350935) (lf 882809989696618558) (lf 3350935) (lf 3350935))) (node (node (lf 86321998758028) (lf 85764591550488) (lf 86321998758028) (lf 86321998758028)) (node (lf 8338874188302428700867) (lf 8264979109117012951084) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 130307766132901) (lf 123159530176596) (lf 130307766132901) (lf 130307766132901)) (node (lf 3391797) (lf 828755799320117260) (lf 3391797) (lf 3391797)))) (node (node (node (lf 1409392645) (lf 3482023) (lf 936849887629803542) (lf 1409392645)) (node (lf 126455045701766) (lf 125351037157400) (lf 126455045701766) (lf 126455045701766)) (node (lf 1695823) (lf 1035940071326974006) (lf 1695823) (lf 1695823)) (node (lf 69826438291535) (lf 76974941011980) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 1187979) (lf 112155286634507) (lf 7674728330355460833316) (lf 1187979)) (node (lf 16040468655) (lf 918820091662532636) (lf 16040468655) (lf 16040468655)) (node (lf 52232775720983) (lf 12482986042) (lf 52232775720983) (lf 52232775720983)) (node (lf 136904835801273) (lf 114358336749600) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 47830836387863) (lf 589831) (lf 972891881070067792) (lf 47830836387863)) (node (lf 35738356211743) (lf 116553870278696) (lf 35738356211743) (lf 35738356211743)) (node (lf 139653010940110) (lf 15301640264) (lf 139653010940110) (lf 139653010940110)) (node (lf 3178773) (lf 936859782294929482) (lf 3178773) (lf 3178773))) (node (node (lf 12819095703) (lf 105557411561496) (lf 12819095703) (lf 12819095703)) (node (lf 1026937276964839618) (lf 918828888023990316) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 65427854647335) (lf 15033172054) (lf 65427854647335) (lf 65427854647335)) (node (lf 3375425) (lf 8560262104693537964044) (lf 3375425) (lf 3375425)))) (node (node (node (lf 7231862348606289805445) (lf 3416479) (lf 936833390257373210) (lf 7231862348606289805445)) (node (lf 102815948431523) (lf 16643981336) (lf 102815948431523) (lf 102815948431523)) (node (lf 14966972619) (lf 139646433148982) (lf 14966972619) (lf 14966972619)) (node (lf 1007715) (lf 792714907404861460) (lf 1007715) (lf 1007715))) (node (node (lf 2214731789) (lf 954857684640038923) (lf 972878685722574886) (lf 2214731789)) (node (lf 105564995961004) (lf 10469687324) (lf 105564995961004) (lf 105564995961004)) (node (lf 48934106505241) (lf 9371864829330008408128) (lf 48934106505241) (lf 48934106505241)) (node (lf 17181868268) (lf 101166210940966) (lf 17181868268) (lf 17181868268))) (node (node (lf 10330573015638421454868) (lf 14228185172) (lf 8560199085085080240196) (lf 10330573015638421454868)) (node (lf 9371810785588751483038) (lf 14227767336) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 141302345490641) (lf 13690912844) (lf 141302345490641) (lf 141302345490641)) (node (lf 3490077) (lf 828743704692031500) (lf 3490077) (lf 3490077))) (node (node (lf 87046201075363972785569808) (lf 102258474139672) (lf 87046201075363972785569808) (lf 87046201075363972785569808)) (node (lf 113263053914246) (lf 1144008871808516140) (lf 113263053914246) (lf 113263053914246)) (node (lf 9076870068535266394310) (lf 1144039658134208602) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3195211) (lf 747678904554356756) (lf 3195211) (lf 3195211)))) (node (node (node (lf 106507) (lf 9060024344) (lf 891803990382395424) (lf 106507)) (node (lf 59926403915789) (lf 7527046286976412385308) (lf 59926403915789) (lf 59926403915789)) (node (lf 123709085556881) (lf 1144050653250650166) (lf 123709085556881) (lf 123709085556881)) (node (lf 1728691) (lf 792716006916489238) (lf 1728691) (lf 1728691))) (node (node (lf 3422724115) (lf 9060401206) (lf 891813893100847152) (lf 3422724115)) (node (lf 30239992635415) (lf 94561624227880) (lf 30239992635415) (lf 30239992635415)) (node (lf 136354476007636) (lf 139650862661696) (lf 136354476007636) (lf 136354476007636)) (node (lf 1153061708849987774) (lf 1044928581165973546) (lf 1153061708849987774) (lf 1153061708849987774))) (node (node (lf 837755303000948874) (lf 15033491552) (lf 8560289168072744091736) (lf 837755303000948874)) (node (lf 140750441873584) (lf 15435874344) (lf 140750441873584) (lf 140750441873584)) (node (lf 15504007331) (lf 139651667968076) (lf 15504007331) (lf 15504007331)) (node (lf 3162411) (lf 7231817308207136849932) (lf 3162411) (lf 3162411))) (node (node (lf 15235113123) (lf 12482723864) (lf 15235113123) (lf 15235113123)) (node (lf 12101532535098593321028) (lf 102259413696566) (lf 12101532535098593321028) (lf 12101532535098593321028)) (node (lf 66527500509225) (lf 139653412798566) (lf 66527500509225) (lf 66527500509225)) (node (lf 3424599) (lf 7969786154746709934100) (lf 3424599) (lf 3424599))))) (node (node (node (node (lf 1138823) (lf 3457381) (lf 747680004065984534) (lf 1138823)) (node (lf 30239321546787) (lf 13690830872) (lf 30239321546787) (lf 30239321546787)) (node (lf 114912724082829) (lf 116553870278710) (lf 114912724082829) (lf 114912724082829)) (node (lf 130857051963562) (lf 792723702625468452) (lf 130857051963562) (lf 130857051963562))) (node (node (lf 112711552835717) (lf 918820094950866972) (lf 828755800930730020) (lf 112711552835717)) (node (lf 3288719399) (lf 7822284264148849655836) (lf 3288719399) (lf 3288719399)) (node (lf 12544200348022960848916) (lf 918836584605384762) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 2039929) (lf 936833394015862810) (lf 2039929) (lf 2039929))) (node (node (lf 83418980732527781374738436) (lf 12482723851) (lf 891820490707484740) (lf 83418980732527781374738436)) (node (lf 11585104749883086422042) (lf 139646432886824) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 1826911) (lf 704584) (lf 1826911) (lf 1826911)) (node (lf 3383707) (lf 1044939576282251326) (lf 3383707) (lf 3383707))) (node (node (lf 2214846487) (lf 85766739034136) (lf 2214846487) (lf 2214846487)) (node (lf 42336097181701) (lf 7527136367765052981292) (lf 42336097181701) (lf 42336097181701)) (node (lf 9003074085041039229092) (lf 9371972926716181774420) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3522869) (lf 855785093665898508) (lf 3522869) (lf 3522869)))) (node (node (node (lf 4630683653) (lf 3252619) (lf 8191210135125922136086) (lf 4630683653)) (node (lf 57727112241189) (lf 123151745499160) (lf 57727112241189) (lf 57727112241189)) (node (lf 7449747535) (lf 116554273030198) (lf 7449747535) (lf 7449747535)) (node (lf 17114718439) (lf 792710509358350348) (lf 17114718439) (lf 17114718439))) (node (node (lf 1695889) (lf 123151745089547) (lf 7969885242734605287460) (lf 1695889)) (node (lf 12819226791) (lf 8486421093999130017820) (lf 12819226791) (lf 12819226791)) (node (lf 65426780905495) (lf 9371954898024021098554) (lf 65426780905495) (lf 65426780905495)) (node (lf 9187586568371679461560) (lf 747687707224096804) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 84022336846697872777953286) (lf 954875276826345483) (lf 1044953873154637912) (lf 84022336846697872777953286)) (node (lf 69823216672799) (lf 136347495497768) (lf 69823216672799) (lf 69823216672799)) (node (lf 1144037465621381278) (lf 16643981384) (lf 1144037465621381278) (lf 1144037465621381278)) (node (lf 3227927) (lf 999913475613114448) (lf 3227927) (lf 3227927))) (node (node (lf 35736342749213) (lf 123151745089560) (lf 35736342749213) (lf 35736342749213)) (node (lf 8412670172895966150788) (lf 9150503889449974857772) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 128108608643271) (lf 1144039658134208598) (lf 128108608643271) (lf 128108608643271)) (node (lf 3522881) (lf 828744804740546580) (lf 3522881) (lf 3522881)))) (node (node (node (lf 581639) (lf 3539325) (lf 855785094605422618) (lf 581639)) (node (lf 12550791339) (lf 837755296490520604) (lf 12550791339) (lf 12550791339)) (node (lf 16040845519) (lf 1026943867054456886) (lf 16040845519) (lf 16040845519)) (node (lf 811059) (lf 891794099207192596) (lf 811059) (lf 811059))) (node (node (lf 5436088337) (lf 1008900880973791243) (lf 7969876236634862157862) (lf 5436088337)) (node (lf 1466419) (lf 1026906483659063324) (lf 1466419) (lf 1466419)) (node (lf 53332287332377) (lf 105559156768832) (lf 53332287332377) (lf 53332287332377)) (node (lf 14093884496544902529086) (lf 909818393321357350) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 1269787) (lf 9328869462) (lf 8191327254005001420868) (lf 1269787)) (node (lf 35738356162593) (lf 704552) (lf 35738356162593) (lf 35738356162593)) (node (lf 140752589668568) (lf 1026932871938129996) (lf 140752589668568) (lf 140752589668568)) (node (lf 3244321) (lf 7453151215494289850380) (lf 3244321) (lf 3244321))) (node (node (lf 6644080675) (lf 5771804696) (lf 6644080675) (lf 6644080675)) (node (lf 1035941177349128326) (lf 8412724198492798189612) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 9076870068535266164902) (lf 17046683738) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3178833) (lf 936830091722489876) (lf 3178833) (lf 3178833)))) (node (node (node (lf 1155211) (lf 112159246352408) (lf 891809487940616224) (lf 1155211)) (node (lf 11068532859376786243596) (lf 8412490002516081475612) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 123159329751184) (lf 8265006138411358617658) (lf 123159329751184) (lf 123159329751184)) (node (lf 2007253) (lf 891795198718820374) (lf 2007253) (lf 2007253))) (node (node (lf 5570224147) (lf 6040240139) (lf 1044936280431722544) (lf 5570224147)) (node (lf 11437512784544503578662) (lf 954857684640038952) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 52232909840411) (lf 112156226453576) (lf 52232909840411) (lf 52232909840411)) (node (lf 17249067233) (lf 936845488643768368) (lf 17249067233) (lf 17249067233))) (node (node (lf 18143888236557) (lf 15301640199) (lf 18143888236557) (lf 18143888236557)) (node (lf 5570617411) (lf 864785690750533676) (lf 5570617411) (lf 5570617411)) (node (lf 59930162520101) (lf 1026937269984608340) (lf 59930162520101) (lf 59930162520101)) (node (lf 3309867) (lf 747674506507845644) (lf 3309867) (lf 3309867))) (node (node (lf 6778298403) (lf 1026926274868150296) (lf 6778298403) (lf 6778298403)) (node (lf 99739700883462732043010058) (lf 1008908577555300406) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 136355080093924) (lf 134700241846294) (lf 136355080093924) (lf 136355080093924)) (node (lf 3391835) (lf 936849887495585812) (lf 3391835) (lf 3391835))))) (node (node (node (node (lf 1204363) (lf 3178857) (lf 7231871356900223533078) (lf 1204363)) (node (lf 56628540153895) (lf 1008922871206674456) (lf 56628540153895) (lf 56628540153895)) (node (lf 114912724033677) (lf 126450682888246) (lf 114912724033677) (lf 114912724033677)) (node (lf 7315497005) (lf 127555697860712) (lf 7315497005) (lf 7315497005))) (node (node (lf 7527046280383705464964) (lf 1008892087766876188) (lf 7969786163542802956324) (lf 7527046280383705464964)) (node (lf 4228243499) (lf 9371810766343270563868) (lf 4228243499) (lf 4228243499)) (node (lf 117112149942421) (lf 954865381624414266) (lf 117112149942421) (lf 117112149942421)) (node (lf 206716307046488) (lf 1071941382837223450) (lf 206716307046488) (lf 206716307046488))) (node (node (lf 116558702747794) (lf 12886007872) (lf 999906881764573252) (lf 116558702747794)) (node (lf 102816351084699) (lf 102260353220648) (lf 102816351084699) (lf 102816351084699)) (node (lf 53332690001951) (lf 125351037190216) (lf 53332690001951) (lf 53332690001951)) (node (lf 3260685) (lf 972885280779075652) (lf 3260685) (lf 3260685))) (node (node (lf 4228112411) (lf 85767946993688) (lf 4228112411) (lf 4228112411)) (node (lf 97926681079912863791333380) (lf 918828887084433452) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1892455) (lf 9372062998708729348180) (lf 1892455) (lf 1892455)) (node (lf 3506487) (lf 1044936278015803404) (lf 3506487) (lf 3506487)))) (node (node (node (lf 11074084997) (lf 3449251) (lf 8560226081394077073430) (lf 11074084997)) (node (lf 1333122667058085924) (lf 1026943867054456856) (lf 1333122667058085924) (lf 1333122667058085924)) (node (lf 6375989319) (lf 1117009263874179126) (lf 6375989319) (lf 6375989319)) (node (lf 17114718383) (lf 972854494453497868) (lf 17114718383) (lf 17114718383))) (node (node (lf 1302663) (lf 1105960) (lf 8191327236412815376420) (lf 1302663)) (node (lf 35737416605737) (lf 8265096193911231774748) (lf 35737416605737) (lf 35737416605737)) (node (lf 53332287348821) (lf 136351925076026) (lf 53332287348821) (lf 53332287348821)) (node (lf 1007675) (lf 882795696045457444) (lf 1007675) (lf 1007675))) (node (node (lf 86871553228934) (lf 1008918473160097803) (lf 8560172060188781084734) (lf 86871553228934)) (node (lf 140200686117051) (lf 1026932871938015272) (lf 140200686117051) (lf 140200686117051)) (node (lf 53332690018337) (lf 8412670172889455689804) (lf 53332690018337) (lf 53332690018337)) (node (lf 3490073) (lf 1044957168468295774) (lf 3490073) (lf 3490073))) (node (node (lf 35736342732817) (lf 94562832187416) (lf 35736342732817) (lf 35736342732817)) (node (lf 47834058006599) (lf 8265096202707324796972) (lf 47834058006599) (lf 47834058006599)) (node (lf 131407277777063) (lf 16643981398) (lf 131407277777063) (lf 131407277777063)) (node (lf 3162439) (lf 8191029990041315360788) (lf 3162439) (lf 3162439)))) (node (node (node (lf 1630343) (lf 3441023) (lf 8560262112390119358490) (lf 1630343)) (node (lf 26941055131685) (lf 85767678656540) (lf 26941055131685) (lf 26941055131685)) (node (lf 53331750395977) (lf 1144037459110920246) (lf 53331750395977) (lf 53331750395977)) (node (lf 2007267) (lf 999880490264281108) (lf 2007267) (lf 2007267))) (node (node (lf 14026940557) (lf 102258474139659) (lf 7969930279830390702118) (lf 14026940557)) (node (lf 3691405331) (lf 8486511165991677591580) (lf 3691405331) (lf 3691405331)) (node (lf 66526963769417) (lf 8486511185782886891584) (lf 66526963769417) (lf 66526963769417)) (node (lf 141304358887615) (lf 1044926382142717990) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 85232590831888008332066826) (lf 1106006) (lf 7969930297422576746566) (lf 85232590831888008332066826)) (node (lf 106115691389105) (lf 737320) (lf 106115691389105) (lf 106115691389105)) (node (lf 6913040483) (lf 8412724216084984234060) (lf 6913040483) (lf 6913040483)) (node (lf 3309861) (lf 8559955859918876213260) (lf 3309861) (lf 3309861))) (node (node (lf 11208532131) (lf 126450682740760) (lf 11208532131) (lf 11208532131)) (node (lf 48933703852103) (lf 9371954890327439704108) (lf 48933703852103) (lf 48933703852103)) (node (lf 57731273498697) (lf 9371981940512506298464) (lf 57731273498697) (lf 57731273498697)) (node (lf 3342673) (lf 7231862348601457147924) (lf 3342673) (lf 3342673)))) (node (node (node (lf 1155085) (lf 9060433944) (lf 108863999754272) (lf 1155085)) (node (lf 95119232770189) (lf 918820090991263772) (lf 95119232770189) (lf 95119232770189)) (node (lf 6107603027) (lf 9150449853951027707962) (lf 6107603027) (lf 6107603027)) (node (lf 8121147479) (lf 999881589775908886) (lf 8121147479) (lf 8121147479))) (node (node (lf 14161191059) (lf 123154631229494) (lf 7674737344151785357360) (lf 14161191059)) (node (lf 1573049) (lf 1116987273641295912) (lf 1573049) (lf 1573049)) (node (lf 104576584816600607743361050) (lf 13690830920) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 17248821441) (lf 107764488667204) (lf 17248821441) (lf 17248821441))) (node (node (lf 51129505521677) (lf 15436144742) (lf 51129505521677) (lf 51129505521677)) (node (lf 13624713411) (lf 94563771793452) (lf 13624713411) (lf 13624713411)) (node (lf 13134568226422340206660) (lf 1144030862041071700) (lf 13134568226422340206660) (lf 13134568226422340206660)) (node (lf 3457325) (lf 891789696731185164) (lf 3457325) (lf 3457325))) (node (node (lf 6778363941) (lf 112155286896664) (lf 6778363941) (lf 6778363941)) (node (lf 13758980291) (lf 1116994970222805046) (lf 13758980291) (lf 13758980291)) (node (lf 16644907238) (lf 134703463071814) (lf 16644907238) (lf 16644907238)) (node (lf 3211615) (lf 7674728321559367811092) (lf 3211615) (lf 3211615)))))))
set_option maxRecDepth 524288 in
private def p34584 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1eaa977c51d178d1f463d687d0a5db112c21452eb80de0344134803101094ba60758147026d4b9e14780dd05a54b960ef92e38572496a3b8c0b3016e14e2125c7710495494601f91b68e53114c2ec40ad8e5202b201dc03b00b24942970c0b3017e01a296fc0e50892032a96ec4b51a91018600d801300c14b6e9368088951f29ec1988a8e80d7010403552d9855e0b4a96bc0df03211f3e42487cea5ab01ec15480caa4bf02b492f8138a5a7017415580caa5a302dc06482d0a59f112429c52cd88ae14e2965c0b705a51cb639680aca593128427a52c78166031416847238e4602b2962c213044920ce42788330cb54b0e1968b02a583012408e52bf86ae0b1a392c00b015a1c9438252bd81f24ae295dc0c908ed4ae602d81b102814ade0f0828c8287016c0a147c98f5a1f2295ac35f05a549b693680ac84ff011413f92b383c2082292ac30f015a49540ae52b18eee0d72957c30506d54ab634b8304a55703e409f4245861e0912954c5030902146427d52a1818a4a82953c2bf06b94a9619683588f4b213c3d252a390521dd2950c0b305a54a7e3578308a53b1f7c3d68720879f017c223837d079d1dde41e87b28e1f1c3c3ef470b8eee002c401870a84570aac115529b8d364a66363883b109e213294bc23d252b1e4c3b5c82f0ed54a4e02d80f902854a4623f84dd0a0a48da389c7130fd14a3e23c8546a51b19ec34d528b90ba1fde42787f6907b20fc41e472b8e5602b2944c7f1101e21823f1c84f0fc54a1e0a382e8a4470b6c17447a386b2488c3d146d98d0a147436c528585b60b9a941c2dd06660c5242cc85b10b248aa940c2db062a1e8c42d88390d3549fe22580caa4fb115c29a527b83560d4a935c0db24d504fe02d81af027d49ce16d92728ee302b439287708edf211c3b75279807e478a93bc8370ec949d60d7814580b60512033c059007a019a09ec053015a497c09e527385ce485c18a527190b61e8a937c0c706a51e163b8878505851c6e424871aa48b4914161519d8cb61b1c8ce88308e2f1c5c36c524b8cb6492c408526780aa499a936c723108e1c62935c0770076026a934c03b007a063a387c0ad0e1e1cb2393c72701591f0e41b87c2a4cf0764112526586ea12d41e55263807e46d2160c08505821c6c3c2c8490f09498692f80ac8f131e240564737906e1cda92fc737106e1c9a3c4c7290e7204da386c70d0f11497615b925b80ba08aa92cc8290e8d1d0e4248742a4af113c29c47bf908e1efa92ac7430e4b212439252538ea6071a0b6c07902d9494606d8060a49f03e409f524d8eaa1cc64248730a497216c41847678e1a1d9a924c2ad01ba0b42109c767015a1c34395420b8416004c1095247858249160568783108e1c8a921c05d056e077c11552418942048291fc67b0dae48f68c78698a477017c1be83d2a47300540148208a3230104031471790b21c5c425c84b0d8d1e8607082d082e301e40b8434d8cf646421a5c34d018a0d2a38ac7150f41485e90b87a283d707a40f58670a46f124c91ac7e90d3a1c4e3898842a46719dc36752318a1e06f42a3522f811e10b2916c15b030148ae33d921aa417482c3d1522990761e3e427878e8e2320f438887b306b1489e15e8358a44b032429b47b5901a1c4c3da835aa4471c5c3d752218d0e1b6290fc1c306b548763d7879990b61e6290dc6bb0db11e463c8835b0e221eca90cc859242f216c3c6521585d2472e36391cb0f21484e09882f8a4230b6410f82f68fcb20fc3f2520f8d1e1bb239fc7130e7d48362678e7c8feb216c3fa520b90b620e2904c7110f3a0be2903c4b9240b1f843f6c85b0fd9480e3a69201907e1e428ffc08f031947f634684cb23f704c425d51f98cbe1b3a8fbc2b304b547d631383a7084947ce34c880b8a8a11e641e883f101511c623880b708f147c637a86b2a3df1a1c19882f6a3db13048f5c47d092147a600880270761479e0f181e1064d479619f8322a3c7016403351e181fa04728d7c385235d477e8ef8f3507c23ca235cc6fb0d71477e8ea8f3907c63c9a8eec11d004a083a8edc6fb0c011d861618761108e1e0a8ecc0b3016e14c28ebc6f90d9d47561f583df1e59474e02f83ce8e7320a439c45c18b6e170433851d1817a030c01551cf8b0e47363638815239720fc42851c983c6079433851c780be11341e751c58d1e14ba8e1c6af09e9470622b80caa37f03fc24551bd8d221ada3fec8470ff946ee33986b8a37319cc34786b4a36f01640708064a36b016403251b38d1e1a4c2fb51b1855e19128d7c07d089a10022a7c54f0d9d46b62248477016614d28d3c6ff0d9d14ce03e837f234d14be29980c70a5d46ae2238476a353112429a43d180b2111c1e8406380b2038c03151a7882a111420051a5888e0f3a8d1c68109c61a728d0c4f9233f1b1c3fa919d90b6212a8cdc1e704b5466634d85811076204e4278812a32f1b1c3bf882f10a5465631586cea327140c27d51918d361b5c8c7c839231b216c42c518b8cfe134434e5189821205aa8c2d1851b1e461e2618daea30b132426a8d7aa30717bc26f869ea3031a0434e517f890e1224015517d8d3a1934173517b8d7e0b7419583128467079c1588232a2f3140c35e8519090213e28b9c4c708be45ca8bbd1771832137c62251778992133460d5175843e08f28b9c3c307d9) (ReplayFast.packedGroup 6 0x2d416753e1a4021eca9efc3332302463c90d53dd813206429edc36f265a156a9ecc55f0b014f5e23e84bf09254f4623e93d0a7ab151c9e9c80d10c14f4625f86d909261f9442f41258dfa1b3a08fc1250022047a9e7c2b306a14f3606f8474a7970e141eb43b985d6195c2c243af875e00541dc53c981be027a9e3c04708360dfc1d853c585b21e5c17353c38fd221429e0c2d906620d648f7823505cd4efe28d85030a8d4ef63f188130afe195424853bb8a220e6c20945018a4214029dcc3a709514ede37f8552a76b0b6419882f8a7670e9c2cd53b18f4e480491153af84a60c9a91bc4c3246d4eb62b2860ea7570ca419153a9901215129d3c51b09f94e96038807526f611fc3fc93a38fca124a9d0c67b0d391f663dd87d8a73f20ec34e539d8cea4be29cdc11b09514e662b4856700554e5e22d8544a72b1354249810d03214dee282937aa7271ddc1ad5391822a060a9c7c4c327014e361298610a7171b1c323869ca713212c16d9271062d4e1e94c8698a70b094c190538385b60c5a9c0d2990d394dfe95487f926fb20f434e537b88fe13fa93dc2b3063a49ea9bcc0550f8e1f0c3b387270006089221ec075087a1c8a9bbc01104114c968ff80cb00ee06320e2c1c5264a02129bac04701394dce024820ea6e315ac307536f80f214ac065801902d54db6315842aa6d716843185369855a0b429b3c085264a071a9b2c0e100d504de0d182f1026d4d8e0698033081e022298ec62126394d86168935f819211ca9aec01102854d6e07282d0a5eb15cc97a535987120e1c338525580e60a7c92a424b80e60a7c187824aa6af0ab41af9348a6ab0e0c1d85353888e0f5a9a8c47f09f14d3e93b8222a69b14ec23b534b81c201a29a4c0e505a54d1e4169345804a04729a1c7df08d54d063118614a67f48741ac533d8c7a1baa99dc01123694ce62b28594a66f140c41842cd855e0b3299ac2af05a14cce0728472a66306cc1a4532f867a032a996c2ad03664b7a8e0c1b323814cae32293298ad61852993c625051d4c9638d8754a647089400483c6a643114c1eb51c18576470298fc45307a94c762b28614a6370df498cc45323a54c5e16d8312a62b1644989c3b3262300a4107530f85ce1e3c3d88358a61b1abc300530b850e1b3a1b0c3610d9d4c261be91d2a60f0844982c02907654c0e35784f08ec31d8411252538e46494a980c2bb0c891e1606a8784a5ff06cc29852e9a392084296dc373078d4b163748536a57f188c367528385760d423c2c2950f094a0606f841f013d49ce312828ca4cb1b1c3db835a87070e0c1c08670a47f0aec36f8350a3731bd48dc522185ee477e3cc878c83ab0a5412f81d50f0b1e1412351dd807a46d28c9c851101a151242dc297046a0b06068803104d20b0242bc6af0bfd0b0603782c090ab01bc96d485380aa4b1238bc6bb0e2d213e3409280848b01cc122484d85324afa21dc43b24c90d3635d834c9093176c8ef48478092477241fc19725d1019602f8064906f1afc939482f8d7e4a0a416c049041120ae35d923e90531aec91045018d7a140227ec6bd09f913e635e84f882bb01c40ae422380aa088a044c06f0111091e039824682bf01c40af43c780ae0f1a042c06f01090fe603a83f8878b015c1e243cb80ae0f2a1e4c057079105860388160844f0154113422580aa089209cc053027104ee029813a826f014c09b43f780ea0fda043c06f010d0fee03a83fa8dab1aec36a43138d7e0c4a27fc6bd09fd13ee35e84fa90471af48c943178d7e0c5a18ac6bf06291b5e35d86d68db71aec36d424980e609223f7c83f0fdd1e7641f879c902b20fc40a4821909e21323e9c84f0fa51dee427877a8e97213c3a54707906e1c1a407c83710411cce41b87328e47211c3914703908e1c0a3dcc84710451ede3dc87b68f531ee43d447978f721e5a3b6c7b90ed91d463dc87508e831ee43a0480d901e20323fdc80f0ff51fc640787f08fd3203c3f447d5901e1f523a7c80f0e9d2076417881c8f9b20bc3e64817905e205a384c85b0e111eb63d6882c900b1eb440247f38f5a1fca3efc7ad0fbd1ef63d687bc9007200c415475f90061d7a3acc8290eb11c1642487048f7721243dd46c790ae1b1a428c8550d8d213642686c6906b214c363483190a21b1a32dc8350cb51c26418865a80171c2400547078e0e002a382c70500151c0e381800aa5ef065497b422b80ba08aa954c6bd25511b6635d86d8a3ef01ec8fb51f18ce647c235cc6730d7146f633991bca3c301248f051a580be46928d5c0e32355100603e8400814701dc051409f80ee027a2cbc6750b2d08be02e822e845b0174116423180ba08c212dc07b04b5466e03d919a8d6319cc35844a58cee1292034c05900d1027603b809c813701dc04d40a180ee02820a0c05b0281165633a85948b3b19d42ce45998cea16622cdc6750b3512ae33b84aa894f19dc25344a38cee128a254c67709511ace33986b28d6f19cc35b46b58ce61ad28c4c079231105ae03c816a82d301e40b4416f80f205ba1e9c05f07a50f5602f83d4a38f0e148e352fd81c6498a119c05d04654bee37b86cea5f3189c367524f80b6493a97bc07101da05d40ae52f58ae200aa979c41f08e54bc638086cea5471e4c3bfc82f0efd0f5e02f83d68f571abc2794747a5461d1a3b2c765106e)) (q (ReplayFast.packedGroup 6 0x16c02c94b9828e39c2a5bc0591d4d52d673d81471cb552ce00c800d024152c602c92051e6d47f628591fca95f15ac2ea54ad80be449aa55c331105252a61ac88638f6e218a47dc2351df5238e47d81c311c5527e3c782e8923724a443a81c3123524764ac81c312395276a4e920500b60164a4d8e7aa93b5274357868f018602c423b949ea94f04c4491549f80be017402c800d0036527c10794951e4e3ce476c85a512fd529606080b105a5528e19f836c8f3f1fc43cf54a1a872488aa4fc059293e3b0c02e8059046e3b62a4fc0591e71527606180b100b211dc782549b90de229e4598131114d526675e82351de1525e472821f1259525602f805d2927158c2ea549180be0164780548f801a006c1075205818602c423b51fd88fa523c90291fca91f044c9eb548da36a522e009925aa9130a5c429521da43a0d6aa43c66b0cde07c2a42c10701fa062aa41c37307b60f12a40c1d3054a0892a3fc04123c551f600a801d004600a48bf84a6a8f711541eb54798c7215ac2e75477883651d61bf8400a8e707ac92d547180a60694395546f871a19c2a36c0fd00260472a35c0b1015e0dfc025802aa8d30a741135467820a05023bcc2470ef251963d68630a8c706340c880fb02e1518633f86811895517ea2f89a302262b02a2fc10f022a2882a2ec83b102615faa2dc6930dd5515630d945487730e641dc84950caa19642c2889d05d10ee63f387eb102e1e5c1dc54598cae0baaa2bc64b0c9a50f2a2ac3950bd215faa29c6cb06d9514633d8698a7a3142c9e8544f831a062c021809ea89b15941268610a89704640c854498a06146c27c53298c56026414652978c3a07ec15f8276a0a70cc41ad4935808e028a48cc07d00f64ca2485c9351232099c43694491216230c4c1821f252e414c2fd9442a52f01dc03d8629051a0a3c15e81f3252e4a12a24c07d00f6512498e85f8a89324d405d802124b621b448588c31306087c8694935a892230c4c185e712695126a2586912891512e2ed886d288651264c49447918617bc49a54458d22510e37e86b2a8671e3c175426784ce2462829c0bd017601f403d86650d221a3c7da41118a260444a1f505184d23e3a80ac1fb0b0d23761728670914b4fcc2a34267921650cc43688dd286e22944b580bb00ee01ec01080790a12056c16e86bf20a63db480a82670d8e1ea418a82f124b6414247fc07d00f64c7403b8023001e188c47f5441907646027dac6450c2d3ece29886f09f6318b436b49579fa23f140bb8f4e922320ec3c7922291ff0ed421548f985d223ce3cb88450d39238603b807b051a0a24314942c913f160444ec8170f25226e16c810f05d1226616c82e8912b200c39548939f9a05dc7a343f587e60fd4392488f86660d32441d1cb250921ee41d878f250921b6182943710d921ce26b887188fe124a436d43310f621c4436810f10e6220c0ad80af001e46d403b80791c5a05ec742486d801e02bc8da888f10da226444d8131241a2252438c01f001e0474a19807b00f221c4447889310da0b74174878d0f32226c16e8fb49133227405e80b909d2226c298889f0262146473f4871803e003c08e80bb0042496ca19887111325104439489990e2007c007811d286601dc03c891112ae21c643d801f001e047405791b5286601dc03c88e110e23ec416d82e90f2a1cfc3a788990a1223e244cc89902aa06f447f84e91cb922660a5818102b623e243dc87b1f662384438888f11da0b6c17487950fd2144ca1f88f290f72264087811510f52266436811311313ed634681311f6a0be27d9c01f001e047405791b528663ecc4368e430262226a7d9c01f001e0474a19895710e601dc03c89119f6204c44884957803e003c08e89569f633ec47a081771f65255ea1980bb0042496ca2082dd00f601e4174878d28863ed409882f112ae056c7e14fb59f6a0c3c7d8544385ba1e64938831502b6255c909c68d2425510616e807911060ba40ad878d1f623f0c93882f1062950fe23e84c5092550f6249943b85d250e63cb87eaa86f01dc03c818ca86b003c0108208a86702e400f81408b6b16d43385431906a205c2bf542f851a02ec05782d2a85b003c010820ea8570be4a11869aa8531afc41054258d025092904d20910bd509ea1182f8a82b1e5ca0a542585f21a74a11c7151089508623b8428a83f0b6c90a541d8a3613eaa0dd1df05f1506638984929ee705ec0ba8f72a7474e8c4185417a7861242a0ac8450d35504e023809e8d93192432a84b884df1e3c410826f05d907be36481ed83da07bc33854118fee20242a3540f83be08b2846c043281d422e845853d0a864232845d1570a82422aa07c0dd04f6027aa06c1ab063a05a2a05c4190d9d502622a83d4a80f0aa41685405855209e4a01c1e104b550062f185dd1a5d216642c8838a7e34fc40658079064d4ffe3408698a7fb10242028f52a7f74a2c27d53f98c2e188c20042fd85fe1ad217ac2f50c9a0bf29fbc04902414fd62e6822ca7e7203442853f180f60acc06553ef8c4618429f6c10702e1497e029925ea7d701342c8820e8ecb01340154339853e076417882270eca0ce29f4c2cb0c56024414653e7888216841e353cb819202dc030822c835306a40808140a4c311349e5413b832e498409d53e5863a47da9f1c28505ab037404f42cf85aa) (q (ReplayFast.packedGroup 6 0x3c0478383df1e0916a606180b108e612dc17985a911de243c48343c1852e074c134885501120f0438e92770449243e02f80591c0637fc1ed8dfc920f188c2a748bf846a22fa47ac235291123be25b82f30b52107443f854e91cf1a3c35848a7a82a226243fc01d001a19dc33a83b48b53530c4af43f5883a11ca179c4b705e6152c2a880591c0a0e5e06180b1257e11ca179c0f500b20bcc1cb8f3707b22044790439781ea12dc179887f0a9a0e5c1ec805907ea204477f43f580b20fd42d48f230d5e188430048978c5218022d4c4a1114d0fd600c800d246604821cbc4b70a9a016470086cf05e6016407a8f0510fe3ce435785a900b203d425b94b309423c74757805b1cf6030c05f801d0a721004797889711ce0164061801d08023cbc03a805b1cf6065c02e8ed9016201440068395072e103471e818727c6027c74b8ef7050e18a4079829701aa3b0c4b281d307e9239e43b89390262239a44bc0c1017e02c402c800d26de027474b8e3d02ee103444b487f80b20f841ee88111e390bce07a805f00b23c9c17983e710223c62179c2f300b2017c7808f2d0d5e016c73b84bd130a19fc34c88390fda12e4240887f026223d2179c05900be3c0479686af12c2016402f8f011e5a1abc795805d1daa016c73b84bd018602fc47782f305e21a64788883b0f1e14e41819223067e243a438c50510e123ce4799222914f007400683b50c4e0ec2408c4a1296516be23985a98c4e180225bc94f12dd12ce32682e886ef20ec3c7889885df017c02e90db2996436207ac0f503bb017c02c8e5683b715440ed841d0d9d076e06180b108e503d602c8e5f129e03d4453887509e6397207ac05900ba392c02d8e431ca2030c0288e47032e531c72e854b1cb625fc483843307c20f6406b86af01ea0f0c25984b703b6089c0ee806f00ea38aca3b8e58844f016402e8e4b018202c415182971ca64ad472741dd832e02b439587590ece089a0edc0591cba39443578df500ba392c0e981dd03b6392440888390b22160c34c897c844f065c1138131060e0d540e641db83ba076c38440f580b237d402e8e4b00b6390c028886b12c20bbc1bb82a305e21c9c09e87c3000e03d407b83cb0b5e16a4a68437780b2258c73142ef8b5a0a9439387c30796001c1bc8377027a0bcc17794d18d321c2441c54c7829612c443e49639ca60d3437489628f8b11dc72d47398f8a1f0c39c8727000204e24a7c53b114e253ca6354cf8f261dac11f54cd87ba3c72a63c8a711c6030c058805908ee13cc79a54bf8ac6165a47dc8fb1dbd52f630085ff0ac6166aa5dc0c10162180431482d0a94f157c2bf548f8b224dca2ebc78f05d9174e2eb86650ba541360cb8f409eff1644a474f719ee241340bc8f7e9ee305ec0ba8f70a9330c6c17254918cf61b5209dc2f1054604ea471c8a711c6253e26f84c712c1238e02f894f00b2238c79452c98c560264216494f914e0f7c1f083d9130a1a7c41d87e32592253c28591ed12bd4b2696488a707be117c4a283d900b2238c78f83a70c014b2645383e107be0f6402c8f3d295a3c8c9648e611112051ca4d4e2d9076248e3c782e6923b246c7238e2b02ee391248dc91b1c5e05e4742491b82f605d4716490183fe18742c348e389e6229e02c89231202229c47186af12362474a4883d91dfe12844728888a9231abca48491da9220304058805d00b2007400683d91d9e3bfc1da88bf0b220b4ca4c491b914e240447186af00b2246c753490780be016473083e11cad238e47188a700b60164483891b1ccd241e4718889294e241a471c8a71112248ca4d891d295a04c447154ad80be016c02c8e8107c239daa4dc05f00b23ad41f08eaaa3e31a3c8f850158c3a4052a4bc3c31fe9229e453888892ff017c02c892d9cae0f6472a48e580b252ea455c5030e2d229e453895f120e04c448086af00b6016473848a78dfa2404491805b00b222ac47288a707c23a04a4d805b114e01641f08e8107b23c8c353801d001a24b4a4a83b5094239844acc1471d6924b602c88a707c2017476f897f043e0f0c47748a78d4e017c02e8059001a006c76a8f2d114e179c11b8ec1041e52544bf48a780b2017c02d88a71ced239649180590d6652f4a5683e11e7d22ae472805b00b2529c02e88ab1cd524ae31486ce9157016c02c800d003622ac10f892d0d225254495820f03fa39a248fc1130931240648f887500b23ceca5f94bd12b21bd4358890112363ac2480c05b00b239f4a4d805d00b23b6c02d8e7d001a006ca4b820f1d8a08d477c835f1e2a0bc40fe8900923f016443a89230ce602c402f805d00b60074006801b299a52fca5e89590dea1ac448f8e7d1e523b6c1ec8f1f2936531c10783b31d8a08d477c835f241e1b3c3159334923f222402c8eb112de070c48f54cd80b23cea987c2d9261d531e2fa94c6a997017c02e805929930f7c76a54978bea525aa63c907043e25faa62c2351df1527644e82e692b3030c05f8536925339bc0a48e4e9247527443ac8751252256427089229253132c267892890eb221443a84c710f952f606180bf29795276a4e80c30162016423b8f34a987017c02d80591e7639fc2588f2aa98312c44af54bf818602fca5f86f50a6d52fe06180bf0d6a52f63478536a9633c1c0a58e70a93b030c05f949d0a6e52c2a5dd4b71ca2) (ReplayFast.packedGroup 6 0x3d2101c58d0c010036219887f0162017402c801d001a3a8ca4d8e2f0d5e37f475280d9052e0f041d9809f0aea16342c8825d1d421b3c01a81d3046a15341018eb30ebe12d4435947087830164717841b29361abc22d860123ea13c21dfc05f08b600dc07a801900b200bc0698865077e1064274949b1d5a10241e091f50c010f0602c805d1d4621fc028801d001a0ecc43b858d0b223a841e089851d49106600e800d29361abc20c83b30b1a221220cc45b23ea1c721dfc0370032219443f8419077e0e9c36786ad0e3b1804a4d43bf8e3a0efa442c00d003a0ecc03f887f00b2526c2c88dfd1d420a44752826911aa117c4654419803a003420c887d8c420eca38ed49b006e006400e80c30802219443f8419074e476c36743c183a60a5c11a808907821c74096934e90cb4c0ca4d483f88ee3aba1fad3f30a910efe02f83bf127a24e425a88e2877f117c4b7421b82f6071606781c4818319d48d340bf891619c201bc0372982017a01bc05f043600dc1df887c806f086c02c80f510ca3ac402e8edb0032017c01b82f11e2a02fc02c8eb11e6a37ec44288bf0ab502fe0cb805d00b23b6c07580c3016201449ab8ef9052e0354056925f0eb212d4a618477018202fc05880590a7607340e3835502e605d41a8936f1d3100de432819700b2017476d80eb018202c4028883f0e6a0fd43c480d7019e035479a8e3f1df2381478f8373006e257c775827b05a10fd602e80591db60a5c1518ef912fe3c5210dc05901ea04de0a38eb0803303d408688e500b238ec782805f086603d402d8e7101d6017476780c1017e02c40288ea710ca065c06b8dfb110a006439b8137107e04e477e84b51e12086c0568759039a071c1aa817302ea0d449b78e8e8437016402e8ecf043621ba00cc05900b639c40cb805d1d9e014400c87570e4e071c151829d02e605d477e83f51dc938ee06180b108ee016402d8e7100be3a9ca63887d1e0e12d42a58f089c0b030c05892f2896f04ec43f80c3018202c425b9348834b069425a81389c0718a41d94dfb8a7637ea700c71b010937fe14d843c9bf71504471494582f625124afc07303b21c124a2c0cf010d1d1608b87330e89017e02c805f00b639dc07a8eab10d3051c44447c98b2a0e5e33584a883b7076c2a0896e83b7238c4b740f5818602c407a847703b6017c02c8397082b3c0477f83d91e090e5e0ed839708291f1602f80590b5f3aa475783d91d55105602f805907970f2c78c8f2707ce3cb21e5c95f1e460f6479c439790d21eac07ac1db10d203d402f8059072e0f2c75580591d52016420a83dd1d6a1abc2a887c5044f1b3c28b8226882b0f6402c8eae879752dc1cbc5af0a76076c43480f500be01640cd83971bf63c0477f843f07b20dcc78283cb082a37fc71c44158e42030c058805900a2006403780cf00661cb4151829d08e63bf47728403010e05cc0bb83f5a81a3a3a1e5c05900be3c0402d8e71096a10fc06180c10f9220141e585270b3e16b436886451e190e5e0ed886901ea017c02c87c507ea3c647008f2d082a145c1cb805900be38ec78c85591e4e1b2c207842d1289105628b8dff0ab21b2c20a4dff8aa237fc3674e0180b2017c1f38f27072f15441cb43f590d2076c07a83f50b5137fe06180b11bf310842394df380b6016473a896187b239ea4afc3e129991f1602c8019001a19dc0908df2844f1b2c11385588b53016c02c8df71cea0f641ee8e7b1d02154435785a88b5f076c434805f00ba016476a8ecf1da60f641ee8ed91dbe1544357805900ba37e42d4c2270d9d10563578309234e13ca113c0c3016216ba044c269011107762b1859483b721a4006801d03b601641d884a103ba03d402d85a883b721a400c800d248203d40ee8869044e1f140ed895f080610fc02e805900a2396c7258e61082a169472c843b06ea1f043e783f892bf03d40ee886912be089c3e281db096a0e4425e85db0d5e0fbc3e688410d3e25820edc87f00b6076c7dd47c5844e1f126fed4bb130b5294408c3650d9d1f1602c80c301621f12113c0f503ba10fc4af886900b20f847308811074e089c29d91c2844f01644c2822700b6390c0d2840300a21c3c06b8e468e1f1c3c234498580de01d4715841b1cb120460ee895f07c20164730930d10d1077640881dc92ff0d7ca524811902221a24bec7130d3d25963cb82ec92c71544367495f90d201644af84a11ca1257e006805900320484728494f9e020f6c77f490f8cfe1a72463c69b24520ba245fc0c1017e1bfc37b835090d303d402f805b00b221a479483f51cf921a607a805f00b601644348e77095e257a434c4ad12bd16a61fa8e42896f469c23b43f5896a257a179c1d910a50bbe44e85868447188c2394213853a499a09dc0c301620fd207ac2f3096e03d402f8059003616a4424813b1e520bbc7938f2d07ca3c64a478ec10ab61bfca5288bf1de904ee02f80591092006c09d8f351e7a0f642198f1f291e3b142ad805d00b23b6c0e9805b1cfa030405f86ff0dee52947588ef901ae08d410983511e29084e14b819700a20bc41ab822310d2084a09dc05f00b2212402e805b00360f7c1ed8ed91cf63ce478e84b1291e3b0c2ad86ff0dee1beca528eaf1dee052c11a88c7118a0354028867b251a20e48c686d5243611041ab88690275241e42c928c91df)))) (q (q (ReplayFast.packedGroup 6 0xb9aa37c38b28dd25964b286c69b57130c26a8daaa78b4f14363552f8f2e0baaa96c4d5157f0454a524ab3956654b4556850d157d54b628785151a792ace288850b0a262acaa95c045013954a60e09264aa47206440d87970fd2548c1755527857a0a2aa92c4d5294b515ca52548d86625232a91c659092d54869148698aa3f07cc173551d83fa4f62a8dc5dd0d3554663ca87970fd21b1c3288496aa2f3eec24b55158a3a2292472c8e50ddd544e23f847d1b455446193950f864206ac0b5550da39a1602a85c2d91c59542604b828caa0f20ec3fb9178aa0b111423b55038d221762a80d3df0d3953fe03e917f094612941bf8119005553f629084f8a9f71a142908716a9f34f4c2a254f7a9ee349669284e5147d53de26f84e3140d53d60638350a9e714746d1539b87524e6a9bec67b26f953c607d811ca9df1bd48a954ed86624a62a75d4bd0b393b9633f8ee4869f0acc0d5834ea7531fdc9d454e982ae4e0aa73c027002a0482a72c02502e1538e08682e8a9c3044c17454df8ce61bec36752b1a5621a72948c1132521537632c82e6a9b71a1c19886d6a9b304340ab818ea72b20ec3f19394a9af1be437554d589b2348aa69c47d1b4d534634985630bb1485e90b9316a99b1afca0f54cb865a4a349059316a98f1fa440c54c3a44648a494654c1a33e4deaa5dc6930bb152de1c6837f0b294906920885ea967130c26c8d16a95b226490c86d6a94b1a747ecc83b0f1e1f8c7ec543d897a50f2a4dc1f30722166aa47ce2d0d3d52363c88898a3370cfc8cd520f8d76483aa44c83b0d3d12ce410883110764804259869aa90717d42b1940ca8d307040c241dd8bea07729e1d3c3092d51363578ea6a81b1a442e753f9a4020bb29fac78d05cd4836098920ca7e7045408989aaa01b135c80653df8bae20ea424c47f28911eae42487aaa7af14846d653ada77a20ea4cac115022626529d3c04d041d48de23e9236a74b48043fc5389802a083a9b7c65d0d9d4dae26a8498a6cf0b2c148519b8df2466a092c6730249216642c869ca6af0cb4655534f873247b2981d1d30bb148de08a867f246d4bce026842c86ef0ddc8c052b58fd61e5c44c5299a7264602933c3ab24ab081c2cd5241907a4a3291ecaeb022a366a916d20105d1483e410883b251926860898115134120de1968836a40b20ec34c51db90f61a728eac115238712648ced43905d9466e30586f0a2a71a3c37750d9838233b2844c4d309aa12fc68c500d89a612fc5014fd989263eee32c82e89eff1afc9c4453f8d7619ec9c0453da5321a7a247c4bd0a7e14f42a1908b091e3f6229fcf7f22a614fc8444f7f891e403429f8fd69dcb13249c04e3b8d0e4f7a717c0cf26cd067e0cf92548497067c125484f8d7e213a01bc5dd006d381606c82c68673068c19c444188824daa113c625044d022601880889bfb0aaca4648738a0a21ca280c4810a0137ee28193a6848b0a7c122484d81aa213221dc057087537de0f4822e9be706b40b54945805e2512558c625289929de15c93f4930b0cc4414497f8a164f5a4b7c50527490196070806492bf18849d64109835a0422473c6f511cd24f60d6918891971bd490747d58562466a3c0c5030a1a24ea209c62112f2232c03780750c3201cc31288db03fe09d43c087d508260e54499493980e201cc9c148f5856a032a472c6690641238e0ff827491ab077c92d48cb8c46251a462c113287d22fe27486b491671a1436a4889867e1bb2442c5e103f618749ec487f855608c243bc0250022083a437c1df045d21ae2b286210b2d21a69fc861090cf037c050486583b251a242ac6f70ddd20fe28285130a222ac23e2c7c51ce11f665248a17073628923e2c14b1d4d1f0607285548f573ce48ea8f3c8ebf034c21b88548e3b142491647058ce20e0c2d4c56f0055154633d923d0da9153e1938352873f16f4a3d4109821205c201cc03907ce15ec1cf454d8c4615c41ff860e896f12dc0fc81fd14ed12de52981ff14c910660d78350844f094c14541db808e026a0a9c3e5081e00cc069843306e6054ca4187c10f861eec3ed839d09ae11920a9c3e5081e00cc06984c509960e743ec846481eb131426584d11b21017e03491e3016e00548e940518c3615fa01bc67d0abe517434d401985b24672006c019001a017c02d805900ba39f473583df07b60f8c73d8e751d0204ec25b8e6f240a00dc73f84ad1efe39a411a88b2806f016c02c8df70a9d006602d8059001a399c02c800d00b6006490281db1cf5006601b805b00b2003400c805f1bee01444b140f189ee39e2028c13b0b5100de006805b00b239eca56805f1be600dc7bf8e68806f016c00680591cf6006402f8df310fe52b435780f51bfa39bc06c83e10866017473584bd00a200d40e9823510de231443388b3052e0f0c1dd867f2912089434c87631072210c38287ed0e7e03c40a9819b09750036006803701ea006402f8889028e1c7420c84f10cee1f1420c80590aa2152c7598ea907ba089c2a6471d89e6106602c86af0a9a0f7475440c38a0a11fc248400d801a00dc20c805901861d7c09d8eae8187030c05880590e3a20fa3afc87f0d9d1c762a88eae8a9b016475a441990d203d21e0c6d5231e1a72006c0f510d200321dfc1d311e9003601b8019001a1eaca4d400d877e017c01b8019001a) (ReplayFast.packedGroup 6 0xd42b2dc5e90bd62cd2ae5c6ff2b9547ee29091faa9a711fca6956598a0a14446145657855a0d42b2acd850a0e350ab29c33106b147ee24091fa95ef07fc57b4469a53a11a2a6ec79729b95816b02884aaca31a143438c4ca7f717b45af47ef89021fba6adc6850a4212049fd86d49a8b356c28285071a89356e6c385111ab557061a38165064540561ca85ed202955961cd839919ed527623f9564974b0d14ae0832088db11bc23680ca939327242728ba48b5352742c0456d8ada16a2b27c50508fe593629093aaac9713445235649874212a2944c6850262261494484baac8f138c26489c4a75720ec41c87f7231a4eac27d5645ab8e4aa242cc67b10b14df636c937d10bd4dfe264937eac871fd427e55998bd62dcaa44c4d50a164e2c41095990af65222b20c0d908cd2c262f58b08a73f1a049cf563f82ae567a3f7c68d0fdd58f6a1c84968fdf04c43f7563b87360e6467f47ef8fde13eab1cc685090214849fd921aac6f37242828d8eac6b2cf42838b5cac671bd48a9961f0a6158c604a8190a9c30b64a70554783fe551ab17c6190d9d58b628c8dc0a7ab4f5490d49018bb62402b15c64b104550462658503255214640e19410ac53375c9548dc0a5df146c9775219930a4864a9856278a36147451553f983fe4fe413a55f58a1657d2b12c1fd15f95506aa08b34ac47487c9f082e8ac431e3c39e561f8dea232c22b91528fdf1fbc25d561d889e14c2b0dc1ff17a9570e34795c2ac334d641eb5617a98e161aa1dc113287558560218120ac270ae4a39561182265532b01c595009a0822502d6031a261314502560f8d3a463c36b537f8cfe4dfa7d9c0c9056a3ecab06c4570a613ece37c8fb2ac1704140a156098d261bb2b03c0c708e955060e195410d8d58163fa84faac07130426d8a2c9afb004c6be56018ff21f9406155ff9af6131c68555fd8a2e0ca4a7755fb85fe47c2439c113287621caafcc2d72a3d57deae893cf864e4f3c19155f58a063612af9c0250052122aa9dc1132a7557c6a19885cabdf02dc29b55ed9042217436a46db9042217436d55eb872647b2af4c11310e5579e16c9214aaa71374aa9538f8ac6166291ac67f271d360628b86ee801703b40054d559aaa36020aec681246a030a005c15d24b2002a405c80b0d3957960098029076136066c0850d0a0634ea6c0cd3d0a0e3602af1ccf30a1a34129c5d38b0f2e0b9c329864d2701507623f941c969b2d342f185e5165d45f624887eb0fd21e5c421917c969b34242f78b4cabc31a0433e8c3aabb70b84190542185b21a0417b536b857e0d62844c07700fa02bc05e9420802f01e400b95d49b23142c9b54d7d804a0482513d5d1064103d66c890892b92289c07a8d7c9b2336448c395daabbf14748fe4d919aea3644aeec4cd1a09576e69584c11b6155de33d9576abb3147428d8da6abaf113c2289536abab0c8c192807b2ba1574e03c807b064924c649884d109ca344a498ca05099a28b2006c00d1261574617082e30055573e2869214980f1a0433f8c068f031e0420955cd867e0daaae5c33f255d572626484e31461571e0ab818aa71721149c555c581be11daae1c6f505f9570615a86ecab7f19fc3408c44ab7b1b2c37655bb819214c20e3c117249a071aadcc6f9067e1bbaadbc4f3094556d627984aaa75314649d49178ab67138c51a55b188be34827ddcfbb09f556be22f8ba68d6f17d435b55ad897a12aaa71c47b0cb2538aad5c66709361ac2a54d4a90dad56a60fc82e69167148445955a78baa1744ad2c45523a5538ea7184a8ab474724104492392462172ad0c15709fd53f624094fca7f34fe43be559f821a062aacec1f92a61566e3409380ab331af4aaa5597904256563d8835cab2700ac1708704a4631474918554f84d20bb23f7c7ef0ff154de37a9536a337466c37c954eab2319fc9c0522da45a191c32988f8ab1f4a34ac6d1991076195c491549d8c9a5272ac5c1bd030156263a6875124021b1c32982e8ab071874ac15587890213e2a79c51b29e5561619886d8a91b07fc0fe8af89b97043c0dd948c9acb372c28385031ac9372e6e5850d1ab5560e0ff93c4ab0307fc0fe8afeaaff148428d8db0aafb02541d4842caaf7117c2a255798a062982abbc67d0cfe36f28a4c3eb07d20f8c8a455758cda0c82ab9c04b076548b69c088310c9a48b2ab8c1f916c555be08684a8aadb227c1764add95ba14342878ab49abf14545314add9abe145456e556b809a012425453aba456055c9d555699b12141c6a347118e221a6aab3c80b28a14c3e198930eaacb12046be55638c3a20826d4c47d1b5155860ff81fd15e5541ea838698aabf14142888d56aabb200c3e3555b8226124aaacc39b282d357628285111ab9555e02683b4aaab11fca0b539f85b220cc9cf53bd87364ef26aac5050a22142c6aa5553822652925e7c015236927365c48bcf02622732aa8c4d518ad2d2e0fc8b4a9bfb03846fe554f867e2392aa6d43b0931552e16c84b705cd55261df8f48aa8f07f458055458a3a1b522d8c3c30bc6133434e8841103a16c2384c2d90d161c22913c329244d2bde0fe8af6aa87227417655418f6e4a9aa9fc113132d54f60ff950baa164602716c2d91c5a1a72a9dd43b118954e60ab8180aa6f1a3c375551b8cfa546aa9ac045014554ce0ff953185b2)) (q (ReplayFast.packedGroup 6 0x9c211ec1f90479451e0fc9284a217041433850e987c23c02873c5650c2a4acc2cb5083808e4a026a2cd451de102c60588610a0b745c48a386d322dd41661988333163136ee33d960e878319ec1e04d5d8a1a35726b9cc7f066630426aec45f0a91351611a8ece9a1f45fc01581190949336e04c842898eb0cb418949f1865627c2626d627146e14845164c05a01a57fa51eca3d141b146451a4a0385ca0e0a43ac04b02411dbe63a833318091546198832d17fd13f63ce885e89a703f407f8670891f0bfc3594475891e3bc2125d285065a485a124c87b2519058610f91ee816318942b281610b2e08142ca804d0c2a0dfc228807d080251dc99482af05a602c401593dd01f606320b0c62509fa092431286750b2205840ee92f082c31594312861508a2191412485650c4a1854228862d016a031415782b90576189499484750aca185400e84010a6a009c1c581710aca189430a9329235e16442ed801d0cea058436786a90d56128c26985512bb2444c893913121a2416c87490f500ae10cc06c81d9049515466948ce11ac6363c65a8393065a442a269cde31a7236746b7845f09a505860f9876f1be237846ea8cbf1bda146c942868302c10926312801d09fa1544124482b8a0e53ea3e2c0cb011a518a3b7d6630d3620ec3c79285195e32ac66085211989154604c9329055e0b4c059946289fb0a3c145808d25b1092600e862529be159430a8451040a0924a3a8594891f08e4767424988a2159433a8401004e0e2c17286710b761a520b0c78d0f2e463442286d50d3637c200ec4fd0cea159431282530c221854228824908020e2c1bf85950b3600740b0807d07e2123c31b88752ad2023416b828d057a1542269c39309a645422a8c5db03e61b3c0c681910dea055c0868d651baa0bac3c9878d0ed61fd427f8481189a2d648ba8dba891f13f42a886750aca189412986110c2a1144124840107160dfc2ca80150c5a1b3c38081dd0d521aac32291b12602128c23880b5018a0a341928d55236a14d40ab81870352123c3b78d5b1e0e1f145018a2d09a6286a3b7ca0d1e0d123e78387c5146e123c50e44fd8cea159431282530c221854228824908020dfc2cd81f302c215441f8862d29be1b3c3b786f705ae375427e828103220634086815705d61e348c687f51be2140462694db19b513f62a8824902c218942b282530c2a1844228840106fe166c33a838b29be1b3c3b782d70dee07cc00e807d0c5a0a3404684fd095204340c382eb064a1e34194918d1be2594436b44fd9baa35146f8862d18d61a1c27e80cb02ca0c940c58329021a57c436b44fd8c5a0aec19281571ab636fa124c5510aca1894129861500fa184404c926726520ffc14782af040a0b4c058802b02ce06320b0c5510aca189412986110c2a11441f8862d0cea10041bf838b0b3616540f985db1a1e1b3c37b876f05ae058414082af05a606440c6810d02ae092425e869f286620ea124c4a30f82145c6628d5d049213f43fc920105d50926124882a998b4904a484249a9aa36220b0c2530aca189430885510cea1854228840107160dfc2ca8d0f0d9e1dbc16b859b0d2e0c040f98027003a01f41f8825d051a023412484a302c11dbe193832102ca48fa124c5db097a523a0b0c6f70a76176c31681611ae60c940ab816501960a4c31d95770d3620ec41c87f7231a4dec124876f25fa155428b84fd292235723b7c1410f8a3314b3794db13a9092618590f321ce420c124876f0ea535ce8e0877588e615520b0c53b1ae60c2c0b990f321ce0a54124877524b21d64841923f032605940b09058a10705cc888908306ae03540cc81ca9a1f18942b282530c2a1844228840106fe154434b85951a1e18dc2ff55698642525637286709a1f1a5c33a92f09057315466e8dd7066220aa43ac63f01960d1cb3a455190ea19d4b3882530aca189430a861108a2343cab4866f00fa0fc43168551080200741bf9677265e0c940ab816501960b241468187024a12a46b28dd5293a13fc3fd88611be25944abf86d490eb19d4b3882530aca189430a861108a2343cab4866900fa0264933932907fe0a3c8eb95d1236252542c884770859154643a82530aca189430a861108a2343cab4866f00fa0fc433a8401003a0dfc2ca932f064a059406582c9051a061c25482530c4a343cb3b932f064a0594065863b2aee176c34c883b0fee055cb38862d1aaa154427f937b090235d46fd8d7e8aa355dc34c883b0fee3724b1495d90aa14cbe19d932e90eb21d433a9671230959de31f833f019659d60b28324ace318948d3556980fa0c9c19081650676032c00e8401273a0d8c9944d0f811a0b2c1464875897a159431282530c22185422886750d9e469c687866f05c2129408d887529fd343e193832106c64ca41468401030e51dca3e4a0d9a1e283426d84c11469343e6bf8a29099e343a6aecd5d2ad1331666284c3198a13744fa4d73ace235ca506cd1b098a2832b39cdc1099a34e2ab6c1ff2ad959c62618da6acdf28a42688d7e9ae728742688d72acdb59b45d184e5138959b626684d1137d59aea598d7b09a22892668ccd109b2130c5d14cd1977613345d04cc5998a1334668566982ca14e2b33c2ef05cd59962408bcaacc719ec3408c6cab1f07fcac756618bd22e9ab2fc0b501660d42b2ec5390192) (q (ReplayFast.packedGroup 6 0x6c410142c59cbe14cc21f8e5906ea13dc1fd42039cba390c0a584b1133903a607481428363152c0d884a5091205020e6c1e70b7e08b20bfc19b032e3efa09cc2030c9a0b141e780cf28fe21f40b9817702f605fc37f83550a7619dc72b8e45035206ac72181972dca13a42a58e5f096a181c7e281cd0eae1cdc09c80e902d5181e1e78e570a96397c21f84bd00ae01bc1aa853b06be258c7278619083a181c3ad872d248e201404185270a7e35423adc295053639343028e628c0f353c6df80830bde2f2c44b8e60858b21f4a3f817302ee080c37f83550cee12842ab8449137e1b3c16280fb00960472162d2ab019e14ec7328b5b00a6065c0e6875b0ea61c3474682c51d16181c3028e951bfe3a7ab77c59104215bb60f691f6add31a5c300487d8dfe21f41b556e58aae24f4252487da8fe05cc10186ff0cee5b942ab84a12dd25bac40889bf018e21f2b75c6ff06d95ba60bb817b1c895b9637f867704064cce22489bf06d9380e1d98027023926fe367841d2665193660c82030dfe19342508557009651fcb7296e906da06cc20e8677259e1b9c19f8a031c0626fab74c64d0942080c60c841d0dfe5b9e2ab844926655b960b994f12dc90b16130829505895b960bb8173023a03e45adcb5b1d3137d61ba8439078d306633b91a696b7052c732464d8cee469c32684a5097a51fc5ad861902f605fc6fa93810d0219fc60c49bf93fe020c4df56e1828a5b7605980c708e51936a3f817b02ee05cc37f849b0c9a155a5adc17b02ee05cca3f86ff1a6e13a42ab84a50c9b24f472242038dfe156c274864d1a6e51fc37f855b0ab24c6c250867709d2469c0bd8e571cb60f841018e608c9b19dc8d396dd0dfe156c250855902f605fc0bb817328fe37d4b7086190dfe156c25083912dca1924326867f1a362d6c17485ef0f26398440b858d0afe36dab72c6190dfe156c25e9380adc70044b6a56e19c8a14b443ec16b004e0044311887cadbf0b7418a56dd8dfe156c25e817f0cee14fcb6dc619234d3f16a5c81a91f895b660d88144acfb59f472756d7809a00ac1d282109ed701cc0388f6aada703acb6956d5804e0eca501c029004e280ab69c197028e05ec017924da49a07323dec1471e9d1c863de8720ada3038c03456cf807e083c10486290b292b7e31294de95372b7c4d281c315355b3637d855aad97158c2fa85968563079c158925aa6f3235401f80b523694cee01e812090a705140a180b3267500269bc83c7000a00244294a999532070c0e0899c953327d40de8a98ad930abc96591b0ad8f110c21b8544ad5b1884b5656c5888618d2b61c05300aa0bea241c7370e0e120ca6a558d857208c2a4fc113293d16a6ac686490b515636ac6869aa94b045428994a48e271c4c48756c18862119a108c04d04215afe36581dcad7b143c452537d89924df2b5dc10d09495ae622784008a4b14940af87430ffd5ade3118124996732cc1998c56a79b14244104417809a3e52080c4172799016e02d95d5020200aa978c68725e15ad62d685a322514826343920910515ace1918663257d5ac60f5822e8073101401c56af81da06540af56ad8aca18423e5c7e30f9536061948d80ad5715ac9c656a98d0a482436c56a78a1a2082b52c4f309495a8e0ad92a8ad43045444c569f85b60c52b4ec2dd05ed5a6e2898498ad333b3c2d68f00a833506434c55cd85ba0cac17b5595a71a094caba538d8c4a4e32702c29b1c0909be0a3826eaa9f1be4ae653b381324db2933c6ff0ab1454e315926681a3189c9d9408981a20222658c6f522a51e2635d8cb08e73014c3c4435d80a61ce2137c19729a909b61ae86c104da09bcaca435d904220c43d892012a9e0d729e9c54527a6486ab4bc2cb0592032ab4ac507106150ee46282db2875454e34786eb0576454a321c6930c861bb2b49c115244557ae28895ea8763012c1d856918e3a480e9019222ad1f1bb415a8ba5064a041c0b55393a7261a6ab46c2db2d17043c47c568986860d0406556878dee0d0437682af28a55a1628d8828a6cf02349b35683808e012c0c4568180ee01f42154017817202ec1a88016acff159c1d28594acfb051c73749cf865a273aaf1d5e30a16144467c567b8a1a3b92b3cc48902e159de0c8818d01f64fda22cc52f08b1509ea138cf0aceb00ac0b395d4acdf0cc438856018a3a464a424d601109152e675394b91ca149369268116ac1f0b6cb075651874e10b2ab4c25f06b14ea628193a899631af435f8cb0a9cb0e9424384a8a1c7097c98b509780f201ec1935051a1c6414484b50e5a9ca096a84fc61f08be14341fa509982e206327cac07d2ad13e460d983229f0b3e148728f9504ca427a7c2cf8504be09a47c84f859f0a098484c562786620cb45ba560f865a0c52b03c2a9055e1842b01c0b32c0d439e2b2859721ce57fe0268594abe319b40f19602aaef06ac0b85377804a4ddaab4c37f005550cea198e5c800304e40008722a9ab03ac09c5433826e39f21c5c38b080102c62b280b08f231e44173416382c6062a9dac6872769509e661832b18dd4bf6196835a9b53444489a86d32271361ea4e8da91b0d4bc6a9891df27694b6625a8d129ae719eca1393a08aa315446b94bef865a2fba961cb17164a0cac5955281a0b24b0c5824d459a8a3af2498d5c9126149060fc9171857e) (ReplayFast.packedGroup 6 0x674482895d028239ac098888687ef17b445d40f380f23a2405c801f01e60fda0cec01f017202ec010822d033a0fde0a08e6a833b02ec010822d00fa3b5c21c80771c6601e4744807b1d961b4402b80bd017203cc0ce8edd0dd23b441fb84b11db614c42a58ed91d46034c0bb819e87ef24942ef895a833b01e4744819d00fa3b5c1ba84390046003c25a84f70a5220043ff87c30f9e0f141fb83dd08060ecc7694ee3817a02ec03e807b1f693ae63e183c69c6b38d475c82691dc53916349856b1c8925ee4bd932d9312176c348932d0d661b2c48c532d8d2202ec03d802100f2176c92d85d50cda0c9c436497ba65a25ec2f088c2a65b22ec05d800f004208b476a8237041e3b02988d4cf05d54c362f581fd27be4a32983d26126a610a2982c029004e0b92975c6270b29398e2b18e62872f0e9c1cb80d0a57b09ec15683270356032a94ac6c518f717ac63d52558aca009c129938d263a49362288400a48f01ec03e931ca40f18a41d69254a3e7094c11390f7851e412e06e809ca09315a410280d09fa7143c4104fcf87fa10927e4c45126013f1e4ea811513253f161fe860e9f87186c2d44fbf8d025054a984f91809a4c441da4f7da91a55c45eb4f7b8cae0b9a72fc61d1cbd3dbe925857e9ed3107c9ba4f318abe50c2792c68127253bb66c985dd1b313b9e2f58db49d3f13745174e9b8226293a626c99d022a286a51ecc4d147a291a749c6250ad61842746c1fd049108f694a823c9d1715ac31b86109d0f0cac8bd83590482549a73fc5132429398e15885d89cbf07fc2d44e59849e0c9a722c6370b9d37fe009930499d70adca394c7b83fa16a2606c6290b2d2e161d384a296b718dca9b499786661a042f2899728464a32568c457089e4dc24dfc1ad1f2126a634986370ba1265e10f969c91f723ec764494580a6015c73b48978cf61874ac7487daa6e4cb446548638a365242402c67f0a3247ca0e3c0eb032e071a3fec0452791057626a815c8f47012c251475da3d611f4903475986660b7418941cb84a60c9419081071be504e63ac813903951d6e313859c8eb305ec0e5475782f605d47b4475399d631ec1998c0c8e87066406b872c8e67111c1ea471fa2f60cac3d1471b8e3642ac87b823521a51c6e38d823b046e430a38dd09b0472425236ac51b231a1fd4b1586d48e0f1be4b4486ee8c9b0e54028460790c6414a293c6fb09d21ac221fccd926ae370221dc43b02f205d47be443b9ede05ec825435386a63d52160c2c11e910fee7e381771fa50d4e7ea81771f910b067e181771f9d072e7bd81751ed904e60bc9048819f03bc0678b7081df03bc09c8b68827707f40fc8b84827317745b740ef8bca17ac6f340cf9bd217846f640ab8bda37a2042c6ff06aa14ec33b80cf28fe04e404284a1093e03bc09d94b10d9e0b04121835306be0a7c975885b01561c7c11d87590396065c7408e6b0b1a17ec15b94730d220c121a9c085094219dc37f85572666156a160c6ff0ab6012c3128593083a4c1a14fc29f1cdd02ae06792eb05821c7c055875903950a7e0a58ef884873b140a58e68827704e409d89a683eb008c1d9413b8dfe02142508557023201fc0c686770ab611240d689bf0d9e514c0fa813b286e090c3b8932e848710742248353040702d423941f5835a0cfc0b841b189a604720bfd1c926e503c631d82550c2103be37f808509424af42ab40e983da096a042d47f0dfe05fc077814d010a156c2ab81b1286502160bf80cf28fe123429d83552da619dc042854b26365b6406786ff0a7639ec73b843301d239e42048469128903a6a058202810b05fc07780cf28fe04e403f8191005e123429d83552da601bc37f86770ab20f3c0748e7f1cee52e40cd8057087e072c3aa87530e861c6c391808501e239940fa8e6d042239cc15382991d0659f422589be842306ac18e816c83eb0a7c1308e7306be59f2078ce7f2d5e14cc07840e98dfe15641e7817f019e51fc09c802f0a760d54037853301d206540e587550ea61d0c38d96af25ee021c04282110486015c0fa872284873cac27b8f2484230fcc798843f1e4907d612e830b0526090c0fa8eed09ee3b9a0fac25b004a050a074c0cf28fe06a40bf802f027201bc37f83550a7619dc74d8e931d2a066c02b837503961d5c3aa871b010a0974074870703a207d474382110b261b3a077c0cf28fe04e403f819102fe00bc246853b06aa5b4c1fd899d039e26a43ab87550e661c6c08b808501de265c162898e87f71bfc1aa853b091a13a42ab96e52db2399473e819501da053492642c5899a19fc2f78699245256a20bfd47f02fe1bfc2ac96d91c8619dca3f813902fe1bfc2ad82c50ab214ec1fd807f0322269a1fdc355019e065c0e587550e36049c72d931b1cae0f8473094b9261a16342c888111c924bac72742c58dfe156498d80cf06aa14ec72d8e5708660b14721819703964d0c3ae42c5a636395c21980cf035239140ca81cb0eba1f7c232840308123964101c44f28e905fe09c807f03222aac22d80cf28fe01fc0c881390dfe0d541c8853b040606a4b7284bd09d2152c162817f03961d5c3a98e431cbe1f0c3fe843f096a149c568867b0d3a14cc4208e590f9a10ec2f183ee858b0f3c72b4203879e51fc72b8355019e04e429d947f1c8a06540e587550f9e01fc0c882c50a96))))) (q (q (q (ReplayFast.packedGroup 6 0x3d242df8232800f1eec7a0920b000e12d47ae819500e23d0c0c88df2832b3d143dd8f412da23d647e6934b1e9a0734219819700a61c9c3e1819513623d3c93c8f49046a3d1a0cad6d11c9a3d62003cf450f763d04b688f591f9a4d2c7a681cd0866065c0ca8e4d000d06569a58f4d039a1eec7a096d11eb210cc7a281971f9a0014726819486e310cc0cb814b07be12c42208005000d00069a58f4d039a5b447ac8fcd1e8a1eec7a0819700a610dc1b88f550be23d6c0a58543096200022f8cf552da23d643e38f49101e17c2220c14b07be41121b8c37125b65b447ac8fcd086e1eec7a0805326963d340e68f45032e150438784412da23d64a3f93fca5b7018c7ae52b988a20abc768529f9e8a482c2a092b91eb941160cb84b10329381621983d925b51f1e219934b00d2478c7a78f4d016a004c3e3829b045a200c82245f19eaa06e47af929f1e9217c42d68f47290249dc3c38e04a53f06e47af8e050f0e1f0c7a7c43300d251fc8f180b51ea6004c1ec8373045a167c1e34e059c0a0d5494f8f4ea53b3d1421984571eba39342a080d89eef02dc7bb527f8aca166a92fc62523ad0f1607283c4a41700448f18e2a886b038c0318f59086a3d72885c0c9045941162cf86309cdb3f0411c8f4d1da238aa3ddcfc102891d8e37586650c1d019622a8fc1055e3b44007806480730a5c06a81d3044a1d8c3b387bb00723d7421a947106e301d4220403988aa4c7c8e3931b23a616f47ab8f5306e200e47af48578b3e169442b8f5e878b0abc93f419586ba0f12031d319002a41147af8063002a01947a683851eae01d47ac84311e8a03540ca8e6d24f23d1a822d319070a0df47a99045084e3aec7ac83e719fd411698c80e3179d40267e0829305363b447a64fff846e08e47a392511e993f3606b8f449f834b847154fb581aa3d127bbc0691c553dd61c384a89dc308cc993429584f20b4200dc1e71e9600a4010801b05423d8414a91c11eba12d47aa85cd28f50a5614a8ee11e990f465e783d09ee30504081910a9dc303847154ed7845a00a405b83d680031f6c3eb873700013b4602c80e101953b369ac91a48ecb0e0c3b24e6da63e167c2e29548839b0a4c14a829705363d2c7a481cd1ec139361ec947f1ea511962328ce780d64ff2235c19102d5018603080b70052474a06cc0d908d5209e46a8f468ef30a843bc42f380e60bca0cac197032a339c7a0480f846a3d1c2f8d2791c55147e06a819b0b4608e414b851f00060894a3287688a3f0a5c02a851f0e5511068e38f5683730a6c06c843300ae0f8472681b91c0a08e411d8f491e8e490c7a28f51033217c49f380050e5a1eb422045f1853617c20dcc1b9047208ec7a48f4724863d141ab8f50837316841f0829b086606e41e385f18f8e200c22041b9853616841f0843303720f243e3851f900618c20dcc29b0b4210cc0dc88270c6106e6002829b01b2393416185a107c210cc02b8e09101e17c42f9861d08821eb43dc872d0fae5904235850d0372147c26488a49c9b0a6c3c187b90881339e0d48f42997b4ec4b4f45b58b7616d263cc08d032131de9b593e12b5131a678f83d91e69302e30e861b17712fee26e84e31b15255e09c89568ea71d4c65e832b18d12fe66328ce7065632ea5cecb9d18160ccc63c4b9d86620cb45fc4b8b8ea60cc41968bfa93e327c45bb8b8b06662e724f8d62717120cac5ca49e3939e27c44fe49cf939e278a2a8c551284d30268c08c6494e330241998c76945339340a48e6c93874fcc51449919322043c0898a709323270c08a89909d974ff47ff4ebb9d7640242068f589d77103c2028f5694ef115453b85cd00520f5a2a1c4330a860f7c2354eb7802a0f5a39cc0eb0e713a2620296c09d0726d408a898e9cff4a742334e798ce60c0470e4007a4be0d7400383c49c9f3c2c76782371d7938de19381ab064138d64d281131585350623a8f0a939f273c4e849b7ada223ea4d7c9b7135d335675082371d452fde0f98226964f0cb41988bf6936f26dc0e181bd14b126de59381bb14c526be4db89af0382263a4bace4f12ea39824bdc10702d125d611c8e4a91f723ec4bd897512f63aea652c0e323b92fbe1988bee93073104652832b19a925ee47d823b046e3b324bac2391d6d257630f827492b7186c5cf4885910a2cba4a1c3e722bd249600980290769246628985151a811c760e0871c920b045473f48938c4e224a46cd181241645ea45dc10f2459224e1d39680803f511c00f46078c0e261200fc0bd0046474c00f48878c4a2462400c6690cda173a3ffc50f2a511f3e99586128a9f1a34098941a8a53224c7e044399eea41140bc8fcc87ef05e47bb43539ee20d4a0cfce35033e38c412f8e36833f09841328eba803f491c00f419d9e8e15ec7a9401f803e0206057800f2369007e996897b0172007c0078021033a02042d28905110e050445d820f0a5204c411b8e6881e70ccc38b4081817602f432280bb004208b403e8ed7087201dc71980791d1201ec765805701723b842d086130c2e1894311866d11b2250c2a780f3010602040cf8ed0833b02ec010822d033a0fdc77085a113050fde36880b900fa007c03d85a512ea2414294814107ee221c0988e6d1cf23a0c14e843906ea18d4aae93e68a5316944ae419d833a16944c1419d8176008411680b9003e) (ReplayFast.packedGroup 6 0x12f43c784a5021a488a094cdaf025206e4334815f1b1637146d585212742216414a8cb282bf0b0c6d78c5b0cca057c314859703e60b1caee950a858f130ca85415f82be36bc62d81b90cd20b1c9d0883b0f1e0dc423e837517a214842828e3b27562e3a1bac1b918b6057c16393a110761e3cace4371ab3a2efa1aed1cb2b39057e6d7815f1b5e06e49d0883b10721fdc8c68b4916ba11f4282852109f252441f882f38c5a257a163c69101e90b0e0dc85db251a20e43f685c31b5e316c34986910cf214bc07a84eb1b921204290885909760bc487042959b16593c6e241298cf204a441d869b0bd62d4c33c869d02bf130c5a4412d85f212bc414412998b606e435d81730cf21e9414a8d8f05860b741998129098611f49d08d7310b236ec4198839026a04cc29085610f320bdc1528759105e091c3a3815e82530b0c6c787a50cf20b1c62d81b906660b740b99187145a35cc42c8dbb025a04a42218525105d0b1e9488a2c8587363c33c82c3145a4a446d042c38372461c9d08c5b0d260b0c0e68a3c858711f441c87ed0cf219a425d8131146e27ac28293aa85530ccc16e813109a235ca14ac78f2a66316a149c33126d50896261821388fa0e6c2888490839b0b64a4f883b231506e63498de2833b17a42c3413f8c4a094c30a409b81be026a06cc62b19b5019608f94b880c703540314061939e278c198833313c9016627b92dc808306ac0c440398c8a114430a401b81ba09eca03400987fa001e3119370800b077c3b240019c5601942cf8005000206e47a64001833a0014032859f00723d540308f6100023d7c00f80591f8210cc1f081cd0572032c228929d1eae1f6c1ba8eb8800b00047af80b501c23d340038f49000a08ec413400580ca01847b080071e92172c2e38fc11c0e00147b88f40800b001c7a480011ebe03847a680e31eb200e47aa83e108660334032859f00ae3d1402c920b032e002406c87db0fba1f5c3e1870d078e38141e4884d000a0dd47a98f510e463d5c020801b1f29002603280611ec2038c7ac80e11e9a033405b859f00723d540008f5f1e8a3f04704853b0a823d740048299258a3d42004c19707c210cc02b80090f7e1c8c00283c68013065c1f084330f061f5c40f82c70586119c2f981c30c3e59ec1ae83c8800f00e47aa80011ebe038c7ac83e1086603847a680cd016e02d4032859f003e3d1473682970012001a032c0391eaa00047af801f1e8a01947a485a5027e02d405b80cd01c2038c7368f4d1eb2001c14b843307c2002694f904d001104fe01c8f5500023d7c0328f490b4a01847b0801f1e8a01647e081cd027e3d320e6cf4900023d7c00f80591f8207347bb80ca839b00047af823900723d542d280611ec23d1415a82bb1e963d440e68212837300e47aa80611ec200047af801f1e8a01647e0813f878a0abc95c8f5901963d5c7e6843307c2115c1ba8f5d078e15043e187db08c90196030958d1ec100e601c806128123d8201cc0011ebe01847b080651e9a06e40718f591f6a007c02c920b0b3e17347a48297047200e43c3878b24ee1f7c11281d103a63d1c01f802b06fa0e147a98f5707ce3a2201cc2931e9601847b080651e9a00047af85cd1e9208e414b859f0372038c7ac8fb51e8a04fc1618f4104ba0a5401c8f46852b00fc959429380c23d840328f4d00023d7c2e68f4904720a5c2cf81b91f6a3d1410992770f0e04fc7a08197086a0bca0dcc0611ec201947a6845500023d7c00f8f4500b23f04065829305720ad415d8f491e963d4411c81d90372167c11281cda4ee1e1c42641b99e8a01847b082bb1ea2066415a8f4b00e601947a680011ebe0ae47a4823900aa0a4c7da81b91eb221343c1872308623d5c1c2947a80c300047af80610b423d542d18f490b3e073405a8ed6839b00047af80610b3e16847aa85a31e9246d49e58eb68373038c1e8406180c20676b688f58832b0aa414a406385361c9a030c0611eaa00047af81b926963d32030c0011ebe018405b8447089a3d647ab80631e9a0654928806b1ea6109c9fe938f033a0f9c67d419580c200047af80631e9a06547ff93cb1e9106565b7844d1eae111c7ac80b700023d7c928806b033a109c9fe938f167d018e030844d1eae01d47a284531eba066c2238f590a823f3421780b70536018c45e8ce70e1d018e05b80011ebe08ec9318f4680c300047af801f00b2482c03080631e9a08e411d8f491e8e00fc0ef802b06fa0e24b67406380c200047af801f1f8203849698fff1e9101860008f5f003e3f040318f4900c23d3407092d280c3018c7a4806125b600047af801f20123d140ca925d1ea1065622186d3109a18cc3dc878280c700047af801f20123d140318f5d033607347a883711e9a3ed40ca884c86e3018c7ae81cd1ea21b4c0008f5f003e402402c8fc101c24b547a582130ed21eb4b6241cd888600047af801f1e8a3f0428f8f4d055a3b420cac05500023d7c00f805924161e1c3c19277087a0894a408f5703a23d1c1c2803f005504fe7a2920b109a04fc7a84007852e10cc1f085a501b21f6c3e19277264500060008f61000e3d541cf801523c5001e0008f6126963d340e696d11eb23f347a287bb1e82065c029843306e23d6c00387bd28fe49e47a98f4707b2065439387c31e9e381442b8f48832b01cc4568f4b046a)) (q (ReplayFast.packedGroup 6 0x14746f54247998e2aac0e08d2883b3076414e8246a5fb18942b982510c214b962a58470a5c3094c93952dd8a2604544b25187a30e2ae42878d6292f706ac18d897a952b306c62c83c318892a3e05980c708ed29f65478a7d1529160e2af81fd0b05346e28d85191a354b6e19f8320a31f46048c794daa5a714545074a8da27a5ad486949a7886a04544d345fd8bfa2a32966d5f706954b1616790f09a57039423b4a0b926234ac2658a0aa5731be4a5152a384a65ab268cc931146634642708db0a06712b42579032a3db19a433685d08f97187430d8bb487db13048f687cb07d94a7e3de85d88b0717842c1529d970a19ac068471d821e1c728cbc6b1097a465a94cc5ff1eed480ea1c8870862b1e943fb83150cb2208a38ed2030e394a3e1959622a4ff13840aa5277ac0e4d2292ac113232d24464889182a49f1a04463520baa42488a8fdc4d90d3d32465f78c909e9f18dc9b841f58bd2186c7a7400f801e07d28eac67d0bca1a6a2a3c8090f62070c2a3921e9b0342a48798235219d151e6c085469c874c7492696ac958f052c721477786b61ddc94649c3a7e6270c0878ac68247009c00a8122a333326c30d8cb89f7751844634dab82b604546d54a9f8c764dc2547ca7d151d2a36067913694fb2a3454f833314f91d36218811514391d2628481810e9a1d2490087f51f75465ea508870837f110c14d819b037e49128c5c6bf0a790f461e88a4ea30f143428a8ae0a1cb0cacb6f4a8d865a0cac54650d9905e05d46ae504d8a260454a0f5045807651fcb68842c9b57480c6d55009994604545494fff948627ec0e089a69fa7378486c8aea906f07cc41b477988861de25fcc17525f92afe5728d93157e37a25cecb9d17f13f3631b88689f830ccca564fb9820e05ba7dac3330db13ece19988289aeb15ac6ba4e058c3638127d8c6852a893a362f58e8c9eb703147ad4f7b8a264e42369c65f0da526a637f8556859b0394166456f8ad626a2078c56f01e104062228100802f008c00b47c78dee1f1a7bbc62126713dae0378f6a9ed3037c7b44f75868a5a3a7b8c6bd291116c633f85b09ec31a449814f5f8d0a47ea471c61d11c53d7630e93f89eb70d047d94137829204da00bc00f002d3d66282941c9a47144ca964d1d86fa3dd2688cd111a46147468e4f57a38e0f3c21448f58c1e185422a88f49eab011c1bf841b076531e618e80b3016a55dc87280fb18f10d8e1b186ce86eb0dd4634cc6907be0f6c78e437586ea3c641f28f268da7199433686d29ea7046c08c856c9ea30adc1184dc58abe17742618dc49e9f20c49c388150c9251527a6c54509f2116c1f884249e974eb434f4f498a3a4f4a7a3c32b1d113ade28e8eb69e8b212c93896de9e8718ac18f95092ba103ce28e80f29e83177430e9386921f4a3c4874ed78d22520ca4992e5297d37166e291ea9d734e1c34c864f28b93ade0e086069d130b74909410589d2129207cc0f9020a1292736d467249e1292726c6ff27b60de271ac62b246538ae2b180d09c13474c30087aa9c0f59dc1484e058a224ef26f9c6751255371e19596df02ea4a626e2d4c70afd36ee08a969a9b57045428981809b4b375c0ad8aec9b17112c23b4277810614548cb82769aeb18dc9b886170c4a1f52682c61f1fa5301630a860f056a1912502cc05140a341450f84cf1ae91f0e25087c299cf4c149ac4cdb843e04c417d414f8262053a664c25903e132ce19f8bbf8c6e232a54bc04b094247a409049e5aa864f624f1c58d0bf5273e27486b893631a0494d48ad8c4249fa390c1fd10f50e76019839d0e42021a43dc8350d8e205c3cb887a913b18740ff88130f1e21ee7bd858090af15743248fb10c21213643d93a0904f12fc109481fac76342c1ca8d42901f1434abd47df8dd206cc96647dd821e044c54b47db85b6599a3ebc5bf2b191f1e349852b0c821baa3e1c04b29ce0ed2130c07f04c241423dfc03100663afa3ded35923a51eee15b93308f7338d408a810f14451e2e28991d48f0f1a4c377478386560ccc6644769888a10023b2c18d0086062a3a3c049008a063a397c8310c9e15fa387c25324aa0074a88470d8c4a0492381c0fb02d5053e087814f2c422262369d35907a518cead88d588be71854147845128ed17c62ef85e716d11736014825b056a1532233c1fd08ce0bb22e5cea11d4a08d475145c78d7e4e022b0c62504a60a3a2a1c8130f1e51642c045259d6a150479f451f867e587a280c32b03763c92028c39b00a112e61d484a88933193c8cc4467913a160a232c62b052111062898aa4887b009c00a811c886b044c0878ac48863044c0878abc87a3043c575405780a6015c7dc43c99ab2186c6e643c79b4a14746e3439f9b9257646eb4389835a58721c2c1ad02e10de637f836a86eb31a479443718ad615942fb405d8c5611ca002c05d00090b1ea588ea685870b64b4542a98a260454a508498837309c495182e682bf18a42cd41338c5a5ab2094cc5b05b236bc334815f025212340dc86bb02e619e449893a1107620e43c787f70f321fb4b618dc9090214848fd939f0976216425c813306520de417382e90646075c01a811702ae1cbc28080750e050a56240964c82bf04a434886790cce057c65384f3094a24c408688f282bf32d40948c5b03721a4c33382a9066628f4414885910ba) (q (ReplayFast.packedGroup 6 0x4e025d2c099272a460461042a19a5e03d45d182a11a2d2e8e30d8cfe8543578c5d44225844a0a82220c61d174d0a862208d171a6e48dc5554225801a1bdc1508225257e198c32e90972b822e9423684f112b71bdc2ad42259a2e2e8c69782a1044a18dcb55895b098634da4adc95b175311f4a338ba92b2234025d4d4672ab108961d78d2f28ce033c2fb881f1c424bec30c862510a2473c3f481ff04492e8e282851119ed2e7e8e385d892b718744ad422597522e7c1128ba299e7519caa04c8f8262345a645d03922a2455c8a5908b25b1322669488310fca209c68b4c87adba1562642c62b23ad320e1ac8241057a4ca2640d4670a79305ea0b864b27012e86315812495533814902488583fa157c16c870927e91f9e04c93b3031e0fc4ad044418a0a11022d5c2410c210a8668585ab0d1e1bd415085db191a34848cb866182262822150c5ab0542198469085051a5e2e9c30e81ff28ce21ea330c6f50ce646522d5cd0b1a6e32346908a0909ba49521f9c00d28c602cc063852d0e0d0ace3158099051d0a8667f8d0b1a4211fc697839b2872323415082b30b561a3c3398b5b0ad604240d693ed0ce10a8615086610cce19ac33782b30dea0e341f98b5b0c6e3d3c6ba93a326b2114c7b043f399fe342c69782b307e63482159c2b30dbb1804302ce450ade46bc6ba42b399fe033ca1c82b31a063434684867d0a0e2aa21c6c66707164e4499e42b38a22033ca1c8d2f0736519c7988d3485430a848d782b32bae10041c686dd0c0a33fa36ec6730d1e18dca818ceb119518166858d21287211fc6468d2f073616ae69a85ab097a030c3f38817294e178459a42b399fe0a848d782b30c023912159cd210a0e033ca1c94671902141ca1c8d371a6a34bc40f8dc51a2d0a8615982a119fe1bd41888d2128720c342838d2f07e62e846849467106a205c44243f38a0e50e41cd83f28b5734d42af946711ce176c610805105ba1a2c92543f3a8ce516425e9554862319cc3da42a1856633fc18683af05423482186c56b0c6e185a150c5072872519c06785f71a5e320428386d128ce11fc1cd90eb190e41748a783f3061a0c3c188913f0dd2185c8ae855d0ae20a847b79321229a16ac60b8df4861b0e6c6478c8b1b8a320a159c2b3061a19cc37a88cb0c0a1b3a186c2b3190a519c36e830d19ee34046798b9f19f633f433e85051e82130c67a430d856634841868c858d2618dcade8f4e861b141ca1c83af28ce033c2fb8d2f061a32066868d090cfa4a6a186c47f073644fc186905c982f557431a430da8ce323469b8d35061a19f42af8f6e8dbb33fc69086251e9e50e42fb80cf075e34bc28386251e9e519c36e8d0d1a1219f4554d46725351b7628386250736388464386cf0dba183c2ae91cd00a10ace12082b319fe3484a1c85151ece3232552c0df08e50ace15983af19021b3431280e90cf21a4c34791b30dce033c60b8aa515462aa4550839b190d305ea33818b021a305c67b8cf3173e33ec60a85052b05305e69080cf075e519c2838c87190a341c5d09583182d3216283847f07363212643d15b229e13dc82e4c859a2a34c426194189903320433986f50d9d32061d78c810cbe183c3748637019e17dc7118e151c52388427b8d1f2aca340a640c32904821b3c37b8d5519fe519ca1c884b24e24c5c6448c81190a321c7b88c8ea873186c697493584a655d409f40a3814624d402184a88427345c5d38d2f19fe3084a9994390425520631b895f2d5a398e8e38e62a8ef19c497ac00d25e9346631b96aa9417282c68c4133848204caa33c6bd1a41519631b945a8f6b189436745498f6a1522a2ec56b0c6e1844365945aa8b317ec47351a18d7a4682a23c3a109454e8e2b586250c2e1f54a81513988fa4e8a867c1f32a1516b689290cf0b5a44e2a13c6ff06dd23ce08988f2a8470c141b341cf860a553a0e4c6750c52469a053c1cf014e07222e5c67725f50a7e2e5829f0296090c11a8e6aa83f149c27486670949335666a8eb4a83b18a4919541b896a4092a05c2d92a75501e195956922f5450635e9694a06f450481b524f85b2493a232c09908c94f7e37b96088e27130c389851327bd4476278911ca7fb128443a53f98d221ad29f9c56b27cf18dca5d53df898647aa81ad14120694f6e12c832686e31a4c1b8863728b64c642ec53d38cfa1a0458848018cda19a433785d52c2620029e1c6010ba9477e3078615056a03a27c0d6d924ea53ba3e4c627074e1f227bfd51905d2194c32c93c295c71b148e14529a3be0bea21cc56903be165a0bcc4390a5105de571817902ee3f5a571c00102ea3e02565cad5159614845714f6782b63dfa21cc43902f605d47b353cb815638729decf9f02f64212055c0ab2763596c69785ef16d102ae69b80ab16e13e0e12f8f8292870f744a153ada2b245941ec916ca10f065c0d19086a75719c49c8c44f07154dae0ad9638a6af2fac15f8cee80b3101402c5145857e2fa28a1d17f095145068a184b5095e45028a1d143096245129a9c16d02152aee29885390dee1bb2557caad15762abc41f9234a687130c26a8b52a67300fc1075333a69203246954a9f8aca2a7c60253318dee155a996c13f08a24e32993c045041d2fde15e8bf69abf14346af532389ca13345185303ad26364a661c6bb0d7e330a14ecddb1b6a) (ReplayFast.packedGroup 6 0x282445d86e989a2345a220c2470df22cb410942478ffe570c38e87ff00b21ba46978aab1a6e091c6948a0909c62c6c2208d19019e17dc84946e984261bdc3748b2d1a6e282468b8d21021e1344284922c8e3b331c02c8749191a34a45048aab0e3a34823a4c7ff00b232345048aab1a424cc40dd810f02b6145c3a44aa7844a12923ffccc704262a9c37a8b2d09d2016425e94670dd2091c3ff8d28965b18649194aa7954e13ca58dcd290a1e34dc0558c80954f1ba425e82130cee519c37b8d3728c258bc9c0892f8a123482374c0591555069e31b81a6881b103428a850f19f11036553850d1541080e05a935e834f15348e98e4481cf50e45d18cfa80b3069c02c80e7040632cca2c43f5808e4f8a073c1a700b20cfc10986770df21b3c101851f119613a495c80e7055e0b44059963281cf4ae419f95d301ce0634121c1651aa9080e02c81cf034d039e14292b880b3069c02c96b701cd05fe1218ea082134da41b540e780b21a3c109892f0232039c8cb817f021206320bfc213034e016434780e702fe24bc8cb86f928b2046c33b86cf27c60db41a18b5b0dd24e442988453274505fe10183f481cf084c0d3892f02321be40bf818d01ce55dc1b540e78426069c02c817f031a13a4238892f286e0464033838529de322c1af80e682ff084c497849d00b213a408d810d034e1a3c33b86f90d9e1864a33803b27c60db41b783410d5e51cc0bf88fb16362cb459982db2b9d10262068cf3081210147cc4cf3a232103c7cd440d9f3a44b4206911a925f0164109892f0912062c084c1092aee53ba497c68f0cee12a4497819099171a3ca9b863d0e0d24be023917e88c3099c69840598426069c02c83f38cee1be495f439daaee05c4296885486e30c141bc40598426069c1f984610df233cc2388173091a13cc505892f0cce19bc243838d093e01641b880cf0bee0f4c8b6916522b245a47d7840506e6034c1ce43718c0a35d41b840598426282c279811b0232069c33b86f908e2061c04f80b3016e05043de853128ca322c06785f722da410c8b2916920be01648b7492f87e6084c6798a0b09e6046c23895b71bfe33f494991970d2646cc067916d125e410a679c4f31267129425584870f8b0ecc023819088c30fcc238821308c2046c3e286670d2646cc94984f3141656dc067916d208637fc67e892fa2d224bc7d7840913fe33d40988c14925f00ec79e47c58426118408c81a70df21f14497818d2aee0424377492f8426069c33b86f90d9e0a14452c30506dd1f1610983f309e6465a230c3f30426118433396a488c30fcc10995b50322084c33b809322fd0fce0d382130cee1be436783f307ea199c230811902361f14933852d0dce05c4a29818d01ba513a3e2d6dd27924262230c6f9032212a4a0980b31ecd0fd633b86f907ea046408d84610a5a1f140b8849d031a4f242ad47c5a86e4bd437c86cf2d0e03a43389305286e4bd4230852b0a5a21a49f686e9031a4f8ca294461a4ce21549e4957703190fd6a1b86770df21b3cb4383f50dd6321c31e903887eb14b47b343f38426069c37c86770d9e080c25e83f30cf21a4c6468d37019e0fd4086920a840750dc37c820313520db422ec52b0a5a0d043e243f587ea06421f9c6770df21b3ca1b83f307eb0a1414cc305284d069e66382991a52084c33b81a70dea4afc69791c114110a66109915d034f084c0d38d2f198e34dc5048ba708820a646948cf30a06348214cc67728ce1bdca3092bf243a345a0d3ccc704ba084c6978d37141248dc69484e30386069c610950b0d0207cc8a792b0834f24bc4999467174633fc63d850d2b2e49941fa88a50532118422e81a7248948de33b94670dee4beca3091951a2e186490ecd2119fe13442839380a40b22648e7c10d27b947362688cf4a3831a3c37a9467174633fc68b850d099620842a351978cee1294251811b22ff280c1d9515d89d2570a8adc32b03864874744515785b64a3a402c5031009453e15e8464a2874b9c145513fa60a1ef2875c66b0cde4a7a7b3c6770d9e3d9cb3c818aa1174a4c0d4818aa0bb00ec0c850398ab24b5c0654f958356321c2ac842103193dc60d5818a9ecf12a40c8818b0846011cb6a81709ec30454a9f4f53a52a1c827a1c33f0df256e4b0686ec9e8319a496d42038df226a44ad855b0a56080a4adc9a912b614b440f47ffad7a57f43ff40a181ba0282798c1312071003600691429c9b003496648f5801a23d2714c00d1ea5388e0068e4c9c4300347a1456d801a15b220bc00d082d0f1600683c49c2b003495e4df5801a4e62383c00d0e0d21f6006887c9b8b0034b6b4a27801a289a6aac00d2d2d34c600696889a3f0034b3a4d15801a3e52687c00d265d34360068d0e88db003423647c5801a1f12683c00d2ba1340e00695d49a030034ac94cfd801a53fa382c00d0e0933de00692d4991300349f84ba9801a4c92480c00d2381207e00692de81970034065402b801a00aa112c00d22fd084e68582250dea19cca338213257e578c6978ba3191233fa109c2250dea19cc69792bf103e2b7c5d38213184254cc25e879311ce205c4804ba5873627fa487d2f527190a8628c890e844b08941508d371556348c69442a19a2e08941508d2f01ea11f467b8ba9088234dc5d28d2899ef142c6944ba9844a03d469b867f28ce)))) (q (q (ReplayFast.packedGroup 6 0x4e6603d8077285d4e5635f89b08cab195424b4e4d872e0e9c824820700191f9e43880c3021a1f9a6a5c50d253520fe362883e99f3347c726802a99eb33d426f84cd1a9533d667a84c919f14dae34b85fea6d300ec9b28290865f12043844135865e04d417c50e5865643940ba8f24a4af06b492b50438c4e52f43ad44838a32120a4ffd04317551de650884cd13fd085e10b8778a6bf07f4a98534383e604341cb533d83764af2998c2bf17954cbe01d8067032126562fc91368fbb26543ee89f2a64f004c8f15325828652e2990c11b023237d2973c39701a2046c08c88931be939360b38f711c994b7e9648d1501b1269e4d3843514494a1ea769287276932966528f0aa5b3187c2888393182d4b5e28689b09333144c4cc52d5844a093ca4352cd9a3a0f4a95eca9d03862b82958c3d3070e128a94fc69701cd118619f84608933191c24c48058992201281cc6ff0ab521d624f88748acf159c81c4f4d890e5922241c5031e9904b6342812c81ef03dc2414459a97611622f9c5f30c21123e37d848e9c2b01dc70a4ed78bea3b5a24cc6c109310b0e34082c284c30af413051f38c4a47ca02dd5d300b5220e35f8882a1cf188487340b18c4a02c2513d5d3144d4a3e890912907b244ca4fac4e513e949961c995eb0186368a875c66721d549568e38424a49703d489b43b780960eda91bc399072a283a916c6710706127c1d8521d873230924fac4cd13e945be535850f170532261998e88868b0d1c1a28c888fcf0e443f34ee7a9a612426bcc6cb05150b562828d7885030a0416a4c7193c231c46184cf39dce2d5a07cc0f902852c2e93a836a95af36d42ee8db895871a045854aaf95ae14548b749998a2226620e6cc631b2629240e68db48f0f1be419f8786907f20fc55785150a1234ea55bcc630bba319a48ccac312322ada557c6c3107e33cc5574a6594ca145459f4a89985a1454544498393062c4a8f6cc630bd62c4a8f3cb65238313245ab4d8da9a63632823c2d9232d3a8633f8681188d260e2f28c668edf328c4c1832d0edd357e4d185151425354e16c8bfc9a27479c5c5c1ab247d2006337866928e647b23abc6810cfa31823a9cb8b0ea50fde331880085830b043ab83f7208d329eaaf8d3f0a0e360a55acab5194d312633e8c48878f0f1c28d93d6994f344c5604ac392322b0a64ed50b150d30ee62c84d518752fee5fd8ea097bf2ee42868bde991728646a98f4719392cf6667832b19392a1e543850f0a2a30aa52dcd5f167a143c52d4ab58a26144455a49eb994e13444f54a8794fe14345434b539916144c5a94b09961230e2624c67f0d0231228d9c16703153dd67ba828aa32f144c08a954c920b0b6448243158d2e0c52374c6e9141145fe8bf8ab90a0e2b628bfc5150a1235626d2cda5198143a68748f04985314542848c2895af2b5c2838ab4a2df14246ab516da966542a8a7c6750c4e4bea60bd14f182d420e2ad9083032145a63c6879923dd456661b85071849453e32884908daf4a0436b44dd8d020b6408984dd11f144b60a394eca2330ddc63250e389ca13645105093818a56ea82fc3a51a19410e2888507177940e61d192ea9f5f5ab498e863d08013e6e022804903213e662b1949306fa569a6d6c3a725d5363606184911af314446ac487581fe21d2645cb390a2a29725a9c51114b52cbe59784d9169d2d269a18c8a968b2d4c5a284c916912d4e26a84c31b5a17945a94b499b1a17945a44b459af217945a24aa1953606ec0e08a4094db29b430f8aa09eeb54ac1464f67875a37d274fc66d1d3d167693c947f0b393a7eaf885969aef4e8442287b710761e94196884d21c64a925f7cbef1d3e35da7a0c32d29f52ade2888ab69d4328fc26a8a209c47186cb534d33805200541064d138a2a34fa67dc011013d33ce2838abc992302ccaf74c8b968a13245a44c818cd638a42524b3185164c9c1464b2f9662130c59747a38f461292405c67b0a06146c4054c718a22554a60ecc1d2b6636ca60ec4c92c95084e281821284ef187c13b4c018a124daa5f7c4d1098628825dfc5130a0a2b5a5d1d28527c24a925cfd53906450f0628e84c907810c56055831496370374a1343159842016458d883b0f1e34bc16c82e703fa2cd20eac305226d071e0a381c683070cccb42851b02b60c5442e418183aa45ea042c181010a060a583cd110a3614846894aab81320632479c4dd11e5039e0738d36915704c4b54484f8a3622aa3a4c1310a424822073c0ab01ce01646468c211a720ccc58d883b0f4a1d24b6f40e7815601646468aab160e34e41998b1b107a213ca61889702ae04345d3818f01323484073914119fd2c1e5838c22955701646998c1d0666213cb1f94c28e931d245554b5ba7ba24ca583ce8d160d2ccea1b8e2313512c6e34d928d0d02308a3ffc6390c76032a3c1c7ff18021ffc3c18c70925f18e4a3c844d26e11ffe648832b17de308a220cb9f26e10a8614691c9264d091eb71800c842713241504059984201645558a09042634a468b814f837a132c0a742138426091c2208a0900b22aac61084e928b21ffc5df48bb867e574c998852d067e22ecb66444180b211044978aaa91771be41b680e5103e33dc7a08f748fff345c194833f191a3a243cd87a52dbe1d260ad8d208e3b0e4408695ac8883110402c8d371556) (q (ReplayFast.packedGroup 6 0x2c947438b2aac7721ac5198cc8817f1a5405f563789b2030ab1ac61b0c3a2dea57dc67b0d762abc6de929a8f971f2c57d562f8cf61aec946929b10762becab1861b15e948c62ed886a9dbb132c9184afb95f6187c59f4a699c9e46dc38d49bb9d8e08dc76e4501937629a45958b170a022c92b16c43f099a1e0ab15c3cb00b158a612885f2a28b45145b855b38c421594ad95627815e02ec16988e083e307c4338545da11208920f8c1f104494e46a2e93910619588631b96ac9a37346c02c486790ce156ab0ec44b08921bc2a88d5111e2d0e261c4919aac273b5411a8ef4ac1f15ac2205145a28a33b2b06c5db0ade03bab04c3fd019557f62b286210d2618dc22055f78c7e18f406555f590fe0db2140c04505012cee59d9634abe314ac33286e72dd6006c9f1801510d157be6a1861f178957b62b586252ba31a4c31b87bb1e9e46bc2ec542baba22da2321c6f90682190a16ec68105ba50aa749cd6b0c36379a3ddc63705623a4c3dd55e384820fc498e54d1970e187c61849eb8c6e577451994d093d327a44f54ac38cfe2b0aaeed4b10c0157663f0879905f5575630d8c3093d3138c26489e8aba3186c5a054fb860e53ea64fc621045e28cc21c4c9795fa187c5a049c9ac8e272259dc5030a1a2cea028c69b253620ec35e864f0d7e32b44098c9f00a2325aae7c5db1eed4f7eabd8be89eb73d6ca014abb8dee18dc749946527be093455d53ab8f7615ba77bc6930c4a15aca3293ab1e9d3bce7798ef6ab7b2bac2878de0ab7751bc21555b3817e166aa7dc4f329f53296652928eab430e4c5094dd39ba635b28fbc6150c1e18fca01443b89d246e21fdc43b07f6000255dc52d0691096e12d91f7018a032431f8abb0de5564eabb8171035a1bc2ac8c6110c2615c4200558fa4ea5b64377557b8c3e35b2abac63d0c1d3a96b3e8ea4aae3376c30d8d62aad34fe450440bf870602fa371c6e32d72183a6c4cc0b1b11505ea0b85130a0a2b623ddc56b0c6e1a4c3ea945d0c221eecade55658c3a2e1aaa4ccb90c3a2e4261dc67d0d0230ea2e8c6930ba132de31192fa964f57d4b1b4a71996e2c9c5384d899ad2187c5f24c179062305c6c453cf8c3618745cb476f874600aa0d7c1a9279e06bc19145d18ad64fbc3ea85d086a30c8471b83508e2729f43b7843f0e261542a62c6d3298954e62e4860e9c7f1ffc3074ba5aa722fa23dfc7bf1c7d25664ac8e60940f28045d28a06aa0b051406394748c1315cc3044eb98c8e3ae2639d50506660cc4639550597e20cb46014ee39dc612a2a7ad5050855182697a860900f6529a9ebc0c929e94eb6b148de2a2a326c49eb4ce3aad237a22e6c5710b9a551265bccb719c60cac62f514d816a02dc3224609a5ea182430180bb2a91452e39f8150a2931cf40a84ddf8d7657b21e3c3c71bbd362635d86bd1b11250e4a191492ae245541ef914c9287250c9d64babaaca186c30e8baa9287250c8a883e1229555c61f283db22c155a630d8d6ca1ef43dc14555659782187c69f4eed9dda366aaafc62326820ad4307555d92ae29f2771c66b1dc60892aacca170c3629224fccaa113f155562c393d9073635aa656c6bd0d7e32b2aa8c6bd0d7e32baaa4c571294e4744322554587fe4d02aa0c5710c2d54fe297839f2269374e1cd8d9a9b7b1f2c5f0861f1acd0f1e1e38dd30a3236f26efc3c71bbd54b6a9689caaa7318746f4552d8c3a2922a95d2f5297554a631194ba89eb180405584f4a97f0e541cc8baa9a7b0e541cc8d3ca4970ffc98e4d2ba5a234aa27ac4f524954266a5f8eda9ffb107c54790989e7b5b9c2ad42ab855651ca4d5c33313550fae27b8f3287d354a479e83e907d63c72496c92d12c13b2e10f89a4925b16bc0a3892d1cb53aee75d8ecb1ff954a679e8f2307ca3ce2a93cb6508be2d027cac1b31f293cf678f8f3507ce3cf2a8cc45529ad25664ac8e80aa233a041788edeaa1314848d053f9a7f2290aa62d1c7298953fe8e3940912bd53ee505913694670ac43eb96ac92c339d44b08e76941728cc50553f988be285a895c6fd27f128ce4988a329da73c7c71f840f1e69253e4a78f068b4b3b541ed8ed28b4316842d185a52255168686485a121a953268e38414a98b502430b54bf9db20f9476950d7a1b6435c1ec90dea97b00541e954bb80721842a58d1c70b7a257a90ed21d18590ad615a825aa95b529c8d880390ae24742a53c6110c2601f497a54a5845649741b654a19db6531476243b580960ed2696d4c91db1346e8e983749a234d648e887bc960f2c1c6888d1b1a593bce77983d91de94d862248556a1d303949b04db19e0a3c2c1f38efe948b43a47854a33948a13842638a32948b29142678db0a9230e9c238548d8c4e48caa2cc47106e90e7ea2c839ea9134c7ca049536a90f17d4a22547988be35b21cfcdaf1bc614841cf5459abb258b41cf526f819249baa29c3992c2e4d3aa26c39307d950e675a942fa89a3ac2a0cc39307860fb2a0bcd850a122b12a09c2d52ca94fd63b88554a30713942668a2e94e7460c28a850714e5460e5378509175d2efe5df8d830a122b025aecae502b63732531ca630a122d725fcd60f17f2488a23cc4df1aba11e48c153f189b25292614c1f9161929fe6148a7f0a0e2a128acd65922b14f5eaa88c38a747598c34d472f8d3620ec41e88130e5d) (ReplayFast.packedGroup 6 0xca43c1920b0df204340c4827b06d91e0e6eb80c31b391c4e65780c31945006e3148675234e006a2ddc6970b7622b41c89231230a1a0434c88a710761f8c5e280c317a916ee3108675234e1c4a18bc86b115a17fc1d683a50aca28cc9238621017e0c5c167960705a65904046944b0055006e180856510d628cc45686210cea1c4c00e936925f617fc8f495e505ca3514058960700360b4c0c8922d28d616ec9b8471390d628cc45682cf062d171e199968488f30454a2b8fd90d31110608a84b288230454b1e96a08143269c2804047808e02846108a8b27e230f205fc7c728ea3d3a023c681115a02841c880bf246219d434d883b10861e3c3d287e3101a11045598411008e4614280900924be11e48f596a1159d11e66a18d0b158a367486c8d8e888348c4340869b10761e9434b886b0bfe22b405091e92bca18842b280bf0cea1bfc208804705ca17cc77b82410a0211048044411a4621a0434d883b0f1e0284208959d178a5a8453c4411969e5a845334317860a58ea14ac0e105210286389829522ee48c4340869b10760a5405086290d2e53ac1d690f70e2657242084295862e30c418b92310d3e20ec0508629017e1a5ca758713052a461ca14804719350a56918869f10761b143d286290d2e53ac1d690f700f609041d2840d1ade1d6464d8d071a9e0a546ac440d8c5219d48eb4317a4621a7c41d87a5014218a434b94eb075a43dc20687130b8e316c1208a8b1842094c23c8bfd05b60c5c48844118f4a10422e3d2310d3e210c4068839231a20ec3d280a10c5202fc34b94eb075a43dc38986750822475c2e38d171a72094c7da8c8c8b8f0e7c4074411848221ac12985ff196a1d644f58de2881b103459a84df1626028420686290e2602fc20882cb24621a0434d8843101a20ec3c78899168211c433a8a67166a549c6ae88ad02f64dd44088f9c882348c4340869b01421034314828b048220ec3c7889908222d0218bc175062d1046421880d10761e945338b351aba089c0ba9383164510363898b6481431c4c05092310822137c61084df081a519c34089b10d3629b441d8ba71a0a33d2208c7130b8e02849188c5b0d021a6c41d878f2b3a1e0c53a40a18f122e1c91887130f0e305c340869910761e3c3c485c70822028423887bb230e2ed453c959b1132117c23c817b1c191e1e91886810d321864421880d10761e3c2e384110e2602fc33a86970f0e4b44456886b0bfe51d47a788112a7d1e2691885c7114e1c4ca688788914f1a04a90959c907f1a6c41d878f2b3a56a4543865325351e2634f92290f1110462e38713246220fc20888a714ea57bc8bb4a7594ea137ca33840d13622de253aca7517062ec428a89b10d7a2f42453c4710d3e20ec3c78789230e2f6c5d38bb50a7a117c71244118e2610442e3886b115a0eb4519883f23c6528241fc71308e2171c91884bd0d3e20ec421878f101a1e1c3c487bb230e2e9c5da845f097a1a5c29e83051c351eee3898bda8f1307e4ace8a8727151e1e25e87130d2e21ac2ff878329a256745d38bb5101e27ac5e5851d17d51e0ea68959d17b5171e3898a5b246211c464b85c716ca2cd458984df2a4e38944d845c7a4621c4c64b847114b602fc34b84bd0d3e2b0c421880d16ca2cd45a0880f2a4e483c29e85c70a2e2dcc7138b230f0e17fa389c0bf0dfe37cc91894610e265054b2381f92b3a0bb4545875f821e2782389ca670e26043c4dc4713a8c2229c58946e9966a2c4c53384e50585140646388a705b62ff2220c7591b4a4e0a208ccf50c3e2722135d3230dd102fe34b88ad10d609ac05f83ef06020e9c1c886210aca0dfc1a5871326d23bf21f7ca332bfa17fa1bfc2530be502fe3dd80bf115a09ac0238697060222b4b16834b28fe3bf2181c25125fa4c7431c8400834310fc3c183c30ea505be3c18a7107de117c6398d6e817f1eec456826b008e1e2434b834b04ba0e444358565246219d4b3183032bca47a4172816f2b6602fc2e185bb0602257c389883f06fe14ccb5c93c71a2a444c7cb90c5221e415c88a9387005a068402a8411054a1d7a181c8ad074a390c456856504d6481c3dd804704a21104923822506961a5c2529293060644440308067058d11063dd966324621a6441c918d0d2e09ac1288565240e22b41d292470606128401582250f76598c023834b0c4221ac9188a330bfe51fc6dd86691f72110431685011a8a3bf4825955c9b7712841d286750b6a257c2009505018e4d4a3ddc8ad04d61eec023d1f3008e15823ddd36b0f7657f260bd467081a14f2597c5ff14c318842b295d08a031b5c280426ba6d621ac1678a330d2e0c044568391246245fc715964b14c23514035919104d612f49fa80f484d74dac91888ad072245fc715964b282e1a7c41e883b0fc6305cb318ee704d52986597869f10761f8c5308dbb169d592e9b5886b146657f28bfc86b26d622b4519869706020b3c918856516564f9c8bf963ba8fe35128bfcc9716e645fc9074b6185c258ea5a1cb4322822d82530ca6101862972af7c1f91f7d4b6696c95ef1a8645046c252d981864b62135c69b10761e3c6ce8bc5187a334c198953104d61c4296ccd591a424b645ea56499b3235ec1e18d0aa6d74dac435564794f22e1c44d89caac8309440584b2b8b7a46bc4af4b25908a1edc41d87a5162e))) (q (ReplayFast.packedGroup 6 0xa643e686bb042e17ac8f68b4f14ce50ac48242998c4a176cb3882990cba197c0678a61125e18548d784010baa00a411542178f8211644e4801b156a150c29f942b0cf6272412e85e519722acc8f68d9315ca0b6c3c68333022a46343cc927124560c4ca1082171f81150e3e08459003e176c00d8697044e0b2416580cf0ad604fc52991c707ed11662a184590b8e31ec5b945c78c3635ba2a1c459003637aa22cc9b30036171c595854308b22bd45a045439366171c2a189e7996a3a345b245c78036359c4f3850d1366150c94688390036171c90749e78a86006c6ed49b393d61f04479c625044e15849b380770126090c687932d0cda4bd40b393ae8a871f044e4801b14da2be4595867b150e2a242a18b1d11e626ca2a1d28d10763a340fe854313cd2be600d8ca715f129b64f58a6d0f812a1e946883d10761aec5438c7b22822d1a536d4372ce2198c32f8a6c950f144458049eb80362a1c4f58b25162e2cae30d8af528552c9656e920f2ae25564271867b23325a345724afb84a647cc0088015163e19b4a8793ae93d72a1c946883b0f1e1f0400d89eb15f62c5a58fc13f265a100258bd20f18f6296a57dd42b26be57524f5c67b0d76006c56e929b003655c4a79890713d63312543c7c11392006c57d8a87134e4c32580c61b10412bee00d8ab515f319ec35d929b2ab2554c6c94af59d1a326a559d19926062b92543d42b150d2a266498e8d16712a1e63d8b53241d29d63408c4094db18949b382270ac24cb470a824384a624d4192959508a2090a530c27b031a49ec1b84a538c4a094c9c68e370ffe52ea4f5c3290c5a56524e4c6772ce1171e8c695712332318c2e38dcc8f83006c9d887c08f9b56646f5453f97de14fa3e5d66117c11f063e6801b13921f043e58a53112e1aec57c8af525ae2bba3e0c01b0f9a27243e08d8903fa397c24c8bdf10f51f0600d87cd13924a3441d878f0f821aec7a949c9939227ac52949c9950e4a3441d878f14c227245d94a61a51a20ec3c7867b0d76298430f8d4b1efa54c462b4a6197ae143453045438226150a3e6ca750036294c34b830514da1f3253ac01b0d2e29d40fe83050c0242aa53aca7500362a1e63295ef17c929d634b8a75060a29b65998379284e12f45364a7594ea006c34b8afb03f60c14b7490aa94eb1a5cb36830506f2509c536c32910b2145c874926694c336f49074a539602397c5b649eb96c62cfc286962e93935674616480f89be203a3e6c7cb251a20ec3c787cd113a26b4529889b15dd24467a88e4e8f9b4a3441d878f241e2a246af889b2a951f1e18283688f834d7cb1a406ba89e343c03547bb85760db23c4d30528dd1e0e16987710f811de60fc909a8e274d842ad46d7ac263b020b7c66b264212a205fc11b032101aeabb8cfb28c5011e3bc84e52399006e023806b003648c433a8621248e22b42b28391074a0eb405f816f0dae1c4c8eb8a612c52343425e869f10821f346188c5b1842319c8b98c4a8e2748c400d80bf1862316c6368c2122ee143422f95670a3a312a36bd4d11862316c8bb8bfd0a1a462a2ddc6f924651166286920e82df22b492384590dad02fe310867525f618840238675234e1a5c035816f003648c42dd8713017e02c2389c04700d6188433a91a70b76006c5c38bfd18da30844f08c0f09ca35da2f9c56516564f9a05fc241160a2c0ca658b1680d7006c6388c3c8037006c02387830c5248cc34b801d10d601ac3c48b2f0e01006e91886810d2e011c3c1801d0be61a6c435801b017e57b42ff45f3808e1e0c2b28629115a17cc035801b24622d243894789808e1e0c91886810d360074314801b0cea475c05f47878d2e0fba3c1d2310d021a6c41e801b192e04ca36bc3ad074a0c0e686802b094246ca05fc83b0f4a0c0a035c0bf0c5219d402392fb00361a049188697003a469c035869a862f481c82f406b907246341a58565115a18a41808b2520b21b5c316860f28ea02dc0358efc82672d7c8a08b40817f19d431092fb0cea18848d380bf003648c418b82d90d021a6c41c8799231a20ec3d2883d192e2d0c82c8133025a2c7a18bd231008e19d431091a7003616ec340869b107a325c5a19413241d02fe05f86290cea011c97d92310d021a6400d88ad003a469c1a5869706022c949b490591df90c0e5b981331645058e18294b8817f1a5c310886b115a058c05f85fe82c718840238675234e48c418b85bb0d021a6442287b710721e6441d87a50f1e0c0c0b195308b7722b41d683a5248e116467c84a11a1911662b28b60862f22b41c892310d021a6441d87e3107a4b62181c2d918fa330494389ee82c704cc677940717d504ce44781330eb1006e34b8047003605bc43585ff0aca28cc340923116564f9c34d883b0f1e1e943fb959d02c6272418b416390d61a5c45685ff0aca2cac9f38471075a0e9492386210cea0074a0e83030be61c041128d0d005609041269367094252140b180cb031619c42da845902ae04a41f893ad270637ec657431797b62ed45ea95af10162faa0b7c6210cea469c18b401b8b76011c34b801b230a1a5c02385bb003618a44568391003a21ac34092310d3221043e68783060217fc9b48a61069605bc77e4783a462011c2dd86290aca22b42f98713803a1a0434c883b0fc61e9412083910e264e0c3ac931702ae) (q (ReplayFast.packedGroup 6 0x21143db883b0f4a3efc0fe8a7d153a0d6c1ac80d503022a4a331d3a30cc62a2c5fe89eb18d9198e0508c0e82fb0284331869b107621143c787a50f6e397c4f88a63249e2e641ad8a7921ca05f452b8b9494c72e245358b7717f22dd2503c5611332025c68345b18abe16c247fc25306a11c0e12c8a268cc719ec3408a588ba318dc2e840a1acb60282280c703095102865038a63014219dc324862b23ae31b47df81fd16e5028653185010df21794a3080a08a03281c32485010cc6378c6ce8d2315d9198e31588ff234e198c32f8a548a03281c6ce966315da04542804a639cbe2e1cb128fbe92b72f645c18bc912b62f42530ca592a8e3efa52cce5f171129561299385265a4fa46874a07940e4a3441d878f14aa29649af8a630a1e55e252fca5f0a0614245704a5f9b92143c56c4a5994aa4a3441d878f0cf61aec9078fbf05b24d7c2bb8a591065296e2408caa94b32d7c2408b5694af483c946883b0d76558c33d8bd51f7e0b642bb9665106529565038a55251a20e48c6883b0fee19ec62a8a8b18b6218c28d862d24360ca4aca8c4b2d462ff252aca55112e45ba52ad28d10761aecab18b86940f19245038623234e272434b8305023e269c7074a53a51a20ec3d2888f0eb218b412093ee940f4a3445dc8bb107519262ba86488c77094cb55863b06a1279e1cc963691c31804652464991c217ac3248b4091c30b740f98fbf05ba07ccaea85a88c930b740f9861b0c9216a2453c2db1aa514561f8944885bb006c16e8d6711c20b7400d89e70a2a229c35e8dcc914f20c490088a6910f0b84443412da31a1e6409648e180360b744f38c631b6a2384aac49eb907621143c787a50f6e2fe24f3c2dd00362b924d9c015163d125e1cd849693334e1491382268afb0454176857d2a2d20fe19482bd0e211c7632383912b5a14f2259c64709661c7429e42dd85ba17ac41f95d518f5263e68c8aba8e5f090463a42dd9682006c16e86498bd20c5216ec61b00361cbc2d486490a2a295425b8afb14ae0cac4c78a5f02620b72324c61b241e191c1ca864928ce26c2324c01b0c911cbe0188b050062296428a861b1cbe26c457986bf15f62c62324c0591845191e39786490c8e50c20e3c0d5038d256e2af832e83eb137c0fa49118d7620c20fac61b03ea0e5475c490b93324b4c4cd4905a46e281a470c4d1058522ee3c7889d2c8d12ce25986470ca6231a453ca4915ca226c6314895894a1e8c70184a2910f15cc66446cd8c421b32433c677257d20962b89544903f121ca23451f8a3e22ea079c68501e503de02980f68f8f0d5455047c18dfe420a3b1c6cb1f291d36a1b895a8d9b032454f46358d0a3d2224cc1730e990a662b58fcc842331e4108421780f23882035c0dd1c290146a5f80368063006c10b829900a201ac3e080310c6a0b2c366864109311b3610b806b0f820cfc31a803105960d0c48595f68c6b006c10b829900a201ac47087c100620cfc1a187c72bed10be37c88a48063085c03587c10d9a1be4018834328b618944438ad11aa900c610b86f900360a64028806b0f820cfc366835f06820d0c0b986970bf23d4448590ab21a642140188d5484f7518c14291a6806310bc89e82a504ba1b443128763089e207c229861322665ad413d80d70c6a3e7c41280311c011d8e217913d054a0154368913b0ec6066c8d784452d6a44cc4c0863501ae2252366c01b042e0a64028806b0d9a1f023e3c08d031a064407d95768d9b238437c862526ce34c4366844f23f2183a366c6250df24dbca6b4499a86e34c2035c6cd0036085c14c80510d2e18dc31f87c100d60c1424c47c1842e1c6e34b86dd8df24aba366c01b042e0a6402886970d9a0d0419f806b060a1b7424cc01b1b7a1a5c2fc84991c3e2cec9e9929a89333d442fc84990f421c6a035c33f04ce0d0ca3187c124ce14ac1828b1b00d51f0606f93c9289e0044abb46cd8df21f1c37686f1258e4b4432e85312b96518caf892fa893317e44884459a2a214f214cc6f90d2e033cb0686930c6e15ac15886ed272218443668cea80a3116410b801b00a20a6452d942b0f82126435f8b2289332b0c94d4299842e1164028829903fa126494a88672baa21ea433c21708b2014414c883f83fa3efa14cc01b0f822b7465682991d424a6a14cc01b0f8255c48cc83c916ba4dfc6da405188b2085c00d829928561f044e48b531586014214cc01b053220fca30869b107607f43c79285233231ea41fc4590f82085a14cc01b042e11643e08ea10d3620ec4e4878f156a2acca1482988f831be42f2c33f0987094c0e588e488b3130c00d84591b7a179472f8a7315e24e5457745e5803636f463d84c28a870b6416d8b028a7f07e45f044c38036130c7508b691b7a20fc5f044c3803636f422c84c31642299435f929b0cfe2d52261c01b042e116434b86f90dba006c34b85f900362f846b38c6315ca07e404188a71f0e12f44334459842e0c4e34b81ce85332a446508ca9098611e210bc01b0f82116410b87cd0d760c4c2f5829911e62cac4f38b3b0a7d0a6622c83130bd6006c3e087cd0d76085c34b829914b62cac4f3853f9dca2d5a189c01b0f8211643e682170a7e23cc189453f8d2e006c3e084590532085c189cddb197247b4199937d19e50a668f98015019e15ac58f421788b21f0400d86971392) (ReplayFast.packedGroup 6 0x24c05f4267a0ce42ec85890bf0a8234f2108c78f0f4a0762003c0f10c46025c2ba8211000e12f413380992c4e0be422093dd031a3e6c07d92f524ee198a220c2f92c4e188c96480d908520ffc43b820f25ea0944aab93290b96581c3c14267800e596c1334429812a4bca133ce5f2cd907be2f48e5e800f03c434b8007060e1102003c09701e2001c17c82110c4615d404c96770cee258c133400781e2025c2ba842903de1a5c18383150c02001cb688f0a800f188cabe91e3148a36c48e383a12476569400344298d2e03c4183842908831a5c2ba86012cb644da214c69709e10fcea64842484cf10b43e181908423025c2ba826706ca47b4498821086cb099c49881ee86770ffc01542f98132188c159846527ba06341268251269203ec169842928d610b2133c0f10d2e15d430094fa8423473c1bb40f1acb603c20f7c5eb0aea47b4a9e8afc83c715ac22e417daa9e099c0be41818c460ff4225842482fb188c37c836b23f20602078c2f90afa19dc078862b234e0be404b857d0cee03c4642943727ba040408c817d0742127c0158e3525ea094497e932927d20acc9a0845123620d948da81e30b6a3c2a0bec0970afa0be407893dd0232043408094370cee32140be883b27660ffc0158251056607cc2eb41b5883a469a0c3d1d3234a114c93340f18882025c17c857d020250dc34b821101e206fc0b8c487074256da080c11b2c6103c62be809705f21a5c2ba86230b9a03c40c881010ad605c47aa80070c2a56943ea81870cce4f0a0c3c6972d4905c6078857d0d2e56d2080c09705f203c40c5819107e615f433b817d10761fdc3d288130c461a5c2ba869502020e447aa817123be3014063967882e3055c2ba855d0afe5524ab2882f2759040604b82f901e2062c0ab963107e615f40be883b0c463b8c3a68573018a52ec12087a5113a15da078c2f90b9a15f404b94370d2e15d408c811b03de03c4250929f25ea3ff408080b3018e46d470441018c4605c40c691ff1eaa38fa078c2f90b9a15f404b943702360464015862303de03c497a929307e6084419d852f020206d40c38a8f0859040631194372cf206348ff8ba902023f3a19dc57d0d2e56da0f7c2f90b9a15f404b943702360464015810d0cee4afc10883f30d2e15d40f7849d0a5e1e143af849f06760314063864509651d7ea6189e8896717e482d433b87e60be42be8677012e4afc0868119023650dc97a85cd005607bc31182110d2e59e40c691ff020210941fe80cb2c0e508a0f7c6970d2a05f441c883b0c4607bca5387850c5a331444e84b28423025ca1b83f305f20ca419d875f067a15ac22e817d016e47fc108883b104a21a4316834d14b2307416c9425113a27323afc32907e615f404b86970ebe04340be883b0f1e1e943c28907113a07649778b8e8f0b493c52c475f83163dc4b3c96a4867715f404b943707e60be434b86950ebe188c19d87852c62062c93d81672a551e1633b811902364bd4a94825906321dce11294768ebf1a5c1f986950afa025c33b82f90aea49bc31185cd06c24c043af927b2dda062c24e893113291d7e311861310d219ac2b9939b09e633f23a6c74d03150fce2be83f305f117f627985fc8e9b59e4254442f8d2e10ba0c0c33f0686518c047818108c113d634b84f48e0717e470e417da51a1a7c34d868102f9090e12192e08cc74ca423281e126e519262a693ef04b200aa2bec697088213d62ba830509e911763ff845c8aef4e0c5c844b38d764bbc4ad445d8c464fbc30782572c11040631181012682557c307825508961ffc322444185f21a5c2ba86ff257e18041828e1c83ef07dc164874c868b00a49c442f9806215d404b8f9b041e07840f28029036e189497e8297a49a18520fbd43713525bac95c845c83b3488cb1f969e837f1c0c68f41b7841600c20c0c6232bee3f120becc5f0992313a0accd19019d028674582b10add025eb2d864902b2028404b8fbf03e6024434088bb0d35028604b86810d3620ec3d2817d249e3efc72f82d902b20284aa88181106615dc2af929b0a12297c5ea8abb1ba106060c090e514b632ba0c0ccdd090233620bec0970d02028434d8e5f1f7e20ec0fe81f70f4a1a0454e8a9322f60cac79287850e21025e72f81590c9205f454581810b5207cc0488b810d7a142422081b68123188c1298561012e024441280771a0e289c71b83452bee0ff430941b79cbe2df45c086bd096506060508e5f1516192431186c5181e2e1c68c8c5518ce546c41d878f0fc615f461e85cb18b607041098c4a82fb518454588a70ebe231a0acc0a10c9205640be81811f7e07cc0358a60830305640be868101421a6c41c879905b25b0c72f88450f6e463441d878f0c923efc9af81f300d606045cc88db130a594ca6d81bf20a501ae12982270ac2209403b80971a0e289c9eb806a8303397c53c417d98da02840ac8e5f1516303c946883b108a1e3c3db8b870ebe0ba417682d703e626620acc0a10c9205f412e86630d020b647df924f0d3607f441d8839108a1e948c687990f6e06040ac90e519821a04b61965329b6414c4c291ef01aa0a5c22181b7122e49120acc6810d3620ec41c8799249e3efc0fb820118fa33bc3d289390d7e1e3c44d82d90d020ccc5298759105e508417c855d03b2056441980f70ee5060605086810d36)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x29ce53994a095eb2bd481a4bd78c024f2a5d9c51d29f23ec25d8c13117661abc5e78bb110a63ca25e7ca6b07a6009c0a18e7c97672ecc53583d3004e050c7404bb39762214c7964bb1a07a1abc81d4ba980264d125cccd2d1db52e466358b8f81e2318a5b5cf9b04112cd6a7381908cc3560433046b786ea0572330cb6b03f22f8a18ac6750df24be211ec6910d6d057611e8d3702ba0c542ed886b03e6308434086611c5927ae3c795308cc308f41358d3682bb198469c8059047a34dc4f5801b229e34a46108565115a03441c88d2102ba342a4f5c23d1a6e07cc4f54661847a34dc18a823d1a6e4a3441d878f0cc207cca988c208cc308f469b8b35198e4a3441d87e30aca19d411e8d370036189c8d38d2901a2166c68583910cc2364259ac23d1a6e4a3441d88450f6e20e43cc878f166a4f046104a5584d6542a504d217244527ae7df8c208a5315948a98253271a04fc9258a271a0e3f2452a863a847b2e446948a090a52331c0e1823c8a535adc5c7423d847a34e45c88d2913d614a41ad4b958262482428b8556972319cc37d92bf171f08f427e8d2f19fe186c4f58d391a2e20ac6904b79a07226a4b6e92ce93d708f469c8c210662331c59a84fd1a5e4d7c90086fd0ce64afc67f861b2282348227ec4fd14111ebe34889ea8db318a42b2837f115914a63d7918d0db2345a27ec5291a5208f469c8c2109fa2de41988cc70dfa2e3a5bcc2d9047a34e44558d1689fb308411e8d390a5234a468595df1a2d0bde34382f709fa20a247ac2d90662588a294c6fb11ea342c2948d17047a34e461082d90262527c3cd9213276a0ca41b58cc691eb14a427480f915260b1a294cd1711ea34d411e8d3918421a1c504813116f22e9c59a82d9043e14a4ace4b798e1a0bfa47ac5f510d60bee17d86292472158c2fa86912b4e235406482b923a6520a17dc6910bea158c0ee8ed706fa2de4ad3423d80b2308416c8b35141223d45d3959d0f1a1e6411e8b991a6908f611e8cc705f632cc646492b8c6e1bb247ac6f50ce624aa11ecc2100b22ea45d388f50bb617d469a8b35043e08f247acb3511ce12f45d48ba7172a342c61080591722567469487951a2e142c3f4847d11ea12425d4c6730dea24ac02c423dab3a0afc11e4b958dea01645c7c6212465135e285811309ae151c5c1c78f0fc62e0a17dcc2100b20bec2fa8d35166a1bd4504868b043e0b6c02c8b8f0f1a1e645ca42fb966a0b6c185868f0dea01643398c2114122e3c3c687991a2e1a34909813106520becb0f8215043e2c64a498d349733087c3458b95991e0bea5c7d4e1171e342a5c8c35518421a3c02c959d03f20afc24787930bb617d43b591751a692e3e8a3941d174d2e2608781bd2d21130e00e84c297070ba432c955a963f0d1458f4b7991aa032498443fb87f633925bbcec51d860f7c7604b7587be395c0a48e768ebf1d7c5244b6d97aa0afc5af4b63890e199c33585f52b4e122433786770d6212ac36580052d952d86103820500552d7677a8f2d04723b52257d0db095e408231ac3330c692d562c5887696a71b2c2164b4b8322063407d933a95371bf41b647c795361f1c0de8cde96934af40de933d19c12d1e36582cf254233dc1474b438bea303259fcb4b17812ce671484a8965f3c0c78484f71d1d2cae75483dd1d5513262649506964b1be419f824309852c869d7866d027d1cbe32b872f10ad2c76214820e8d9b4c743669402963707e44b248ff8cea1594951825322a620945138d0705764ebc71b88ff2312525258cd13f23a52c5e6ff93ea960b16f4a044b03823e3f42580c31b27d92b1eaf991c8937b2be458089bc94e729cc56382352c2612c47354ac79d8212c47344137a8662b1c09b814d1ccd2b1e5638e4696030afc4e54af395e640a48158f6502a6409a57ed0bf221208d48704af382962bca57cc2bf13f529ce53984b11cdd2bd6819903695e741e47bc907502a641da54cca9914590a7e14f94a095e33c5c78983e71e1d2bb694092c286a71ef4766835295bb582c2524ac39e220f7c7894abb96ae4cc466c4ab58c6e583a186c30d238e4fca559c06923c602d4a454a91859e4d240728a90954303249654a9f9d96264a54eca9d1e2926ee4dd8f3e953b394c0a48e7295275b44b664a91819201722f8ca910be217b46f34a918be22dba544c03b052a01a2543c06901c6156a53ec2ad119529ceb09909c94db3d44ac688ca94d70f541e980b7179d2996984912494c74c7ca0486ea94c32ed422f8bda94bf112ca9b4a5b947a44c252cc39700351ca622b872894af3fdc7f983d91fe9294e24e94b893d717d435943fb96d20afc5f0435388a615620bbc3fb06a60f640bb904f02ee3dcc7e54569abca18a42b482050b3527a633592070449273621e947c935b49547794995a4c21ccc91d842492b718848d3492f872207cc45648f587223dda463c3f12c851b4e369923b0b2922fe22688f491771aec35e8dce90d33d9c0b748498b1205ba419d6072959036696480d907220fc4424481f8df622fa3c2c1ff2c491e0ea7a84708ebf07fc0fe89ac8cc710f468e45d78d960dba2e6c11b2d0612a22bfc3ff276515f640f8d0d0752046c25545778d76580204dc045013512ce8e38f57085511766f094791a6d110601d926301c610b2213c92f034d0be68d58426817f) (ReplayFast.packedGroup 6 0x21bc77044978a22125a371c103028518e628293508c13158c5a145f3912639322b7c1ab1601002631c80088a9f517425244cdabba17fa21dc6650dc510462f9856e870b144c208437f8c4a0dfa0dac56b0c1104d634681348223043c08840878066021a042c38516e602140da8b28870b2d7c37b815d070a2dc4a30843b169e141426c869d10762d5c3f1934f2bd62da49ce8b40887702141c28b7128c205745af86f716ae133434e883d246618648a08b410c56189c268438596be0e1421d8b4f0a0a33ec4dc4385810a0bfa0dacb1319ea26e2042c08516e203c45ef8b68810b021427480c19a0a2d3a042cb57010a26e44618d05169e0304a0f88e7021a2dcc6628b1305b22c8c2a183330a9d03064d4903908925b6459986a52da204dc08c94df018219bc0da8385169506d64d4903908921bfc4df853903ee5a1c9ad94a28183537c08d811916661a944d49039089219cc37f84a3036a16344f18f3d1696280c382831b153502164dc8a6716be14243748085162604343a880c12bcd34164dc8cfb0a0a2d7a67fc39302b933ee5898b9f85b254ec5ab40c181822e7c5b440c18c3203025cfc61901e204945b847518d7a2d7a088c6e914ce0d5467d8111169e45745b98dcb1625044653381bb02222c8c6d58b5e822304443d887508223299c3f1811116ad1d4653381bb06b60ca45ab8513022254ec3f582d70ea22e7a67dcb6519f3299c589874f829e2d5a374c6e916e102165898a6716ae0b6444d810f0f1a1e543cc874f0fd2484c0888329169e13a408284ab0cde2d7c284808502ae056c1918b2299eb33d45ab4cf7915619649444cf586622d7c3a4c2d90e9133ce2fa938e99df4d2c1b6472f865a1cba664c681261e0cc40f992310e21331e43b816a998b13a44d49039089219cc8d38b4b02ca4b3a0a5cf511d463b6c0a6814b1c964aac7354be39ea2022210bc21717c533063f187f70fcd32ce0eb88fe81d318dc349868301d132ae1999638993756f47e98c9b2b2e33b264dc6bd1ba9324e9ab8b72937b26f44dc4c8f9fee1abc8054c8d9de21abc77d42ef872a186c2f681fd05de4d7a641cdf1065a33b263ec3e11fa931e64d38e5098eb2ba42ef8ae498e31ed42684495a33a1252637c3cb02b9317e20a815c989f178c0ae426dabee243a0c2c26d03093136068801a94b307cc0868a589847114ca8c4a03940655ca4f6ca3f13da284c2868882984326a481c852d2792518a500c5f51401307634784f0982f27e43dc83c318992fb602493468b2f57fc2cb4b3783f24292577c2371c6500660ad8018951b0cf41b647ff97262fb41968b9a8b43168454647f19bda2d641e18b368e7304ec57781ff161d1c5e687832088f3144c23c45ab8ad616aa25fd2932c1612a225dc7ff2d550a9e22f8c3082df36b41d3889302dd0666342851d08fa12fc35d9515227215dc4288ddf0e2e066406b87f1086e0a9c39c84ba980b0f9c72a4b4b831a1d940bac0df02e92d260d9853895a300ec5a54a898c4219d497d40e98df219d431b864328ca1a4c07444c3867e1be426148058c4216ea237c46f245d132633f83a72b9e2014264845b07e247d23eac21f011103a6310962115a21f5487580e88fcf11fc3f3418f8132063c159428d81260a323e5d6991e191de693c8a888cc31894aba45eb866252a2268c20b09a22f84184877889a3134433087850bd63efc5c345eb8cc2397c268c66104161f2c18091ed0ef217aca9e89b909a233ca3bcc2cf07f61de45b44661859e451410586610612426a444c8fb169235122a1c54305d11d16118869328e51cf6a3d93052c311a0e37c888882131b2c08485d68cfb19f43414175884201749e440ed81da05d43a292f68bbb117c0ae40878866103c1ec808688d30b648b4889887bf0f7c0ae40ff9492177452740db823e047407f84a2810f034c73f8086819b1cf40aa40899d9e01a40ae8c05219a02dc60b808921a60f9c0664089982e2c1460b80b721aa0224066d309218d022660e90d1180a433421b80cd1d9e038406d90c31f1241b420780890a8211a260ecc05219a10dc60b80cd016e02cc98d91c7218e432c8e98075080a009c76780e101b6050483690c31f124074044829b00a6065c9364c17980a433476790c907b251fc8634089811249e484a4c0581c63b3a21cc43925c5287e50f81c113352fae33986f5257d122e91c93770915063e0c7824129d12f96195883696c31abc8804b498d5e2814a504aa383e648c252ec69109e1280634886b093f33d84500810f154526d652e810f13691f1e56783c315d11dbe5a48ffe8aff1f1c4fc437b87fa4bb44af41d7813215940eb856522a6491c9ee8aab01f60dec15988ad04a21dba1bdd2470b2215fc5b041d79b5a59dc6064019ad261e343fa927126f6578c9c1400b85b21af400c86c7109648548d0837b0f2e1fd417384fb03ae00d40054837a7ba0434911878d0f1e49c43d88c83262d1c1e19680990e0e1ec43c787a524465364b4f4707a54a0af4555846502ae20da10bd38504a6565449a81cb104a19a419293e908a21c1c8d8821697c718941299595126a072c8cd8451229a46c47ba42eb85d6548c3ca85850cab1fa432a4bdf8cea256a5edc50310a21fecb224ae390360b64a9743b982262b8c1dc4bd98b220eba341c68b0d0631ba561cac31e29)) (q (ReplayFast.packedGroup 6 0x179c10f82d9262207f457186fd1be636d2571c2d91a2e179c10f931103f22f2a530d47f00ce12aa508c59304150bae28881fd0c360e6c1754943841604dc2b4476b8ad616f48d7860e8ad311c40ae93f90ebe3b0a1cecc67149a379c6cc8e9303fa044c5719554811715a437e808b0d621a446dc408bad6e041435286fd0ed626a481c871329be3cf45a5808b153603ec5a4833f07391dae68b85691b7217d43b589d714220bbc517476b88e2345c9978daf09c23cd422f8d4e8ad3167c68b876b128615a42fd49438dfa19cc47391950f562de423847ab87d251fc535894287d31eac91d83e88ad31dac68b859f0dfa19cc0eb862924661de48d38a050ad211c41178f351db6087c1538c448ed7167c37e8a310ed6199cb0586b10bf64e745308a9329be3cf459b858f053d29863b586fd0b3e199c35885fb273a345c518847116462dfc5e48a61043e13845954b238bce07e4625821f299e56723b5cd17020a28c42f3876b16762c8c11f4b3b894a345c2f3859f0ce62dfc5dd821f09b6044c8098fed0d4a5ac23b5cd170bce04345e5823f83f20bb43c9876b047e087c6254b379ea257d2045d03929be0644239808b02e92cae86f8f351ea233ba3b6c1fd187a350c10f876c964704340898b428edb186c9ec881b0eda08fa264c73321310da6260815c820b13240828b230dfa1ad433391b901822cac1b4821f18da312c7fc84a3023e2ccc62d851d238a44d21b4d12b0dfa0da2595c0c10992041459186fd0d6a199c8958b2b1666128c08f8b370faa312c4f084c518792cde1178231002602d48da8e50965703045958c4b144f27842658c5a89fb21dc9fb44c996be041459186fd225646ec59b8c631896289c2c684fd24762d042648b331832047ca4b44c9a25648ec2644b3796760412513cb5f22561bf48dd8c63170e164427e923b0182289c59b4b5f8722041459180c10b0607f4aa144c9899223ba5abc41d08e116962d28eda83930f4c1ea80292215041689581051bba46e48958b23020a07246f78b571b7214742638ff9226a324498f91dd129d2d5e37e91b922562c8c0e48def0d6a199c68b8b5706520daa5abd3d1094634220e4c1052256377437e91bb225617ec2c881c91b722f9c5b7815d098e07e485444c9974211c20e4c6fd1be61bf48dd912b0bf5041637e86b50cce2ccc5ab81051c6a072444a41058dfa1ad43338b57094646ec0828b330096047401296ef2256019c11780c11a8a156c26490e896af44ac6cc8b33225636e46338ae90a26502c5264b298736585c24b4b2396462ca48958a4d022636625a1c4a51af52d069b2836e96532ca459dc6fd22560304595c21f06d302247a8887f06d12ca65918b13962630f2591c6fd0d6a199cb5d4b1382262782580d1fd18c52bce0fe8a488cc7198c8e945df8bbe057256dc05909be349256bd22313dd2b4e8c1815c955b2b4c2898d7e9547146456d4a7d956e04c456b40ff81fe2932533c5bd263254da513cc670786312a50fc2af14f927ce47d80c0937f2bcc83d902d028e3fba4dcc9b9137e41ac11d9072937f08dc11a907c9373418c830823920d126d650f89f285ef0b6490c8331295608d417b49059e6a019c64748c3a50a32d22bbc4c70aed159e2b383449183059c41292bf25ea188c5138b8b0c2122f616c92211131227e3409201107a54c4551869a8cab157c9af81fd0bc2227a06dc0db0955119e0fe82ed08ce19543ca44c38a52130c6594867acfe3432304c2fb0c111b6e281851b0db51fbe0fe80c08e43186c28687208e9f044c4da4543a8be0e541cc8905021e2ab2271cd450181132694e85fa8427012c21e811d2ae6162426941338aca36b2088cb2b1d690306589800b0e9e299a018c1110017002c0608b23006250ac00e8c9680172c4c005810d11324804018813281db2c4c5b88085810a002c0868b6523820dda060cb13010a002c08680c116ca2ca48ab89b881832c4c4dc808516ca0c2c005810d0a861e5c42291a316e21bf435f80311676230c59695e68063002c086808516ca188c01892bf246619cc5a78b272a4a2dc2018c00b021a02145b280ed165200c45b88beb16e62c4c44c878d231a56145ab4031801604340428b651372138c1bb8b128017030433b800b00624afc076c6fd16e203c42648b688063002c3f78867010a00c45b880ed0d1e3d0c0b2818a81db2d5c00580c110ce00c45b8808516ca1bf45968b730d762f6c5af403180162c4c4df90cf0061002e5ab808516ca1fbc4338b2916be140c35e8b1305b205cc18588c1117a1a34240851901da002c410879b026903b606088670c3248cc3628b29162603b45b886f516e60cc4ae3963881db2ca40428b65162603043f7830b091a26fc109937f2a160ddc0e1803501d913260428b5f01822d942648b568e9f02143a78b6490cf02145b28cf91371044659489b90222299a3f7cb5f137202145b28b231682299c5ab85191602219c59d8b132b8e1fba5a0c08516ca2e244dc4b0182ba02145b284c716ad280e1cb84d0937f02148f34867964602145b28b13137e2dc45ab88671652456c4dc486781821bf443349bf962603040038b69072e0e9c0f995cf1f7d230e5898085164e2e7c5a7474f8e9e26e23a8d2031131069e00481a68e2f425c38b437b8c420dea21cc7d70871041e08394988dd3) (q (ReplayFast.packedGroup 6 0x156c352814b140211c41098dff24b602d49ba813705121d7c385414b8dfa022c28f96b70ce65ac41188f51032621d405a80c515ea05b409b937513de24740a5455b8dfa1ac4ad58691045e2ea4252451f83921a442e286b0853f03e4a3f81f702d20274060851f053e28f4763451fa8fe0304a50809d01161bf426081fd01f229cc14f923b140228fa260c4c702b90bbe7be875f037a12da0fbc1690182022c08286fd0ce6239c34794ef2a6e56e4ac7835f0fae07dc539947f020a05a4a77835f01161bf4347958f0182239ca9b87d70ce656e40fb8a730956036e01e80da847f2bf480d84b5216d07de61185bd0e7905a608296d9013a5adc06086fd0ce605a40fb84870a5e476498c84c106be2044b19961f1196580c99a82851be60a0c5308d1b00b221d45bb891d026e08fc4c982ef1345130604e81f7212614bc24384c111aa496c28f8ba90955130604e81f70a5e1bf433386b123b2121c24496b70ab64b0426084ab1be62c5a2adc08b26325b64060851f14e64774255451f81165b64b5b80c10dfa51fc98c8a7314da28043218dff24b5130610592c10b2212aa0fbc4a509460274b5b86fd0ce6471410986b082d324f43d194f10949027637e8557013a272437e809d0ab61c4cb5b8473016a022c07c8a6103ee198c79e80c1098228041188a7326ee4b04a0f81690955130637e809d0ab61c4cb5b8473011603e453081f70cc63cf4060889504160e2c539877114da147c6ba41f7ad6e1bf481c871303ee2a940c641f7813a130408d96b70dfa3cf42d281f7257230822d2c9a9035a4b3c81c44c1813a5adc37e84ab0f8237cc499409dad6e1bf404e90390e26130455281908983027437e8713207226a4b5b8673234e3cf45a5836d01f61f7c5a492b92b250276b5b809d028a5b6405980c70ee90276b5b80c101161bf404e869114021ac41d785db040613044fc814d0a86133c79844c181160304b5b809d0dfa280434886b10bb6080c08f815d01161bf445e4203875e047c0ae9559040613042d289d48983130480092372b41169650782ef1441080e485945f029a07f4a2982ef141d027604e931f0e664eda04ec11f2d6e022c37e809d0f72246410185a5117b2a1c1f645a59a12502c60f43ed899e3972101c9190f72057450a89df14460b641c984c12a99027608f96b70182022c45e845b013a16940ae890b04060f0c2f383912bca246c1f6822f043e266c7f48f8b02f641ba2d2c8bd2da2047c09b4203ada2116cb5b80c10116057448583c30bce246c10f85a5040608c204ed6d108b6047cb5b80c10116037c7b4809d002608bc09b815d12160f0c2f385a5043e246e4e9944d13a922f6b5b80c101161bf445e947f2bca08bc0ae83e907862f6479e86d6917b1bf40ae8a8706e9054e0a687b9043e04c48129021203e3d8c0a99022902f343c19147f39c822bbc71847939c9608dc724473ba02241040a390908e172ddc0ae46e9adb2155a2c1ca010b0612dc3af813b029e3df22c1c9a71fc5049e0458f3b147a0f1c58381370786049c5e78f28898b13142658d8e89cf2b4408f44a780ce129c3af44c9a7ee46549bb44a783f204ec9068ba6877b02d495d432f83f207f45f042c1826239f2122c6bd065d0526593814f2816363a08ece8904221e6a045c0c1058204740a486fd0d221ac42fa808b0e1a0912187c9a71c91091610581fd1a2e0c3c724824514610c3ea3f805f2da229845498a05216e42c41ec90ba8583052437e86910d6217d46da411d82920b04045804b023a1a44339856b09a50b0604581490dfa1a4435885f5108e019c21e8d170582022c08f81490dfa1a4435885f503fa28bc5668c471b46226c35e85090f2e2cb436342c19d8a3afc1ed83e51d824694761425f83fa17844f24245821e2b3a11fc1fd1425074630d8c62832708cc6fb8f51064105a62c885fa829b3f1c08781131501052e4d589928293345c6dc814913ae1a2c10f814b117a05a40a68a6b247613220a6c14913ae36e4345821f029622f40b48d17029a169403396d115c505a619489d714da08cc6fb8a350642064a0a6c1490116275c0a588990f26205c6dc868b043e22f41c88583145e327ca3f89d71c960ca421e811f0096201408e8a3501f60ccc68189ee829736e40a489d7043e022c4ce8d17021a045450d814b02d207440a684ab1ed208fc7c6817b20e108fe119886f10fe1ba47c289c482d30f4c91d947c829b022c68b8149133a043408a8a1b029636e44eb821f02d205340e8c9d71a2e2e6453682331bee3d4451a83211586064e19989ee829b345c4ce810d022a286c0a5814d12363da4255414d9a2e267408681151436052c34b81a9029a03140638193046239aca6a873b0fe64d342734169816a02cc11885a517323da4160814da31212920a5d47f007601a453596d1094e02cc8c481768293345c6dc808b047e2a0c10f814b28fe01a453588532da202d411890d7029a052480b414b821a345c0a58b23046637dc117886f046221fc0e48321004a074405a80c5019205a40a18a9d128a04941878f291cfa3be47758ec51d320ef4075807304be00d43858244861f043468b8149145224a45ba8e651cd2097c73d830f00ba2e32591cedb029a3a8a541c10f15052b8e7f58fed07ca3f9a11fcd171b72179c571870d047e2dfa571cd171b72) (ReplayFast.packedGroup 6 0x137c6ff96e30c4a345497a860f0c2a18b412081c5078216c40f281f71932236461741f789ea19dc3da862501e21a5c7a7870083cb333c31b8ccc838b332c64a88d9184d02fe244848701f202fc015417f800e358a04ac69709a1022e3118425085a0254045416d81e21a5c12e857509a102ee03d807d017602f43e7416991de05720a9c0990f064b220a5d4b51d5d04be150828a8257377410f8c5a824f4adc14840f9805218942b980f8820b189410781e501f3094402b40db8056341c72c40d39aaa175a04ed56b041d022e03e833a80af0a5c308404380760a548da403399da3784a348aea801f1d7ca2f899103f61d3a000c0331566000437e86910d6200cc2e296b7013a11c4500800f075e1ada019c0012d6e1bf40078a010d2219cc021820b00660a1c140827f158e2cc2019c6fd00021a4435885db2d6e022c0078a01018200cc02b820280671bf40008a01008621dc0a19279006604da02bc0330321010e019804303221bf4000808b006602740078a050182160c02b86250ef1015e02180330116027400786fd00022814348805703525b64ac78189123a049c79d4057820a003c060809d01160004444835f0dfa28140218a012d6e0ebc3df80330d221ac42ed847106aa04dc4a195690406097473e8eb11c7a05cc84381c4808700cc37e80010d221ac42ed96b7013a11c4500800f075e022c0828a05164e030401d888906be010c0a1813701a5010e00780c1013a000401d96b70dfa11c450083af140a1a44358802702d214bc79d829d160e07f41334033813a003c37e8001140a2804b5b80c100ce13f401996150086049401293e3294a5282019c105001e1bf40008a0109fa019c04592930d221ac42ed96b7013a11c41d78a05164e030402b888900660d7c069c15d2ad23c5473e8c6921320bc448d4057801e1bf40008a01013a019cb5b8471075e05fa019c00f0dfa0004500806701164a4cb5b809d08e20ebc50282c11da63c7c90e8c148003003c06d84e70116036c0a5805f2da251fc536809d001e03e4262885300765adc060816d02a600047de900b1fda4004802805700de04bc098812b01a6103c019843306e630bc10c821d0e4905b682e80da8297022c060809d01b603e400784c510a600eca3f91e300ce01a493c934b2da2017c0098c91137e1cec117823f046a506c2574149949a178452440f981b6003c04e96b706aa51fc8f192792da2017c502815d00261eac11790d72ad25b449a5803b120a3eac85d9105211e05ec42d40db801e0274b5b80c101161bf40a58a0508e2036c6c780f902ba55a44ed81f7148103e659388c502261f843cc80f91836349c34682d919b503e61f694e7076203e206dc6fd020a022c06096b7013a003c06d85db0d4a2814238867302da05741098149241a2ec40d486e318d21f1cb419354842705742389569149a07de10f83c321be147c8af416d81b6176c63396b7013a003c593808b02ba30f461882a72831052e04580c12d6e027400780db0bb62c9c0fb816d0abe084c115847d118a052c3f086c10e125752115c00f01825adc06d85db03ee1db40b64213aab2052c512416d9492003c6c9810501160304b5b809d001e036c2ed816d0d4a2c9c580943b0a2e147465c95b91bd507de06096b7001e036c2ed839c82db363cab8847d02da37646b08a4103fa044c594416daae22c9c344814b147e315c46282d90262087caec414b964e547440c881b0fd21e5c462935f13c1036eb5b809d0425003e0a586fd01b6003c25581f70116422c04e96b7018219cc53087b502d905fe0ae851f06e905b62b484a702fd052e04e800f0dfa128cb5b8a61090e05b2007c6fd0456003c2c69232801f003c37e96b71bfe5292007c0db098e5adc37e8a01001e3204b71809d08e20414115947f0d4a07dc339829f07d219bc3d18d0106fa1c2c082808b2d6e027426386fd01b6280414f822b0d4a003c64096e30ce60fa433787a31a020df42ec923328fe07dc060908b14e64f8c0c6835f02ca58cc93e8af303fa052a1f4d22d07061f1214fc0db098e5adc37e8a01001e3204082822b28fe1a942ed81f70116422c04e80c10ce648ccb718dff05ca0e4430c829f245a2d6c1f444c784561bf44f1923287d304ec7be875f09960b0214fc17f13de1f6c4f6422ba8fe5adc04e86fd0d621a44109c15d08e20fa20fbc6fd03ee084c25185930b224dbc358421383ee1bf433386b10b1e48ca0fbc70d041505a602c8a6706e9036e06d927901b65adc0b4804d262a036c0b486fd2b5612944238593024905a64e680db013a5adc37e815d01f2211c25540f994020a7a06dc169013a5adc06086fd03ee03e41098a3d095610f406d8ec7045605b6500816c853f0f4ca2c422b8ebe07f44ee8a3f134628e4525818315f627ba109c0f9095603e406d816903ee022c949843d01f20274b5b80c10dfa05fc0fe814b02db0f4c23886b68297280414e815d099e3cea093cacb0a3a2a8a07cc0f90dfa5adc0a5816d28fe07dc0b4923b04262b740934213ad6e04140a58673087a55cc3108810824f0274060808b026e049c51e815d144e131c52083c3043e437207cc6fd2d6e51fc0fb8169013a19cc34886b108e203e41098137147a55a479b416d90fe08ac5008dfe829751fc0fb810502d20274b5b86fd0ce603e414f82b10a3e)))) (q (q (ReplayFast.packedGroup 6 0xb068fd815c84eb084c10cc21904ea236c0ff897884eb08643bd806f00e60a8413a861d12f108663bd80e70aca31340f9821885431e3c1604295aa62237a11fc0e7006e0a0210cc23500de01cc46d9171018106fe3d28939122e06fc11f80e7107a1dec03780730432006c4bc88e3119a186c8a088d284331e3c3bd81f32a6223a415088c8837f08fc10c8295037e0e9c10541bf84321e3c11a829503e60bb408682e70cb208fc3bd806f00e606fc19d88d322e222d219dc7f70ef601c403a806f00e613fc362850904ea222a0dfc4a9091219ac7a686230cee08d41aa806d0d9e040400686491a2606fa0c0c62307fa06043074295843208fc3c78295075222b4a7181010fee1dec038807500de01cc1b288e311a60cec445436580e201d44b388a10677142427f429580da1e3c10c82950c4619dc19d8029004e121c2a683ff0ae20e841c787730b92265219dc219047e0cec16c837300da0dd412c802b05b201c403a811901f60dfc9358e9501ce18341b2437f80da096401580fb046a0d54073869700e201bc1838f6c86eb0b64073806d06ea0e741bf8f6b01f64bd41b2cc4d06c90e76036807100ea01cc82a934101f64bd21bfc41b115a0d961b280e686eb0b641b9c0e7072e0d960038902867708fc11a80e704321e3c1aa869705d2043450142958cde0b5c174810d1e9a12e4683423f846a086442287b70f1e01b4129823f104a281c10e825303e60bb4173810d05ae4ebc71b93dd198d08fe11a8219108a1edc3c7823f03e6266433782d70cda0ba41bf956e847f1e3c10c821d107a1fdc17395310cb208fc4a3861b228223da11fc07100ea250414a8966843b1b640f982ed05ce043416b85f30e1d08663d2806d047e086410e89371272243419d84c312950cee073821d047e001c49b421d847e1fdc073807100ea4dec10e833b000e259a19dc07500e21fdc9bd893a843b01d403887f726f6086449d81d70aca01b4261821c84e307cc3bd823501ce1a5c037807304e20afc076429f8ef608d40378073119e09c415f88b084271dec11a806f12f2084c46792971161084e4bc877b00de01cc471807500e21fdc10942198fee01c403a82190ef608d40378073053e4904458429f80ea01c43fb937b12d108fe0738403053e08fc19d801b12f10cee3c7877b03e60a84160d531119108fe03a80710fee0b049bd8403062207cc11f431181ce006c4b3423f8f4a1e3c3a59531127208fc481801d11bd0b06201878f01ce252c00d81f3054f54c447542a180de01cc4ae429f907a1f4c30d8287053d05b611a83550c4a094c0b69594853f45044a442958a0e13fa11ac0e7046a0304a30869b051717bc0ae426781ce1a0433f88f0846b248411a8266850f01d4037861b27750a06a98890284ff24e448a422b8fee1e94038807504fe24e4115427f8f4a24e4486426781ce03c44bc423590761e3c3a58234847f01c4037888d1ef623aa11ac0e7121208d446d959d010908d6073807100de54c444c81f3021a006c0eb839711463dec4a8422ba6f6244a10ec7a512721e3c3a580e700e201bc46f88912a623dec0f98c4d121908664678213a6f6234a0d8c11f0cee06c20fac1f9018106e616c806f00e60afc0fc81b882db4f5cac840e7930e039c0b6896904262fac37a81f500e201d435e82190a06104c919822b119223a410e88ea8457084c37a81f517d60864281841324661af411588cf126e187c1ae88b084571bd45f582190a061af4038807526f61fe43fd920110a2236cace861f115d0866038807511ae23f449f8507082648cc6c7937b0ff24804ace88b6842724840fa821312e6235c47e833105b231dc45b421383ea248410c8212843b187ca60421391a623dc10982d918ee22d210cc90913160cc403880751bf64a2cb42421391ee0cc44b641f583ea1bd4188420387b205720fbd3af04a60b8c192834704d907d6038807512e224844c589691bf6146c3fd8861130a24220cec1b5027d05fe0468093013205940b38253044e12ec07c81b5106505b656f94df08261bec339816d02fe4e744a3850712d105fe4bc86fb0ce601bc03988e3257e1df4900817f2a6623a20bfc06f00e6238c3be88150a0e249c80a88b482db4afc466850711a504a60fc88b081cf039c37f89870ce60004274812915be233ca6f84130a224afc4664129800213a44a8812929be104c288862310f104a600084bd00de01cc0898f5d12de04a4288841329bd04a64b386ff273a24ea073c971130e039c28184130249039e4aa888101ce252437e867324664afc3c040e78a1623143f5879729c223da01bc5750d2e03c404b800709ea19dc0b683650f6a50dc05f95b72dc637fc0f280e70bd200dc28681f4806f15d434b80f106ca13d433b80970f6a001ca1b80bf2b6e37fcb7181e501ce17a40b6861b072200dc31295bf196a1a6c41d884510261e943db819d03e604a466f8e8718b104a60b685750d2e03c41b284f50cee025c3da8007286e02fcadb8dff2dc6079407385e92b7e1a6c41d881328aa157409488dc82db05b40038bb5012e13d433b800701e215d434b87b5286e02fcadb96e31bfe07940bf80e683cb07147aa84170ac107161298625126a2c845c5861282ff025c00384f5286e02fc34b817f09e61e8a0bfc0970d2e13d407880070aea50dc05f95b702fe) (ReplayFast.packedGroup 6 0x3eba1a1d50b14fd0ad69bb8ac7091623720dbc17d042e006c91c817d042e006c3348667036e55ac1a18faf02fa085c00d86f92806078415a83410c420fa21a1d2b325b506de0be8217003606dc34b83050686553ca028fae86871be41b386e7183a155a162c3050bad085e18a817c836f06dc0be869326d63d6cb5686e50e3506de0be86210cd21a5c8f283890782439a0bec6f902fa0d0c956836a82fb0b1410b8697036e0c140be41b7858a06da1f4c43b0de10b1610b86f9286e0b1405b87b52bee197432f86eb089e1982162cd55085d085e37c82c50bca03c416286f9042e38d45f782c5042e1be471a80f107d21a5c0678ae508f2364a10bc0f10df20b1410b83e90d2e033c2078bef13922b6a157c2af0f75103e16e81f3195a0f6c29e42c581e2016434b8b9117c20b646da82c501810ffe1c195ba842f085c55743e9add20fa431280a087d30fa419f96e907db174430243e98df21a4c49543dbaa16074461643c5964e11621e0ca330bfe0efe3498ab483ab1a5c0ea43b9a7fa4c9202dc41900b50ccea6d898508860cc416c87b70f2e1c541ac835b2a6247bc06a819b06650a1e5938286876356749f092a6873b1af499b428783fe0a1a1cdc5f50d22123a1c7c59725650dfe20a8963129d0dd693c947f0b350dce31396508333137c6c74003800606621b2c00324a5018e0018062867b000c3a140f7800603da19dc0030e490cce00183be8623000ca38430b80061cb2056c00301590b5600187228597000c39342c180061caa09ec00302790a9e1d4822485430e6c0fe861b05d6195c32c8585298e125a14fd39d0bf50a5628d852118890a4e3d786cb2d950a1e30e887a850306ac0d694ee84ff1abc20a427b878a21f213acb61220509c679486af1e5908e66eb82711476315416c823904ea000425e84e91b4e36140988113293e452213acc551476570c2748da72816361211ccc551bae28ec13882391b9a1bd4347815d1b92138413a8cdd09ae151c0e18d850f1e2264a988da72b1e04340f98131283a0e5c5ea8d5908e218cc709909e84eb372462a8a3b047237346eb86f50d1e369cac78131029e2b6418a932f08e218cc73d427184e2361411c8dcd1bae09d4274823484eb1bd46e4850d273a3562138c2391b9a375c37a939d05a908e60ae82391b0a0e6451d84db0fde0ee2133c4db2c210996274800084c3133c2708da0847f2db466e42399bae08e451d8da709d237240ae8c551f0204c49fd8beb047e11c431986af205d08fe11c8da7147631540988dd71f0213a46e48beb08e218cc81f42399bae08d68dc800105fd08aea1d8a4e822b04547dd422397aa397c6e642199f7e315210bce35177d024619f80911a32085a109d2851f7e2fd20dfcc8d1df106e60898b82832b414413082652135021e02f806901c644cc01d8f9f2252019ca3f8ffb22424ef4043416d87b605720acc127267100f637e9443288a19940ac836f10fe0b2c044816d10a649448da8c0d007a030411b814920ca40640a38fdc831f17c40ae416da3e25114a21866502b21bf41b782cb05922c2c0b68e711b72319c0988a4c82db21fc04485a30182393c0ca828300723c320acc6fd161640c412e835506de421416581971e1600ec8da8f9f005a00f47fd8147043504a66a080c0823b1a3c36e40e7914e0b9a06cc1f326d502a619e8165151a062c0c696b3211a0c92052c6ff24ce029465f80d9246602a40638165169502a60528cbf24ce37544d48dbf149e12f4a1b86ff023a37c41b8832918d60b647af879f2425029606c80a9061604a407380a48253499c37f836d01ca587411185ba823b0cfc37883c52571039e6f889a924ce1bfc27880e7032206340868157197a0ccc63540e7884248ca06ccd9b1d36366c4d484bd1baa1d4463540a9865236fc635811d149d029693386ff06da19dc8748c8704f5024619f86f9164a094c4729595011a0c940d695f680eb24bc7bf4073821a063a038ccc101b220249cb406f8c4e19d44b1406d884606340c880fb27f9000e00188a901ce0214001c06f1316039c11a806d107624248ea89810ad6000c42e87b129b60a4c316938d11b501be11a80e700da20ec8ea89810006346446d81b91211000e48b8073046a24248bd87a72402039c38f806d10761a0434d879b2b9a08e40528003015201bca8d95330ec101be03980e7046a24248bd87a7113e01b441d86810d361c7c3cd95cd047222e2036c06f03e604a40368561044e1b6410981bf01ce1a5c03882dd0126099c34d869d097a056411a835501f20af4129816d0c5a0abc1a8866d027e33f447585eb12a501c611a8355012201aa036c06f03e6084c09481bf0f4a1e3c073806d1272243446f86812302226434d84bd021a48c413f8007012e02fc252406f80ea01bc03881290c4a1e3c073823506aa0a9c33b89eb11d20874173823f12060b5c97d8fc30c762ada037c06f00ea04a43c7823506aa039c03688ff012e0a02037c0750252094c11a835501ce1a5c037807301320c1c7c740758f4a1e3c49c829480e301d403887f726f61e3ca9888f684271234094823506aa0864109806b0455086603a80710fee4dec3e98311050e24ea109c48d025202441154129837e039c10c81290542084c14f827124620b02094c21904ea04a4467427581ce07cc13a9231037e)) (q (ReplayFast.packedGroup 6 0x210441c862f19724e4c40e918d0f32094c0cd81bb00c6058417a88570e6e0692136c59f0d021a5c067966e834b0b7c0d285b280d7094c312832500d615840bf82dc849b1a5c1264223844619d43398bd684b70f940ae4255865e0302126c25d09a1088e3398304826b0934b039272825b0cc416c847d05d21e343ca878f025a1fa43d8849306b6144c09a40718a3601c209ac3310f361ec442e91ef242604d41ac898529b60a9406a852306c9085e17f89ce84271f0c9ee41f79f7e296492741ef807647740c841d1865a07620dbc5ff02dd0416850934b1d9103fe08f90a30a863f7206dc4ed0001016606d80ff020a024c02c936b03e606dc0e88cb52a16085c53d41d181fe041402c81b726d607cca8582db1306523a0dbd36b03e6074202cc69701fe15940288621248e19d40828b27036e4c743c3886b0b2e1654a5b81f30722341c624867108f603d434e883b0fc612445a68058836f041412986210aca1a5c9b585ff071d0416028948101b703fc0498b27012e2fec19f407d80f601f49a040d985c24f6a061c62302ce01e44608259063e0ffc0154093818602340be869709a2024c0be869707de1342049c621248e159433a8f7710d6165c74f90e726ee4acca5383270c7a2304a3a408d82fa1a5c312801d04a6346403b828f0bf203bc1808e7927320d1443b8f0b007e041446080da80ef01dc046809303ee059c0b2826c818703fc5938255018603640eb801b01f2496c0f9841103a207bc0db869f0d3a573c325839122f907be65195e123b507465a28c3b0d3620ec3c788c309aa4a1465140d9818603fc27a8b27195a036410985db03a2212c42893810fea1fa434087571612314c3f3860483a303fc27a817d19ca03fc27a80d903a220ec8c08c6283a3084c2ed80c301fe13d406c8625164e07443d9883d23022adc5848c53198218120e8c4f5195a2c9c0e881ee8427030c07f84f5195a03640be8625164e0f1434f883b108a1edc0f78ce503a3084c62981d1198230b2109c7a50f1e48141ed81f31d0e32e20f7c78f09ea363c61c8223240a34fa06cc0ff09ea2fea061c69702fa134407f91850186176c91883ed03e6313ca858c6681871a7c42287b710761e940be80c319a607bc02c40c38d3e21143db883b0f4a1e3c0be80c301b2084a061c83b0fc6030c1c888ad00a219d42b282b484ab014431f83e90816104cb56825504b50f1627a83c4882705f431f83e9012a102e064862525fa0934558959125924e9c15943e9819202d407f84768447388c6c9419989b2066207fc051044603fc37b87b502fa263c6f98697060e1c0a07fc6f70f6a05f44c78df30d2e0c1c07f958f14fa3842111c3e908162a24111440b82ba17a45448dcc87d31af454483e90a0a102c0038dbd246a312cac18bca88172a241f48ea10816554ca96440b97de4e021f4cd7b0cfe364c00383e91612504cac18bc487d31a6c41d881317560fa441086bd0c9e360c0ae864d1a750fa6653889d13fd0cfe34b8abe823b18e4ac38d7a81b32f546578c55280e3372028c65d023a32dc06c80512966047437b865d0f6a0cfc06c80510cf236f41f4840b194e144428281ff175d102e34e883b0fc620f46de840b10621af46ab926502b9102e34e883b0fc6102c2bd8d8c881707fc5548f4b175a2ebc5bd857908fa1af49cf43e9a716542c8ac433f81b2047437b8df307d2006c0f9950b22b20cfa1f4c0d9296601421c6d50b067f53449c540d9823a0fa434786f70cca293c60e86e90c420dd418282c680a31a3c6cd80510d262d3406c805883df30f45e29407194501667df8c3c80a31a3c34980511bda361c61f8d95081e2d42028c11d0dee19e432e833f03de1a7441e80511b0634fc205914080a319e40f7869d10760cfc08e86f70d2619743da8059175617a444e8051178507be08e86f70cba0e343da8cd103de01621c6c33f023a1bdc32e8ca71872360c35e838d1362102e3da8baa871b1a4c3478eec867f001c5f7817d000e30e466986790d3a542c1bb883b108a1e943db833f194208ac59f433f9b8e0caca038ac1106e2f0208ec11d071a0cfc33c869d10721fb46c786931af6366461e8d85048a1464b2486c8867f105c08e84f5071a0cfc23e95130036433c625433f867e0e3408e8b2709ea105c2058dcc867f2c9c1c6833f0239102e33c86650cd21af423f840b003607cc34e883b0f1e4a14310841327022ff438794d0881711fc33c869d10761f8c3fb84911bb61af433c93811b6a359c2059178882f047427a838d164e19e4311841708fe106434e883b10861f8c3fb880d09220e446ed84831b691066593838d023a13d420b847f067f19e434e883b0fc612441c8833e882f188c3328dcd18aa534ca2084138f1e1f8c248949b2a610cfe3478693253108ae3328669270a1b949c6411d8d1e366c1f48b2704561a3c63580c10d2637b464f87d506020cfc08e422b8d1e36fc1158cbe87d30fa43478de887d30fa43478b710d1e1a4c6f68d87081f2214360865487d31a3c635438d8d1e03d213fc27f0795086e35e9604832b41440ca8f831f2506de41d878f250a542c5fe402f805e065c10d417d82fa10340db42179a462fca0dbc217036d0e2623c80c315b10d9e35e93cc8627136423c41b7836e05f433a86f900360c4c310856523ee0e343c491c904b6) (q (ReplayFast.packedGroup 6 0x45046b34095814e025405380f100c6318a078cc6315a6057407885e31bd6098441c8845231a0cca078d6630d3620ec41c918d01e203dc08a819b042232ea0cdc82902fb14840054115842232a207bcfbf17ee1c42078c1cd014e18949198329173a4e1433782e105c6493c0f2956e81ab0ddca85803505b21a04b6187b70d7653b48c7833110b235cc199965323de110c14d819b0b4e088406a82cb01ee4e7a053c15d047e029c078817d022a319452584dd1b2d045607890e30d7619ec08a8a212a5a4e04103c5050015045633d800b2522081a053c0f102ba460c11380f102fa22ec005815d014e3194525811504da092488c959b021a141c0c581911ad206a46db803b1e9a108c2108131030e2582136c22704cf088c8d3411584465b6a053c223044e5b6c07893a110762e3c41c87ed00160d9c0538acd1ebe268a053c22701e24e8441d883d171e0ddc086800b10721fb48a082671e9a0d9c3d2848d02ba0644845818b0076055c4178187014e32a47af89ee814f088c1bb810d0316055c0c8800b02fa0d548d38115022e10844968961014e16ba133cd4d1ebe284a056c51b1c76140c28d968510c6202c9df880f066e0cd4b638463067a02b43e8925925ee37ec27d848507f109869d08c08822f088c03691a6814f542c1bb803501d6045c39887350eaa09bc9bf80a68493319457382c3149508fe10c822781e21a5ca7b80ab0c0213cc0ea4219844659c2103c0f11b2505862f780c080ab0e34527400b80160152049c2ff010b4cbc738400b8016024c0424155826207e47344085810a05546e440859b4e021400580011bae057422f850d02aa13b437e92330c3215da0aac223010a002c000815d09d205544ec8a1d018228acaf587eb0f2e5674b3889c682ab002c00084e91b0a088c0058001010a12f40ae85110726044c48f81610fd61d04b38815502a105860ae811304ce470c16c8c28810b3564b5b800a80ab015466e406b84a61894190835127ae0aecac84055947601540358c5505b20cc44558da680ab315402a806b1476002c16c83311b921bec2748b951b4d01566c2808502c207e45868a3b022601ac2348055025a369a0b0ca3b022601ac176878d0f32315416c83312426369a042c08502c2089c103806b0d7628ec10c8c431b460cc447a921f021a08fc3d8421982c228ec0e1821900d505860b08dc8847f388c9ee8d488433147410c423989c20572113c161040e01ac3688bd10a5e4bbc0428bd32c36082c9978ec682c32f5410381608433181c62a41618446002c37d91951b9a01ac0b0833118a905860ae8c5500161bec0358a3b05b2369c5ca84e928260582103c00b040e1bec6f982070a7628ec03588d117020b6410c8bbd022604b45e3421997020cc400586fb09d22e545e34207947601ac1038b8117a20b6419888ab178d081e51d806b010a075c62a82d9066205741308dc9038622ac6a495b10a1a15220decc77018105565c089c702622f1a049c6d1047101ae11c800a8063089c41f806a801705540058dd519ba00c462a81bd047e33240428dd702ba024c2f781f6837b375404281d7003607cc1458fbe82ab002c6ea80311b9a001c1e48c7a801737540788dcd02aa2f540428dd502ba002c0fc85ef043105566ea808503ae006c103820503e618a40be8dd712d600745ef8caf1b92092442685db02a9053e946883b0f4a223c0a7875882ab12f426a88671b09045637f89a9207202a496740ef87320572042ca3b02ba02146ea8ad9021e518427280ef03761a74421873f02a903be0778cdc810b2b6408a8085037a0a3c07782170bb6298413681bb28710a3e2678da684db06f4077826d099e335a136c0ef022a298417f8f06837b047c0878115010a1bec0de84db1b0906f65438e5c822b03bc08a8ad90376337208ac08509d2047c2188fd10d5e391cb68805f1fb631f47eb4085810a08e462a80ef0da23374060839f05ed021662a808501de2b646ea806305160452042cc55010a37520d2c2232329053e31685aa81df03bc0a78dd5012e37320a7c0ef1baa053c16e81f314aa31520a7cc5515b20454ae79231074e07cc8b68d84822b0b640fb81151b0903be6d38a3b01de00040a784e918aa505ca0540ef8002053c27484bd157a30dc50e849901dd058662a8d8505b20e64133414f82c2053c11c416182ba310c6d08ac91456226c0de810f0f2a1cfc93f414f82c2053c51d810f15b1053e0a7899f13b2143c35d95e70c3204920a7c001097a053c54280a18262028444c414f8a3a1a1428781bd029e3b749ea880906521d2c3c7958b05d2488c0ab82d706462fd20b0c001097a2b546288a37021e03be44d81310143452c3ca406380c6025c672406380c6167c34b85f9012e36d40b0805901421a5c0319401249e04347a6859f02ba0f4c1e183012251028616e81f300c650047df406380c602843e681a48143088c0d280ef0bb61a4c31b8e4501421b2c311862528ca1bb416e93ab08a634cc14c83190f7902860d285db014203ba0d2c0971bce3efc0f982dd0c461a5c0b086930c02109a0b0c0971bd6018e9d8806306621a0434d834d120e20e442287990f6e0d6414d84430662414c0cd80d50c621eb4401830b0622015417a406384da025c198859f0d021a5c067808507f625dc572869b069a241c4cb821f0c4a) (ReplayFast.packedGroup 6 0x75611185c083a3088c15541cd844634420e3c223100107161118360836b088c642419b84464afa0ccc22306c50016111800482e7088c97d4161844633aa0a7c2232d6104a611184d2822b088cb0c40f98446258a078c2230e0902fe1118810815b088c0f540a7844651ca04bc22303d902561119358811b088c985405984460e0a02bc2232391015611186ce806f088c338403185fe46f200dc2570e2d003657b8b3e800f09ac003801b03e65184a858b132a01001e00d92790446001c04a895b000e00c402b801b006e09ac0f98697060e025c00680110092050c1a194b900a9015e21e94e4801b025c34b8307012a001c3108565248e00dc00d815d015a00342c880570b961b348e380a680af001c00d80370aca188404a80ad0d2e0c1c02b8223248e341c2b28621001a16440ae81e1044a2a9c33885cb12c61a5402c8a44801b023400640ad8062006c04b8bec814f14cc522409784461a5c183826b012a001c31092470062006c0ae820513d2058404b91e1014e16442ff85c106fd029e7bb84a103a9025e25485911e150256003815d02c2025427284df03ee276a04ac15d000e006c04a816103e61a7c41d878f2a164a1410e8bfc812b00dc018801b03e624c464e801b03e60e3201bc0070d2e0e9c7bb85ff074e3ddc182815d296200dc4a7806f082901ae25984472b8901668e985c9089a257a018c0070062006c34b815d00b201ac5ef8471012a164493c830521ce471c52240958062001c0358bdf08e21a5c0ae8f772b6a0c1404b406b80b2001c018801b0d2e0574183806b08e202547bb95b5012f019c0218414812b11c4183815d074a164404a81e124f2439cb568a4508a2474a04ac3ad041101ae02c80070062006c03583a5075a0824003801b0c421594046406b800e18842b28031003601ac014808d83c2015a035c223000e3ddc0218697060e1884923801b02ba01ac112803f06fd01ae02c801b2ad6082202cc223000e18842b292470062006c34b815d040a02fc997830500b22f7c2e580b104f20ac40358f77099a0dfa035c5910251016627983172b6d00c600383a70c4e006c34b81b708820c1434b8007003601641d3816f02ba52c40184059874e05bc313815d17be11bc184926307e6010c037894e808752c4a7f401b8016001c45683910aca3134918815d00d630f402c800724621594626815d115a0e44005806b011a210c4068839231a20ec3fb878f0086006c0cc8d8f129a02b4927401b8036159462688ad17be334ca6d862d12be106c0c8810d1131016600392310aca31340ae88ad0722002c03580591b39023602c928d14ea1a6a035c4d912fa58da023c6bd0015010e0ae800724621594626804300b2598c34d883b2cd61f8c2b28c4d115a0e44918804707122b12031d59d0181011e91882d90f1e15946268059248e006c31384791b3a4dac0a78b4f194656a42948bc4808730f41898a8a806f0574182803189e6253a003c06302ba029c34b8043000e0ebc01884d907320252018c15d00c617a4035928d1072463441d87a5102619ec00380a7008601640468037008e23b461286250c9a3f0c39781f300622fca01bc15d00c617a4035928d10721e6441d878f011a00dc29d809702e60cc433d9531113208049da8711038e4e4a035c04300c6001c02c815d0bd259cc34f883b107a01ac6a380d58c364504005406b8f1e381461a94e11431011e02c8c41112e2df2021c08d00c605742f4800700d6010c946883b107221143c7918d0f3203c430d804701aa5752078c15d00c617a40358043251a20ec003808d01e203e408a8331251a20e43cc883b0f1e22749da88991382051c3bb4115913a2dea07cc0f102ba018c2f4806b00864a3441c8799231a20ec3d2878f108a19ec00380a7011a025c31280bb008e03542d481d103e600c45f840d5a76a226489680d481e30574031800b0bd20e54283864680d7088c34b80a700c600dc37b8c708087088c0318007014e02340ae85e9012e002cb39869f107620e441e8799008603c431287b501f202ec2e380bf228212a461a96e303ca322a021c10d2ce6029c0ae80630bd21a7c41d883d2cc6001c34b8307006e025c078804300d60b5c47c40f18016302c8a0889d17710256183911c811b057403185e9014e002c046805919a613644f387e9108651449ff8c12811b018c0ae85e9014e001c04a89f5180e023204ac22300c6025c04a80070d2e029c1838119006e05742f487b501f227d402181c503ca471c4704043844618943da86f7017602fc08d8119036a03e40ae82e50ce21a5407884a312c6010c94791c72a71010e312815d0ed6105493c804281e3088c3e18d15226e16d43074095844605740538063001603c460380970bd21a5c18389f5000e1a6441d87a5012a18943da80f90176422c05f84a92dc641740c581e52972055c4e889ef105e27f204ac5e9180e27d434c883b0f1e001c9e780950a0e1af438e40f1844600dc60385e90dee1ed44fa8007011b1a649e7883b10261e3c04a8395011902566019533172d0236ab0858680c7029c6728c63012a029c34b868101e2018ca7b869d11b220e412087992b9a085418683070bf9018e08a80a7012a018c65c808d17c10456053824c81ef088cab592e881e3088c340815d012a1bdc8c1869d107a002c97d92bf0c32))))) (q (q (q (ReplayFast.packedGroup 6 0x176c043818f0d22149c1d48470810f11ac2ed8305010d11aea4880aa88d31fd4231c33f22f20e1a0c4c1fd000d021e0c4808688c313045d94217899614741988cf6831f085ca48818e87c70f8c2ef845d161d0f8e588845918c10eee1c68c66842f176c1dd8265042d0eee1f7838d88ba03020c4c5db139e128420a919129724d742ed89cf003e12848c8841529720e348c88415297206a40c482472dba05021c6c3a72dc1062620f895703120d82043d1911e0e464404383e3079e3c02193c4f114ba1aca043c0871e150c4e1c683130a320c9a0aec3bb02b90f861f0815c88bf118c0ae43e387c6057222ec5e702b911662f6815c87cf0f9c0ae43dd87ba057222ac4cf02b90f0e1e1815c88a31a2c90840818702020200dc0b50035113e35e8bda889b26b40ae43f387e60572001c50b000501f603e86488487574c1214443a48e130a21dc6bf1e8910d6279857c862f0c5c25144318c6e1a4c341442f8c4a094c47989b321ed10b61b08509001510a60ae83a70f920c146524395872a0572088c11102b908de66a89590f26051c73482371cd5109e10587c328fe52e43af8ebc8837082c66a82ef1c91106602b809c86070b6c16c8302882f17146a241858c5a0612003c0071bd1029600380a4882b001c5274033800e00ca209c007190510460038d648817001c64d43ff800e1ffa1fcc0070fe10fbe0038dec87db001cac043e9800e55ea1f2c00708b90f6e0038dd287b3001c9ef43d1800e338a1e5c00717490f260038cc2878b001c8a243b5800e3f4a1cfc00724790e6600383d08727001c2a8438f800e52721c6c0072afd0e2e00389888713001c4c64387800e36fa1c1c00718fd0dfe0038cec86ef001c6194367800e2eda1b2c0071aa10d8e0038d6c86c3001c5754359800e30421a9c007187d0d3e0038b66869b001c5ee4343800e2e6a19fc0071bc10cf60038c5c866f001c6784335800e37c2199c0071ae10c9e0038dc28627001c6f24311800e367a186c00717250c2e0038cbe8607001c5ff42f5800e2f3216fc00716b10b760038afe859b001c58a42cb800e366a161c11329990afe0038c6a856b001c5f44135863a0d3a01cc6250ae64bf412881350071056601d925102b1006e064801a85572f9c15f8ce885370afc6074299806e4cb41c5813e850318040d34153967200da091c4650c560acc127857d02464b2407c80e502a5048e1d0812284ff31cc59e4023800205741329437022e0de4a13876315a2008c156846c84eb5694a9b829c84d3057497283ca84c30134989418589023ec46ad885d02ae1fdc28a8b20821f06ec0878184849b4cfc9094247804a091a113c8210d8e220c3d887a9280d085635d85030a36213c425864b0fea208a0cec16704a6067409f8613051a15acb64420d80ee1582104cf9b042905de0938291085221dc96f412387520c0a07fc62b04cd020624f83b4808316e42e1803680471bec2ac84e9001e1bec0208db107961a9c98f931908a6539c0148015049a080401189c3029a2d2457883310fba0db405f862501fd010635784e9008209fc98f93190bea048c72880c1068a517c0fe8ebc80831a8c274800f0df609fc98c8453040a4c14011d4e72cd2062a007c23502ba0104113808104fe003c040829b15be4c640148015070e008c347820913e629dc0b088ca804708d414d9319002a00a498f800f01022b7c35785f50b8a0834271400f8102089c14d8041046a057413f800f00464c62007ca1f053614b429580cb01ba02041138235008205742748adf04fe4c7c98c8029004e0054a7382810312003c07fc2ab041233ca007c23509d20a6c11380810082057413f931929ce4c7c0f58adf0d5e17d4728820b001d020614d852b0a5a020407f8a1f1da103fe11a822703d601040ae84e915be05dc357927900be019c52b8ad1115a003e00780fe82ef08d401d822703d60a6c295804102ba13a425e8adf23e249e402f826123c6019c0088015050210040c4817713223aec5374261856a09841f383d91f5242e4134827484c3098414c83e11f4a09a485942b5856a0b0c1ee90fb215e09a47d142c3a20e42f41348fac856b3e9c87f82692169089e11a81eb09d2089c1d742ab8416047c126945f04f2003c2f68ec88537010437d8558849311541004079936e0302020c041046a13a4a7391bf023e152ca9b844b0d1e2154a6f8b4b0ade180c01b4041849208d4347854b053621546588041084203e2020c189008201e42364249846a0a6c124819085372b7c34782350a962154a9b82ab09d20a6c93a96d1056a25647528435018225d411d92431c910ad611a84e9134e08d456f868f0a962154a9b82ab05860ad456b42c3846a13a425e800b0f2a1fa44388a24857725d406042b5a572123a14dc23509d21abc14d42ab8896039423082cc85375b4463c4299a15a09a47d04281850211aa147c13713790a2e74884f71e3509e63a78e8284df18ac0b9426d98ea0572135c62b2089098687e83e121f109367308c051cb509262a580df14be11ca11fc15d0bf6298c1e542278c42537a039d285244607cc03942238446568a061c2230185089611184c8825f088c09742218446339a10ac223118108461118744840b088c1a9420184462c620fbc2230f6907c6111947683db088c0f841eb844632da0f2c22328dd) (ReplayFast.packedGroup 6 0x1dc0ff80910016066c37c852f0626082c05586012181024603b80070c3a0afc060959d0caa0244900801b082201dc003861d01aa0292048c43107dd006e00b84d101b2188c07b86d10d9602a40b1807b0ad6006c33482e1294a024493387290a71024600b854b06e20c6c3b2809e8037005c06c862301ee058c2b586cb0da202a4048801b0242499c9ad82c4824314e492b845725a2185c18e96ea80f701ec2ab40f7866a005c268843102c503661338198818700ac12c8297294d02460058091000d027e0c693c924cd0246191832900ee18741b1882b070d01ee38985388013018c00b80d9001601ec05b818b0eca513c00483ef0cfa024419181c50012018c05d852f06261a5404f811909de03d489a409fa5ea00ac0f883810301024600483ef0d7a005c03180bb05ae19b4683818107220e8c1d080cf000e0f2c2af838f1edd01ee031852f00f5022e1898f0880f7018c0c6818b0eca01ec06f808f00160c4c27983e5141645aa03dc01700c602ec04f881705c6341c0b8812080c7002c0318051002e02441c583cb07b2015404586df0dc25ab44af825927ca01ea045c3150aca022cae083230642095c12c80f70302166c0658f9b011e030a045c2e1011603de1d183ab1a3d022e17082e3062a15942cd808b01ee0c7c10440f782e615940c091ff08ed02460e7819901ee024400b85ff1d3d03de00b817301ee0fc40318b27033a0c8c0bf86df00a905fe35e817e833b05cc19f806302e62c9c35e88510ff6055c95483868333005c268417f92be001c09ac2bf07da4f1207bc17300c62c9c35e82b680f7018c028809104b2095c03d860b0c1a1bcc1a3831903ca04d4200876904be03dc3a392692d0622b42fc962a826b0ff48ff80ca81ef4744094818a8123005c21884d11d1618dc7a7806300a2398a031c17300c63a2c3498f4f0c6e398c00b83cb000e002c03b833f03fe0e749009531057d01de00b82b480c7005c15a8173002e01dc00381b707b20afc0b9800b067e0e74900806280ef0fbc005861d003a140c19f401d8abe1af442582bf048a0e1a00bc017003a34641068077019e17e4a1692e101220c049288f0a802f066410c80f702ca059c0bf813503ee189400b9657247e083a0bfc1990432067407b801d04a60c84aed866f013a05fa0ced385033203dc0058157043206cc3fc885f0c4a0674aca83f10c5a4dec1888cd329b60d4a0d9d20103320b5c07b82192a3e05fe312801702fe158207bc0f704a60c9207bc199043203dc0d9965c81ef066410c8017003a085407b81ef0b9a2aac12180172506243a121c119048d07be555818b021a090a07bc3290166031c7b881991556002c10c801d000e11cc0f78415060e155407b8a97072a3bfa121c01d000e002c1e883db06c60b2c2838f7e842b19bc9d7419980160cd435d801d0332085412993af064a19b4194938d067e0f4431686da842b2aac0ccc33f0a060cd40ab86bb003a06641e882152b2a18b41214215803a06641e8833502ae0ca410a40718a06403403842438daa212a107c28d121d066612986250132066c99487010332090a091c9e9062d040631590890246075c1b68101041d0db65f581a50dfa18ac04c82e1049e049caed8e372cad0d96368830b08260b7641b837e85a31fd48c6856b067e0e1c23183f10c1e3d3c3168fb10669061619f8d192d56061419a42b7a33e118a12fc0c7016e02f445f416384be03fc06783ef000e01141e5816284bf001c1e880c107de011412f41638abe058a102c0072ada0b720b1d56d05690586182837881ef0ddc199874906c902964888332808b011407b89a6808b043402282190dfe06442ac80df1352099c15c84210076027c3fe8013014a1abc87494a513e502960528045821a064437f8045016e03741b68161001e2d220b0c6ff021a064402280dd11490116086818b03220b4402281a90076058c20a404583221bfc15c83a5265e50dc480821903221bfc1af86af0d4e099c02289f31ea2058415b81c70cd60814a06404584160114313809e85a304340c581ad043203dc37f836d25a20b44133853900a25a1a1d2cb3300020c121bcc2550c02082c05590aa85730dbc02a80dd050a042207bc2b9021a03dc0c8942706f2086492442b984ca0c12085cf3f07d63a7207dceaf1d560f8475a40f784ca0e62043d02f028e420200fc01f01ee0e942ed80870d22176c8e98f990192029a07bc49f09362d8a043c6912926520c2b183f708721b2cad5803680b3176c0c780870d22149ca4883cf00b211ac0c7801f01ee15b47148247083e064207bc08701ee176c0c786910b9e175415c80a681ef063c04386910bb619acad586cb0dea0f3c29985cf0baa0ac422582b92655016604380590892176c0c786910a4e2a3c2984059879e021c235818f0d22176c07b83b307ee016207bc46d01f6021c08580f70001042e2ed8087031e1a44293876e81ef128424d841d010e11ac2ed818f0d22007ca228ba1017e0fdc07b80f1021611e40a24079814e01e207dc08708d6176c0c78691003e03ea236c08708d6176c0c78691003e11b407dc0fb00021bf424d83f701e25b8c20e805488f3030406280a7136d11b68c8800b0a663acc74284f71d5903ee2ed8087031e1a44293847116ae2a3c235816b004a03ec2a791910ede48cc3568ea688d7)) (q (ReplayFast.packedGroup 6 0x1e5c03140198006006437f819a800700cc00c825d05960d8c2888017003a0cd435d804700ee0864185833f0586000c1c34047802e03e2019c2cb06c6144400b801d066a1aec04882b48033011c00c842d002e0e7ca669589061602ec00e826f081600cc15e807f25c1011e268801906c20b2c00b8075008e4b7203ac019073e0b2c216801700e901c605d84d080a30cb435d86c70f2e1ea40ec40098c46002200cc0ab059601441c9830300320dfc0de82b4803301441c9830b002e0afc16e83630a225334086801880a30c2c35f8017003a0b2c1bf82bf040e01440038be50269014615f837f003a075c15a86bf044d0066ae3843a800703cc001401780320f64005801900a2005c18583d105960b6c5ef80c3067d005e165847f00320d8c00b8361057e33fc1c240518032014405d830b05960064028841307a2023c05882410116282200cc019000e0b2c1e580ef015e03fc07a80710616005c1b09047057d01c600c8007079602bc07f80f5067e0b2c0778083066a0aa41b08071001502be00c83cb01060cd405d836506c20c2c00382cb01de0aa41b48386813f1864004830a8087092c1318ba280331b1430c856500320b2c1c3847d001602bc2cd8083066a1484021862d116621743fb84f907e210ac212809f0d99010e1c3800b01060cd429085650d8a186430783f1023a0b2c1c380430016020c19a85210d0a1fec430921b0ff21f9436280d1287e1052068c619008a104c1858009073d02be165838700161b141c8836923d61f843fa80af07e253f4065c083066902be362838707220b2c1b491eb0fc24634021800b0c32257c31688b302e60cd2021c0430015027e004809a80870cfc1c3851901ea0b2c2b286c50c3213ac057839125d6166c02185ff05a2201c2a2845b04061adc04f9379077d02be19f83870a3247ac3f082d101a9027e189852f22c500660eb82cb08860d8418580190015020e1c382cb01062c9c20a940b057d020e0f5801c80c7020c15a401d870e018c1cc801d00c610b402894cc80c70d8c031850d003a0144a66810d089e002a031c3630016141c00e86bf00a2472c03182b5003a020e8a380c080c7032c19f401d803a0c2c1b181cf0156018c16782b501820d840fc8277010654d470b4063857a4ae41e2401d80160c2c31280631a320fbc216822b0d7a014400e86c7000e1e5c04f4051801601443ca87e9015e0b2c30c8173067e57a420a405187b20144065c6f703ed014606580af059601441ec83d106c210341da809f1b560c2a065c0ab06160b6c19f80d1015f0d8c1e883d90c3202bc0ab80cb06160b6c0ad836102e60cfc069959f05d1034e1c385190aca0e2c36286190f1a1e543fa880d08c60fc420386150a8a094425e81228197159409f821d07e2172c234878c815f0e1c30c85bb02e60dfc19f94110829013e132804f000211c45d08d2b0dfa1abc1b7404f8002013c05785f502ce1abc13286fd024a042471a96e3077255a4782404f815e059c00086af0dfa1a4462f91c706de0dac156804f093a0ae40ea80cb087a25ec98c80d2819750dc0c6831b0356032c611926e809f000437e86af009e0ae40c8404f8dfa0004357869102ce02bc62f85c50b6e06041b784a90cc6049415c866f017a0a0c13e804f03d90606084923281a72cbc00540af82ce000435786fd015e02cc05b81810942317c58291c723a6198c014923306d6034c15c818d27ca55020c0c0010d5e17d40b38181015e1bf40cc8011048e2e8421380b3028906660c080b3028207dc2134181816e317c68e91d282cf000407ec6af0dfa4d2c1b740f1a8723abc1ef8eaa800b0e841d48ba10c5617d4348805529be4e6435586a9000a1294078802b01fa21dc53081d50082138c999816881e3009404b805701e20acca3640058c56015435486ab0dea2e849cc94df07521a443378489054e00140b3936925aa050c0c041678c564e6415385f502b2066405a80c92612059a0ccc1e10bea18ac0ac84890cde050c1a88181858e0d2c0308efc800b4e6400281e70452450a0bfcb3103be35e20b8d1c700d610920b7caf3214d059e23b816880d701ac23841659e160f8478241219dfe080c78040f9885a0afc1cf95e68177005c05d40f7abce0b3206ccf2f09ee3cda06ac3ef0d120f0c3ae408381060b3c1e28e0b04ed034616580c390e6105205dc37f066a0d8415f8dcb082902ae00d86210011027e2b282992bf21b62047c36100320b2a045c1130829002604782670012055c04582cb0016018c03b833501da0afc19f959d274a3d62048c2bf06ba0302047c37f00ee023c15f833105b231dc076408f80c60cd2045c08b03ea01da045c01b00c602ec005807701161b141f48335074e027c1338009067e06dc15f815702ca146c0f19531011e1e34463842a8117006c031800b0122099c00481650aca02ac1d380d10302110429a8305011502ae04882670822018c004815700160c4c35e86c729ba086a048c00b013e0244052c50706c5027e919801b00c602ec380816f074e2124237859b24c6027c20a8063060e06bc1f980f9058d027e00d923300c602ec380816f10920e9c2cd846f24c619bc5c2830700de0fca048c00b0d7a024408689648123006c03180bb29ca02440c581670aca030a048c011075a21a47cd859a8037066400b801b000e) (q (ReplayFast.packedGroup 6 0x884100931907a603240058075038e59e40a94077800650dc000806d0d4e014401a82650dfa201403b827b08e22a6c95c81a50e9a0d04105849d00f101de0018805000201b499786a700a200d437e823f2c56308c218820080eb042c039807501b23a5a03ac3e7051501ce79b83e71e4101c60a788fa80db000c37e819b00d901be1ea8c5e80db000c031803500a21bf435986670952046c9b7944523e20dac1b791b727c6063493d94c518bd018e00186fd04ca066c23840518006099437e804f00a20a7c23840518006000499786fd0d5e013c01a8c5f07aa0dbc968941d0bf5011e7908f3704063caa01ac003024a188400186fd0336000c01a800100a21a9c02384a109365b8c6ff856b031600dc1fb82e5238e0df4ad2831f0c2d00d6001826516ae00d4001800100a21a9c24d8047029e4cbc1af806d018223ec2c98260806b000c00080510d4e126c023923b265e422c2508265097a18844a2814f00c601c403780971dbe398474095111e723c5c04e80eb152a10cc0d182a31d92117c09e803503a6057419d4071928a018c0378edf1cc23a04a888f391e2e3bbc0758a950866068c151845f058204f43b383c310c901be1f183e11db23c4c1788e7a80c7000c1388e771daa3c4417883e280a3000c023944524764cbc7858f0100b20592023c003009e278a021c19100da0fd201cc76f160500ce0198039164e010c11c838d1b3233a40e1811303720332021c0030bb646f42768039800600cc2ed91f1071a00e434886b30d961164021829d19ca37ac17b8c628087000c00f81dc8073000c8f88def19d236e410b8c668067000c67085db23e2378c6d78c5b05b20cc4098824d04764bc200ec0030d2217d43d78f992d7d001e0038a0d148d001e290800680373c3c788816d1e29005e0b2912880133c046a0933302c9001e28d8a2c8007005c001800700121594903801b0da202ec18491e307260d2c77e401b80360074019833e803b001c0018893003a0e22019c0070006002419a801d0dee0e9c824904313d202345c2806f06e5006e29d80070012000c00d8033112641244f4804680670074199401b8806006a004c00900c5006e00e83348013002c004861907b2006c19a800700060f04099401b800e000c00483d9074e0ad445681f30aca1b1430c86bd070e010c04f8361003622cc316860f07e253f43fc920107320bb200dc85d0e96043c20a4009801202940048387003a006c29083348037120435e884b231a00748d0801b11660cd200dc3f105e6001a004c2b500360024003862700661dfc1c3836100720fbc4ca83c3082a0c140dd907e8073000c1c38481085a001c1d38627002e38ac1e28441059e07cc22682730136090421583f11d16542419a40338d7a002421688348037006c019830b066a10b40038003003a4b9c0f992850f1a0e1c20a87991e8e0afa019c01b066a007418586bd05b6001c00192152686220a00dc01b06163d041c3401b8da2005c0038003085a141c00d82f506ce0c341ff86850a424b9c90d82db03e6248a00dc30b0a0e10b4003800300ea07cc9738362800f00cc00b8071003600e4185800706c6001c1e8806300a2141c005401b80660f2400383d1085a1b1c3db879706c20cd4031800707a200cc1e4884b24e22fe4185400780e6058403b80070e0e00e2003c01b0066005c19b83650036005c1c182db00660cdc66c8007068607fc20a82e70f1a1e64644835880ef006c1854075a50a1e348c682db065a31dc16f868502fa486a039c16100e601d401c8361001630041c3407580e600cc00b841280e700cc00b80bb061500e619a803380720fbc0198039003a17dc06781610c5626540d286f709e6282c8b24063802e0dfa01cc2810039005e01c801d036a005c0d380e90c0100e600580030072272415a80390dfe066c1b18039008a187c28386bd163603da01cc387066a01cc005803900ea0cfc15f8503030632ac031815715560d8203ac03900e6002c189801700ea0cf41a68fb310ba1e3cace834e80eb0c4c1e482b500ea0f9431182bf05a21e34ace80ec80eb140c26084612752464c31683f10c324dc2039c0390615018e1f2833f06160cd41c382bf098218d2023c4f3170900e601c8017015610b41c38185001500e6055842d002e0cd406082b5057e1aec1ae959d0c321e34168800a803314bc8984017802e011c10c862907de17fc1c686d3003200e2023c0170bfe21ac1f7838d0bfe005c91c83d30032011c0198045200e019c796404787de0e342ff803988e20f948b0803387860e1a00cc4290005005e06785f9002e00740da83cb00320fbc003801d036a0f2c32a82be80330fbc003855f04aa082c00183f9040a42e408692cc802f0cd4019842d0d76058c1f780cf0bf20064003855f070e0cfc060851d0e420624a8683630c3226541e190b92252459c0ac80bf002e503c5ae40338d76058c1f780cf0bf20064003800307160cfc060872106c6026401c84348033001c2af825504160f2c70c85812a1a206c21687970156039a00bc0c52449000e06580030066002400c833f164e0b2c00b86bb10a21fa41c3839f12fd00ce18582cb00660d8435f8017209900ce18586bf00322c9c00180170d8e1e5c3d48073003200cc003830b164e005c1f688828067005c001830b00322c9c0eb86bf0d8e) (ReplayFast.packedGroup 6 0xb6444c81f90d0e11f43cb84950cb60e4467f80ef0aba285c9758a4880bf000c0278045000212f40178a25187a02846bd404f80065adc03f80c1005e017c51289e11486013c52481fd146211f4413840f0fd629342b587972b3a4a144e589ef163e10ba02fc07f005e030402f8c3d02260a840278c6280bf000c06080830fd61e5cace802f0dfa017ca708df31789017e060808305b201fc045811305d6017c6da408b8182020c3f58797005e4d7c6c9408380fe00bc593804f0106364c6c780030182000401186af005e11c41ca84590bba0ebc8aa408381060b640608113287e0bac6da4083805e30f4089943f1895013e00186fd009d01fe0178b271a86285c089807f287e353a03fcc31142e00bc6a1811325690036017800c80eb000c36186530ca250f4000405f80061fac3a08001097a04c40a84023800600bc011811f00be0004276804500e33944031d47f2da201a48f18ff31fee02dc00a820307ae3fd202fc023005e047c4d38e5128fe5b4402f8ff300c6080c7fa406f81de119a031c003288a008c00084bd005e047c647405998620a846314023800600bc0008023043213b2011c0030dfa0dac1b782ad0f42000c017802300b20ebc37e836f21d24b441b5924918be2cd48e9405980061bf41b5836f004649240008059152e064202cc003290e000c37e836f25a2008c874806e80a31f6488d4023800600bc01180da809f188402a404780061abc02f96d1008e401c1f39002808f0f74101900e8087000c997802f00021bf454b95e50086529415d403da1d226da011c0030046537a01acd7d005f000c01a8001007a1abc353804709361bf401780c926120abc04185d2805f000c0178001007a00d40278609008e1bf471a96e302861a9c24d84190d5e51fc25080a7018208dc22c8a48805f000c000803d006a013c30480470dfa38d4b7181430d4e126c20c81250d5e018c12e947f094209941aa8051014e27cc1428959018255a466a87f31cc200bc81f40518006000401e8035009e182402386a709361064a3f86af0592020c4f9404f800600d4000803d0d5e1a9c023804f0286051401280c5018e496c98494ae809f000c0278035008e000401e86af0d4e0994060801f800651fc250849b00b24c241be931b001602f40648051000e256422c801f04e9014602880a7137501661fb856b006d013e0018035008e000401e86af0d4e126c13286fd0c86084402780590ba61904038835f258e14c43774071a8fe27ca02cc003000200f4353804718464c22027c04d044500d6001870d006a4b1c0018001008e126c01e86a7006a02e4357947f018a08c402c40358006011c132804f024a2d5c0018001008e00f40928a110326051491d947f0d5e128401a826500e20af407d80c1046e21ac1778149020901c60018047024a28440c98003007a0004023947f0d5e27ca027c003007a0004023947f0d5e1a9c24d886d029e013c02cc9f300a34ddc02b8dc4809f00f40278051057a02fc06086210006011c000803d28fe1abc91d80fb0d4e126c0a7803501461284132820b05de106c03887f2809f000c01e8001008e51fc35786a709360e9c1058059083a02fc02740598006000401a80470936128401e86a70d5e48ec1d3820b00b251fc132814f01f6030417788fb08361fcc15e807182f609b40824059a8fe076c06e804f80e2030201ec00300b2011c092804f13c600f202cc059009f000c027944480b3000c0238075006a099402c94910bf6082c84282ef215501d6001804728fe01d402789e3024901d60018047288a01ce0b2806da4763c02023c0030002011c07e80030016011c02780010d5e00d413280730a5e01b462f91c707aa0f4c063802702d62cba036c003008e013c13286fd00da17ea039c0030002011c02786af04ca1bf4a4485fb18be01b6a468470808f000c01a8265008e00ec03391e32da201a49a5805f24f2004c00880b5016605ac92d84a90cd6166438680c113720bbc0bc806d08b22b92036d0b3217a080c85c4047806a12fc0318c6f238e198c229800b018e011c280807480a3000c1328470808f000c0008265006a031c37e8487001612748c480470a5e4c64b15948d04d1011e0018075238e575c03b80470296001a01ac0030002099437e803500a201b4353932f00e6031c0548a8f040231ba03ccf1d07ba3c9a03bc07707ce0f8478c40779e46080c796407380060004036932f00a200d425e806300e63c8c03b8f39040609c203bc07300c64cbc0288f390006099437e8001006a014403686a7265e50dc03180790336471c84580731e4601dcab48f3312b2101408c811b093a020c04581cd0a5e002c03a8525020e544461540738006018c997908b006a099437e807f1e3a39d40cd838d2ad201cc1dd81311b7101ce001803500020144845806d265e018c03f8f1d1d5239d413286fd0d4e50dc1f08f1900f2066cab481471caa046408d849d011600ac9198077079a14dc0398f770c4a15041a28f7d1d7d022e01482e102a60f4a041c0030dfa02b4a52407f8006000401a805100da4cbc0318077286e1a9c84582650dfa0d541ee83e71cf63c9c8e38079071a01fc0148095294a3b642978f37001601d4083831f1e263ba41788295067101fe98c83d323a6569479b800b0192001c0e3814b093a054a03cd1c70492)))) (q (q (ReplayFast.packedGroup 6 0xbc03640439e0e096c77f402f87be3c1a010cf0102da3bfa00dc5dd0035004e0558552800f4c9c003400b95c2177455c4007805e001c2fd802f001602dc014800707ae02cc0128021002637d402186b700ae01f42cd812908e2003c03d407d800e02dc021802907ae1adc017858f0016015402bc013004200946fa80b7016a02ac05784710c8a01f2021c0b5000e010c01785910295013e03a8096808702dc014800707ae039435b802f0016008400989e30116013c02a80af019d00c61ef8f00805f02fc00580290026008468380b504b203b2005c0cd004a02cc05a809d0282002a00dc13d01d630d2005c0451dfa0b1c0304007800e028c3658042800f02dc01491d300ae00c404780a3016e02cc00d8925010239b40058137008a033401781690a72001c07280df024e051c87a401b8d6e039406f81270d6e037c07280570062023c05a80cd019e006c056810901ba03640fd80b104161b5ca50816d1d7d02c615888d5033d02b6337808f00420094009856d016a082c05680cb056203b2056c5bf110d025e2ed80f080af00c405180b5015a025c02b80430162052404584e2829708c402284e28253189c2fd400982524fda000c0010535001600080088007001400141498002450a078c0f1000504060808002801f003c001414780020a3a09fc001055504f6000827e8127000404941358002068202dc00100b504ce000857e824b000c000839a824706fc001411d8526000a08dc001157504660008c92822f00044de411397d6000a088c001168d043e00083fa821b0004548410b80022a82084c00115d9041e00092a0820b08f400140ff9526000a07eca6d000503ee000933281f31ebc00140f780024f5a07ac00114e103ce000843e81db00041a840eb800231ca074c0010fb9039e7c0800281bb00045ce40db80021d4a030c00100c1036600089f081ab00044d740d380025b22068d1b90005033e000965e819b08d400140cbaa06000a061d4df000502fe4738002817b1ae400140bba37a000a05cd1bb000502c63558002815f1bd400140ab8df6000a054c6a300050296350800281471a4400140a180020d2a04fc00105a502760008348812b00044fb4091800227ea047c5f5000502360008c0e8117000416740878d66000a041c6b5000501fe354800280f313a40014077850a015203ac0010edd017e00095fb000501462c88f908047008c540403d80023362016c1590415006600c932f1e09006600180010032420401686910d6a1bec3b7402d8002420400c912f00a200b402f9123007a047c4da8ff7201a268202fc019225e05b4782947f223500b600196cd0033017c00c80510059017e2768019800601d47fb805109d2006402f912300ee317c01d8f9d210205ec0c8800115320f0c4d24019803201dea3f8f048033000c27480510016006437a91f10f5e030403b8c5f24f205ba03bc0030dea1a445828a670dd61bb41e692fe80330144003801880eb019c782405f800613a4028931f2912296a02cd3fd0f86000c351858902510146782806723c601a47fb801101660504043402d80b201440168ff680b300044de92c480a3000ca7386fb1be606941db8050805b000c00086fb005a43c416781a500b100b600080c10a762be4782803b23c601a47ce9081002200b4059817b1c5e05040cb902e80b3000c37d8df3075e0142019c00100663c2a018c0010062000a027c0291a0e093c1904047800612f4a178110808b000417f40438006000417e403da4764ac201cc039146a1304523403988aa08e46d9403587863702017c81f0005008e6bd8023005e00046698d8f1d6e30f2017c0010006008c6c78d9d19a6070461e80c107622f1401c8d93006a00ba01cc0010006334c1d88bc505b207f43c8803586520caca7781cb1945008e001800f1b3a00040118cd2805f00040018cd307622f1431482d906b61e443d981f30f3a5b2c2288d98804728946e58c3c801b00044d380388003017c001800d0dfa37cc0018023000212f401e802f05b2465c67f80ef1acd00be0178035134e0164060403dad6e000a011c003005e00d44d3800d0182008c57282a117422ae2011c0030182008c01a802f134e003408f80010d5e18a42ce8e6108ba1824574400d800600d40608001097a00bc4d3800d00be00f453c81f9092a11f4567403d8006030400084bd232e1e2c16c81f9170d00360018001005e00d4011800d134e010c08f86af008e00f4730923905f60f741e98e568087000c1c8800d0182000401186af005e07cc0fc875b178a33fc5da400d81820cbc006820b005e00d408f8043134e0f9c72496d11fc1010e0018023041600bc01a811f00021abc70c8fe5008a517c1438990801b082c006804328fe00f2021c02f006a047c4d38fde807b00bc01a811f061d00360018035000212f439c800d208e12da01ac003009e030403a805f265e422c10c86fd006a4e74105803d01de318c5f081551b6900f60018023009e086400086af0dfa00d49ce820b022e03049978f231d7e116429f40358006013c060805f00464cbc00086af0432099c022802f0dfa010c03f8cff1caa3c8ca738035030e2daca528077007a01e203fc003009e01d40228001097a353c0508c3080eb000c027804500be01d410c800100461abc00780c1097a27844e58a511462) (q (ReplayFast.packedGroup 6 0x2d405b823107aa007c250802118be011c07d80d51a8a3504024858b015206c200fc0090026007405a8231011202dc1ea80b3000e52e4060800d153e00142fd8397074e17cc9dc8e5118be026c8c48138803b004c0038009003a52e400f80fd04663d441178efd03d20c84030401f803a00347a683d3018200ac00285fb074e17cc62f809b06f611da00ec003087a128400f83d318be011c23b844b0061004e00480070146004c00e800b004600b4a5c88470042042c6a280d51d4d00b6001801d01460034015820b083218ac335849b02e2032c6c58c5e805703040018d451c9e022c03f81a48047000c00580b7004252e4060800d1e9a474c0028023093610646a280fb009d008e05b8003001a3d348e98075008d00860058003087a128442391d318be011c07d8d4501a9002e01d806700d251fc8f196d10166004400c816b12ae002c5a9819a80272acc0038009003e004c060401f80062ea4250925b016a0324331847718bd004e15880072972003400985bf0b724fba009c009000e52e4006800f0562028c04386cb002603ec0bf801584161d7c08b909a8027028c04386cb0012001ca5c800d001e004c0b88c5e8027028c04386cb0012017c15880070006126c00f81d1025d003e2b1808f1b5900362389569003100260068007800614ec055800f00f2001c08f800901f2004c7db8053002a03044f080211fba07f404a8a2f144204b45254021a4f2394200ac00300f2001c08f800900263edc05583270bb603e400780150042008c0158ff301de318a015c00300f202ac1d78f911fba069439c4021826200f419880c11b6e35fc556806e802b004c0018079000e047c0078ff10056033c0344013800601e400389a680130024007801314d60f5407b8efc8027000c03c8007002605343dc8009002a00ac60b910d00422f8a015c00300f2001c0324015800601e40038013029a1ee400a80890043087c13c4015807608cc9bc8dfd032a0a244c84013800601e4003811f00c6000c03c8007023e3942004c00300f2001c08f800f00e2270c0a6833101d1001e997800300f202ac06080090186001c00a83270026064c0868d40802b030c0018079015616340cd83ae800f030400a801918be001c00780ab0ab2062c22981ad0a71005606180c1000601e4007854b021a00540108efd01ee00ac067805d1afa20b492e8d448057003c07b80c30322037c6fc4015a34a111c00a94e702ea0642010c003008e39c47848ef11e020d5c25a803c8013000c03c800f0012152c01080f300c252e47848e7129ce12d48d28f008043003c0508efc8013003c05080c1000601e400c80070012004c0288021024a3bf41d780f300c24f740498ebd026204ea010c00f014248ec78081351df9004e001807901560c9c03940098032000c03c80ab02420024193931f0ab100260018019024202ac054822126321562003c00300f202aca73800702420f4c8e980a3064e171406480b7013e16dc0048d44800f000c03c8d7d01562a5c3e180590096089407c822f14d1000e00980070005004e010808a800f0084045801301fe5b647388f07000e00ac258802c800f001c00980ff2db20b1c010808b005e1ccc08b90ee80270084045802f002600ac01683c3027e0302016c021023500ae02690f280270084003808b005e1ccc009811b21dd004e003802f0e66449c0be802c800f008400380a30106022c035400781820084003808b0005001e00c802100ae004c931943524724ddc01f80070055004e010808b002643cc6c0811b027e0724036401380320f7c12d8035222e4c7c0094035803251fc02b40318f9604ca010c02f004200c400180ab017a020c2fd86650c520dd2018c03524a24d9404180b90cca057c2fd4021805e0084055807b017a0082017c0a3010602ac040810b01f600d400c802f00864c240184035821601f2016c039006a00b405580bd0106028c03d808a807300d404b8039003204340614039807200d412d83df00ae03849b291b5297a445a04bc0d11bc613040688dc0807303440518083015600e201ac0350103028c041806b8156000a026c3df02da006487691911de100d60688def006a02f40014035809a01ac06480d1045e00a404083d7006a43ba040c86f0466034408c8d7900f737cc2fd406b846201360608089043e03446364003800651fc001802d009a11c400c83df04b600ec88b91c70812353c2608d62809b000c01d802d01a251fc03d804d07be01ac8d6801880f7471c17c406b80760f7c0b68019223e43b407184ad08ee046c222936c809b000ca3f802d222e096cb6880188007000c010c02100ae0062010c02d0e6611c45028021074e063c2fd8f0a800700b406880a3020a02ec04186cb018201ec00c8a8f08e201ac8d480210006013203dc0bb020a010c0188003082d013620f82911e023c2477884ad0235000e1a2804d0766000c105402d80f60204016400380063e42016c0a301061b2c0828f0721e600ec01690a905221e14087408180f6028c041810b01f60064017807d81c2494401d8110805f00bc532804280f7034403d852f226901ee06883c7071a44dc03d80c101a21f5c8a680d31e0e498c6c0407b8a2e01ec89285ad00fa3d446d4407d81a200d203dc51701a207241ea80f71b5203043ea8c6c80db0f0c89240578086) (ReplayFast.packedGroup 4 0x55a40058033297239c47538a9700a6065c06b8c5f1dfe17142de80891e1a10dc15282d50e324d8c03b8e38801f003400c8007000a002400780132ad239c462d81311b5d004e315809902ed003600380050002028c004847101f62a3c1de96d1001a003c315809908ca2aac70381012cf21062007c20b1efa3af2006c08f023a23546a040058012001c0028471001a00642ee8d4f002630c2002c0090006001c0008017018213b4007801504d618ac04c9233003612cc03f80048037000400b80c1000e002400184ed001e005431582b100360acc0ef8b1c802b022c1058015065e070c832401b8562000c0038009000213b400780a301f60ef4b689329014e294c00a4017811a002401e8091002704c4042400b800601fc99780328003002c003800108e20064009808901fa3d440c98efd003603d2000c1130182002c00380030002066c0c9807f1c9e00146a0856702160f5a000c009000e002c00180a1000208cc43f823110de08bc99480b501923bf4014847707ae036c06c8c5f08ba0654211801700fe0152000c0030002069404c81d70c5601fc7278005068a4c1a000c0890142000c25e808b1dfa11d406d80d9043e00040914013802603046b5821f1861004e2ee812b0181002e033803b03220026003800b0026000c0048007003a))) (q (ReplayFast.packedGroup 2 0x39c004805b014a49d40638103000a08b43228115000d002600081430206009c0128145018e031493a80e70352001404380a3045a19141eb8323000f168406d8efc800b214c000c0c1000e00140008009265e003407c800b14850036006800700020024001800f0116004c10992c88027022c12e80190006) (q (ReplayFast.packedGroup 1 0x40a28143000e000c000960b020602a401b8005020e2d5427140078002050c08180032c16002405280370ad600040a18027002200940a280c50006) (ReplayFast.packedGroup 0 0x8a0004b058145028603140128103000e000c020822c8007)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34584 : (runProg 6 (evenMask 217) (s34584,get4 s34584 0) p34584).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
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
  have Z88 := (m.sepC 2 (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z559 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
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
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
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
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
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
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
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
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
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
  have Z2567 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2676 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2682 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2746 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2749 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2755 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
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
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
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
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
  have Z2944 := (m.upC 56 0 [60, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2949 := (m.upC 56 1 [57, 58] (by decide))
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
  have Z2952 := (m.upC 56 1 [57, 40] (by decide))
  have Z2953 := (m.upC 56 1 [57, 24] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3103 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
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
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3923 := (m.poolC true [31] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4007 := (m.poolC true [11, 37] [4] 0 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4019 := (m.poolC true [11, 44] [4] 0 0 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4032 := (m.poolC true [11, 50] [4] 0 1 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4078 := (m.poolC true [13, 37] [2] 1 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4143 := (m.poolC true [19, 35] [4] 0 0 (by decide))
  have Z4147 := (m.poolC true [19, 37] [4] 0 0 (by decide))
  have Z4151 := (m.poolC true [19, 41] [4] 0 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4159 := (m.poolC true [19, 44] [4] 0 0 (by decide))
  have Z4163 := (m.poolC true [19, 47] [4] 0 0 (by decide))
  have Z4167 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4177 := (m.poolC true [19, 55] [2] 0 0 (by decide))
  have Z4178 := (m.poolC true [19, 55] [2] 1 0 (by decide))
  have Z4179 := (m.poolC true [19, 55] [4] 0 0 (by decide))
  have Z4180 := (m.poolC true [19, 55] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4186 := (m.poolC true [19, 62] [2] 1 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4210 := (m.poolC true [21, 37] [2] 1 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4221 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4326 := (m.poolC true [26, 37] [2] 1 0 (by decide))
  have Z4327 := (m.poolC true [26, 37] [4] 0 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4335 := (m.poolC true [26, 42] [4] 0 0 (by decide))
  have Z4336 := (m.poolC true [26, 42] [4] 0 1 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [4] 0 1 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4480 := (m.poolC true [35, 42] [4] 0 1 (by decide))
  have Z4483 := (m.poolC true [35, 44] [4] 0 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4501 := (m.poolC true [35, 55] [2] 0 0 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4503 := (m.poolC true [35, 55] [4] 0 0 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4526 := (m.poolC true [37, 47] [2] 1 0 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4536 := (m.poolC true [37, 50] [4] 0 1 (by decide))
  have Z4542 := (m.poolC true [37, 55] [2] 1 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4577 := (m.poolC true [41, 55] [2] 0 0 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4591 := (m.poolC true [42, 44] [4] 0 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [4] 0 1 (by decide))
  have Z4604 := (m.poolC true [42, 50] [4] 0 1 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4626 := (m.poolC true [44, 49] [2] 1 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4681 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [60] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6059 := (m.poolC false [5, 23] [60] 0 0 (by decide))
  have Z6083 := (m.poolC false [5, 39] [60] 0 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6215 := (m.poolC false [10, 39] [60] 0 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [57] 1 0 (by decide))
  have Z6359 := (m.poolC false [17, 23] [60] 0 0 (by decide))
  have Z6395 := (m.poolC false [17, 51] [60] 0 0 (by decide))
  have Z6551 := (m.poolC false [27, 39] [60] 0 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6563 := (m.poolC false [27, 51] [60] 0 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6675 := (m.poolC false [39, 43] [60] 0 0 (by decide))
  have Z6683 := (m.poolC false [39, 51] [60] 0 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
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
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h4 h26 h28 h30 h56 h64 h76 h80 h84 h90 h91 h94 h100 h107 h109 h110 h117 h120
  have u4 := negOk (f:=f) (i:=4) (fun eq => h4 ((cell (p:=z) (x:=3) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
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
  have u58 := (R u62 (R u57 (R u26 Z2972 26) 57) 62)
  have u125 := (R u126 (R u121 (R u117 Z3155 117) 121) 126)
  have good : Claims4 f s34584 := ⟨⟨⟨⟨⟨⟨(R u1 Z12 1),Z3753,Z7148,(R u1 Z12 1)⟩,⟨(R u26 Z884 26),(R (R Z4839 u76 76) u100 100),(R u26 Z884 26),(R u26 Z884 26)⟩,⟨(R Z1919 u109 109),(R (R Z5431 u91 91) u100 100),(R Z1919 u109 109),(R Z1919 u109 109)⟩,⟨(R (R (R Z2718 u84 84) u100 100) u120 120),(R Z6010 u4 4),(R (R (R Z2718 u84 84) u100 100) u120 120),(R (R (R Z2718 u84 84) u100 100) u120 120)⟩⟩,⟨⟨Z263,(R (R Z4019 u76 76) u109 109),(R (R Z7448 u28 28) u80 80),Z263⟩,⟨Z1114,(R Z4956 u91 91),Z1114,Z1114⟩,⟨(R u57 Z2095 57),(R Z5522 u100 100),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u57 Z3022 57),(R Z6762 u4 4),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4346 u91 91),Z7714,(R u65 Z424 65)⟩,⟨(R (R (R Z1442 u84 84) u90 90) u91 91),(R Z5072 u84 84),(R (R (R Z1442 u84 84) u90 90) u91 91),(R (R (R Z1442 u84 84) u90 90) u91 91)⟩,⟨Z2321,(R Z5661 u100 100),Z2321,Z2321⟩,⟨(R Z3315 u120 120),(R (R Z6841 u4 4) u28 28),(R Z3315 u120 120),(R Z3315 u120 120)⟩⟩,⟨⟨(R Z675 u30 30),(R (R Z4699 u56 56) u120 120),(R Z675 u30 30),(R Z675 u30 30)⟩,⟨(R u65 Z1694 65),(R (R Z5214 u91 91) u109 109),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R Z2582 u58 58),(R Z5761 u109 109),(R Z2582 u58 58),(R Z2582 u58 58)⟩,⟨Z3533,(R Z6941 u80 80),Z3533,Z3533⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3795,Z7220,(R u65 Z29 65)⟩,⟨Z932,(R Z4862 u76 76),Z932,Z932⟩,⟨Z1966,(R (R (R (R Z5451 u56 56) u91 91) u100 100) u120 120),Z1966,Z1966⟩,⟨(R u126 (R u117 Z2803 117) 126),Z6622,(R u126 (R u117 Z2803 117) 126),(R u126 (R u117 Z2803 117) 126)⟩⟩,⟨⟨Z297,Z4099,Z7520,Z297⟩,⟨(R u7 Z1145 7),(R Z4991 u100 100),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2177,Z5545,Z2177,Z2177⟩,⟨Z3103,(R (R Z6779 u4 4) u80 80),Z3103,Z3103⟩⟩,⟨⟨(R (R Z490 u76 76) u90 90),(R (R Z4459 u56 56) u120 120),(R Z7746 u28 28),(R (R Z490 u76 76) u90 90)⟩,⟨(R (R Z1495 u94 94) u125 125),(R Z5109 u84 84),(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,⟨Z2413,(R (R (R (R Z5684 u56 56) u100 100) u109 109) u120 120),Z2413,Z2413⟩,⟨Z3380,(R Z6860 u4 4),Z3380,Z3380⟩⟩,⟨⟨(R u7 Z720 7),(R Z4744 u76 76),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1743,(R Z5248 u100 100),Z1743,Z1743⟩,⟨Z2619,(R (R Z5789 u107 107) u109 109),Z2619,Z2619⟩,⟨Z3579,Z7009,Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3862,Z7287,(R u65 Z65 65)⟩,⟨Z1023,(R Z4884 u76 76),Z1023,Z1023⟩,⟨(R u7 Z1996 7),(R Z5472 u91 91),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z2868,(R Z6729 u4 4),Z2868,Z2868⟩⟩,⟨⟨(R u71 Z328 71),(R (R (R Z4179 u56 56) u84 84) u120 120),Z7564,(R u71 Z328 71)⟩,⟨Z1203,Z5015,Z1203,Z1203⟩,⟨Z2244,(R (R Z5585 u56 56) u120 120),Z2244,Z2244⟩,⟨(R u62 Z3181 62),(R Z6799 u4 4),(R u62 Z3181 62),(R u62 Z3181 62)⟩⟩,⟨⟨(R (R Z541 u76 76) u107 107),Z4531,Z7778,(R (R Z541 u76 76) u107 107)⟩,⟨Z1588,(R (R (R Z5145 u56 56) u84 84) u120 120),Z1588,Z1588⟩,⟨Z2463,Z5712,Z2463,Z2463⟩,⟨Z3439,Z6884,Z3439,Z3439⟩⟩,⟨⟨Z774,(R Z4773 u76 76),Z774,Z774⟩,⟨Z1771,Z5271,Z1771,Z1771⟩,⟨Z2647,(R (R (R Z5815 u56 56) u107 107) u120 120),Z2647,Z2647⟩,⟨Z3644,Z7054,Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),Z3885,(R Z7398 u80 80),(R (R Z188 u76 76) u84 84)⟩,⟨Z1079,(R (R Z4913 u84 84) u109 109),Z1079,Z1079⟩,⟨Z2045,(R Z5494 u91 91),Z2045,Z2045⟩,⟨(R u121 Z2952 121),(R Z6746 u4 4),(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u71 Z366 71),(R Z4316 u91 91),Z7627,(R u71 Z366 71)⟩,⟨(R u121 Z1279 121),(R (R Z5039 u56 56) u120 120),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2260,(R (R Z5635 u56 56) u120 120),Z2260,Z2260⟩,⟨Z3247,(R Z6817 u4 4),Z3247,Z3247⟩⟩,⟨⟨Z623,(R Z4614 u107 107),Z7825,Z623⟩,⟨Z1639,(R (R Z5171 u84 84) u109 109),Z1639,Z1639⟩,⟨(R u57 Z2516 57),Z5733,(R u57 Z2516 57),(R u57 Z2516 57)⟩,⟨Z3498,Z6900,Z3498,Z3498⟩⟩,⟨⟨(R u65 Z843 65),(R (R (R (R Z4810 u56 56) u76 76) u91 91) u120 120),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1824,(R (R Z5300 u56 56) u120 120),Z1824,Z1824⟩,⟨Z2670,(R (R Z5850 u56 56) u120 120),Z2670,Z2670⟩,⟨Z3707,Z7090,Z3707,Z3707⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3759,Z7158,(R u1 Z17 1)⟩,⟨(R (R Z911 u84 84) u90 90),(R (R (R (R Z4846 u56 56) u76 76) u100 100) u120 120),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z1928,(R Z5436 u91 91),Z1928,Z1928⟩,⟨(R u117 Z2758 117),Z6031,(R u117 Z2758 117),(R u117 Z2758 117)⟩⟩,⟨⟨Z270,(R (R (R Z4038 u56 56) u76 76) u120 120),(R Z7463 u80 80),Z270⟩,⟨(R Z1123 u94 94),(R Z4960 u91 91),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R u121 Z2119 121),(R Z5526 u100 100),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u57 Z3032 57),(R Z6766 u4 4),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u65 Z431 65),(R (R (R Z4359 u56 56) u91 91) u120 120),Z7727,(R u65 Z431 65)⟩,⟨(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R Z5092 u84 84) u91 91),(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90)⟩,⟨(R u62 Z2358 62),(R Z5667 u100 100),(R u62 Z2358 62),(R u62 Z2358 62)⟩,⟨Z3323,(R (R Z6845 u4 4) u28 28),Z3323,Z3323⟩⟩,⟨⟨(R (R Z700 u80 80) u110 110),(R (R Z4724 u56 56) u120 120),(R (R Z700 u80 80) u110 110),(R (R Z700 u80 80) u110 110)⟩,⟨(R u65 Z1701 65),(R Z5221 u91 91),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2589,(R Z5767 u109 109),Z2589,Z2589⟩,⟨Z3550,(R Z6961 u28 28),Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3823,Z7241,(R u65 Z33 65)⟩,⟨Z956,(R Z4867 u76 76),Z956,Z956⟩,⟨(R Z1974 u110 110),(R (R Z5456 u91 91) u109 109),(R Z1974 u110 110),(R Z1974 u110 110)⟩,⟨(R u126 Z2816 126),Z6702,(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R u7 Z309 7),(R (R Z4131 u84 84) u91 91),(R Z7527 u28 28),(R u7 Z309 7)⟩,⟨(R u71 Z1158 71),(R Z4996 u100 100),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R Z2187 u110 110),(R Z5553 u107 107),(R Z2187 u110 110),(R Z2187 u110 110)⟩,⟨Z3114,(R (R Z6785 u4 4) u80 80),Z3114,Z3114⟩⟩,⟨⟨Z496,(R Z4486 u100 100),(R Z7752 u28 28),Z496⟩,⟨Z1553,(R (R (R Z5124 u56 56) u84 84) u120 120),Z1553,Z1553⟩,⟨Z2427,(R (R (R Z5690 u56 56) u100 100) u120 120),Z2427,Z2427⟩,⟨Z3386,(R Z6865 u4 4),Z3386,Z3386⟩⟩,⟨⟨(R u71 Z742 71),(R Z4749 u76 76),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1756,(R Z5256 u100 100),Z1756,Z1756⟩,⟨Z2629,(R (R Z5794 u107 107) u109 109),Z2629,Z2629⟩,⟨Z3596,Z7020,Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3868,(R (R Z7297 u28 28) u80 80),(R u65 Z69 65)⟩,⟨(R Z1047 u53 53),(R (R (R Z4891 u56 56) u76 76) u120 120),(R Z1047 u53 53),(R Z1047 u53 53)⟩,⟨(R u71 Z2012 71),(R (R Z5476 u91 91) u107 107),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u57 Z2939 57),(R Z6734 u4 4),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u71 Z332 71),(R Z4195 u91 91),(R Z7590 u28 28),(R u71 Z332 71)⟩,⟨Z1210,(R (R Z5021 u107 107) u109 109),Z1210,Z1210⟩,⟨Z2248,(R Z5597 u100 100),Z2248,Z2248⟩,⟨(R u126 Z3200 126),(R Z6804 u4 4),(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨Z550,(R Z4559 u109 109),Z7798,Z550⟩,⟨(R Z1600 u91 91),(R Z5150 u84 84),(R Z1600 u91 91),(R Z1600 u91 91)⟩,⟨(R Z2480 u64 64),(R (R Z5717 u107 107) u109 109),(R Z2480 u64 64),(R Z2480 u64 64)⟩,⟨Z3451,Z6888,Z3451,Z3451⟩⟩,⟨⟨Z781,(R Z4777 u76 76),Z781,Z781⟩,⟨Z1790,(R Z5278 u107 107),Z1790,Z1790⟩,⟨Z2656,(R (R (R Z5820 u56 56) u109 109) u120 120),Z2656,Z2656⟩,⟨Z3651,Z7061,Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R (R (R Z192 u76 76) u84 84) u100 100),Z3923,(R Z7409 u80 80),(R (R (R Z192 u76 76) u84 84) u100 100)⟩,⟨Z1088,(R Z4920 u84 84),Z1088,Z1088⟩,⟨(R Z2054 u56 56),(R Z5502 u91 91),(R Z2054 u56 56),(R Z2054 u56 56)⟩,⟨(R u121 Z2957 121),(R Z6750 u4 4),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z387,(R Z4327 u91 91),(R Z7649 u28 28),Z387⟩,⟨(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58),(R (R Z5048 u56 56) u120 120),(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58)⟩,⟨Z2280,(R (R Z5644 u56 56) u120 120),Z2280,Z2280⟩,⟨Z3257,(R Z6824 u4 4),Z3257,Z3257⟩⟩,⟨⟨Z646,(R (R (R Z4639 u56 56) u109 109) u120 120),Z7838,Z646⟩,⟨(R Z1654 u94 94),(R (R (R Z5180 u56 56) u84 84) u120 120),(R Z1654 u94 94),(R Z1654 u94 94)⟩,⟨(R u121 Z2542 121),Z5742,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3506,Z6919,Z3506,Z3506⟩⟩,⟨⟨(R u65 Z851 65),(R (R Z4817 u76 76) u107 107),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1832,(R (R Z5310 u56 56) u120 120),Z1832,Z1832⟩,⟨Z2680,(R (R Z5860 u56 56) u120 120),Z2680,Z2680⟩,⟨Z3713,Z7100,Z3713,Z3713⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3775,Z7167,(R u65 Z21 65)⟩,⟨(R Z915 u90 90),(R (R Z4850 u76 76) u107 107),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨Z1940,(R Z5441 u91 91),Z1940,Z1940⟩,⟨(R (R u117 Z2767 117) u125 125),(R Z6194 u28 28),(R (R u117 Z2767 117) u125 125),(R (R u117 Z2767 117) u125 125)⟩⟩,⟨⟨Z289,Z4067,(R Z7483 u80 80),Z289⟩,⟨(R Z1128 u94 94),Z4973,(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R Z2157 u58 58),(R Z5531 u100 100),(R Z2157 u58 58),(R Z2157 u58 58)⟩,⟨(R u121 Z3046 121),(R Z6771 u4 4),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z453,(R Z4388 u107 107),(R Z7737 u28 28),Z453⟩,⟨Z1464,(R (R Z5097 u84 84) u91 91),Z1464,Z1464⟩,⟨(R u62 Z2365 62),(R (R (R Z5672 u100 100) u107 107) u109 109),(R u62 Z2365 62),(R u62 Z2365 62)⟩,⟨Z3333,(R Z6849 u4 4),Z3333,Z3333⟩⟩,⟨⟨(R (R (R Z704 u80 80) u94 94) u110 110),(R Z4734 u76 76),(R (R (R Z704 u80 80) u94 94) u110 110),(R (R (R Z704 u80 80) u94 94) u110 110)⟩,⟨Z1712,(R (R Z5232 u56 56) u120 120),Z1712,Z1712⟩,⟨Z2602,Z5772,Z2602,Z2602⟩,⟨Z3566,Z6978,Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3833,(R Z7255 u28 28),(R u1 Z41 1)⟩,⟨(R (R Z968 u84 84) u91 91),(R (R (R (R Z4873 u56 56) u76 76) u107 107) u120 120),(R (R Z968 u84 84) u91 91),(R (R Z968 u84 84) u91 91)⟩,⟨(R u7 Z1981 7),(R (R (R Z5461 u56 56) u91 91) u120 120),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R (R Z2848 u53 53) u56 56),(R Z6717 u4 4),(R (R Z2848 u53 53) u56 56),(R (R Z2848 u53 53) u56 56)⟩⟩,⟨⟨(R u71 Z319 71),(R Z4151 u84 84),Z7542,(R u71 Z319 71)⟩,⟨(R u71 Z1167 71),(R Z5004 u109 109),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2198,(R Z5565 u109 109),Z2198,Z2198⟩,⟨Z3118,(R (R Z6789 u4 4) u80 80),Z3118,Z3118⟩⟩,⟨⟨Z503,(R (R (R Z4502 u56 56) u100 100) u120 120),(R Z7760 u28 28),Z503⟩,⟨Z1560,(R (R (R Z5129 u84 84) u100 100) u107 107),Z1560,Z1560⟩,⟨(R (R Z2449 u107 107) u109 109),(R Z5696 u100 100),(R (R Z2449 u107 107) u109 109),(R (R Z2449 u107 107) u109 109)⟩,⟨Z3413,(R Z6871 u4 4),Z3413,Z3413⟩⟩,⟨⟨(R u71 Z749 71),(R (R (R Z4756 u76 76) u84 84) u100 100),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R Z1760 u100 100),Z5261,(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨Z2634,(R Z5800 u107 107),Z2634,Z2634⟩,⟨Z3615,Z7037,Z3615,Z3615⟩⟩⟩,⟨⟨⟨Z88,Z3876,(R Z7322 u28 28),Z88⟩,⟨(R u117 Z1056 117),(R (R (R Z4902 u56 56) u76 76) u120 120),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u71 Z2019 71),(R (R Z5481 u91 91) u109 109),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u57 Z2943 57),(R (R Z6738 u4 4) u28 28),(R u57 Z2943 57),(R u57 Z2943 57)⟩⟩,⟨⟨(R u7 Z337 7),(R Z4221 u109 109),(R Z7594 u28 28),(R u7 Z337 7)⟩,⟨(R (R Z1231 u84 84) u120 120),(R Z5027 u107 107),(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,⟨Z2252,(R Z5608 u107 107),Z2252,Z2252⟩,⟨Z3211,(R Z6809 u4 4),Z3211,Z3211⟩⟩,⟨⟨(R (R Z570 u4 4) u28 28),(R (R Z4579 u56 56) u120 120),Z7808,(R (R Z570 u4 4) u28 28)⟩,⟨(R Z1604 u91 91),(R Z5155 u84 84),(R Z1604 u91 91),(R Z1604 u91 91)⟩,⟨Z2497,(R Z5723 u107 107),Z2497,Z2497⟩,⟨Z3458,Z6892,Z3458,Z3458⟩⟩,⟨⟨Z811,(R (R Z4800 u76 76) u91 91),Z811,Z811⟩,⟨(R Z1814 u100 100),(R Z5285 u109 109),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨Z2661,(R (R (R Z5829 u56 56) u109 109) u120 120),Z2661,Z2661⟩,⟨Z3670,(R (R Z7072 u28 28) u80 80),Z3670,Z3670⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z3992 u76 76) u91 91),(R Z7419 u80 80),(R u7 (R u1 Z205 1) 7)⟩,⟨(R Z1097 u30 30),Z4927,(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨(R (R Z2077 u100 100) u120 120),(R Z5509 u100 100),(R (R Z2077 u100 100) u120 120),(R (R Z2077 u100 100) u120 120)⟩,⟨(R (R u121 Z2964 121) u125 125),(R (R Z6754 u4 4) u28 28),(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩⟩,⟨⟨(R u1 Z396 1),(R (R Z4335 u91 91) u107 107),(R Z7692 u28 28),(R u1 Z396 1)⟩,⟨Z1358,(R Z5059 u84 84),Z1358,Z1358⟩,⟨(R (R (R Z2292 u76 76) u100 100) u107 107),Z5652,(R (R (R Z2292 u76 76) u100 100) u107 107),(R (R (R Z2292 u76 76) u100 100) u107 107)⟩,⟨(R Z3261 u125 125),(R (R Z6829 u4 4) u28 28),(R Z3261 u125 125),(R Z3261 u125 125)⟩⟩,⟨⟨(R Z651 u109 109),(R (R Z4663 u56 56) u120 120),Z7851,(R Z651 u109 109)⟩,⟨Z1659,(R (R (R Z5190 u56 56) u84 84) u120 120),Z1659,Z1659⟩,⟨(R u121 (R u117 Z2550 117) 121),Z5752,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3519,Z6925,Z3519,Z3519⟩⟩,⟨⟨Z859,(R Z4825 u76 76),Z859,Z859⟩,⟨Z1871,(R Z5420 u91 91),Z1871,Z1871⟩,⟨(R Z2689 u56 56),(R (R Z5872 u56 56) u120 120),(R Z2689 u56 56),(R Z2689 u56 56)⟩,⟨Z3722,(R Z7128 u28 28),Z3722,Z3722⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3782,(R Z7205 u28 28),(R u65 Z25 65)⟩,⟨Z921,(R Z4858 u76 76),Z921,Z921⟩,⟨Z1956,(R (R (R Z5445 u91 91) u100 100) u107 107),Z1956,Z1956⟩,⟨Z2772,Z6395,Z2772,Z2772⟩⟩,⟨⟨Z293,Z4084,Z7508,Z293⟩,⟨(R u7 Z1137 7),(R Z4982 u107 107),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R Z2162 u58 58),Z5537,(R Z2162 u58 58),(R Z2162 u58 58)⟩,⟨(R (R Z3092 u58 58) u64 64),(R Z6775 u4 4),(R (R Z3092 u58 58) u64 64),(R (R Z3092 u58 58) u64 64)⟩⟩,⟨⟨Z473,(R (R Z4412 u56 56) u120 120),(R Z7742 u28 28),Z473⟩,⟨Z1484,(R Z5102 u84 84),Z1484,Z1484⟩,⟨Z2402,(R (R Z5678 u100 100) u107 107),Z2402,Z2402⟩,⟨Z3372,(R Z6856 u4 4),Z3372,Z3372⟩⟩,⟨⟨(R u7 Z713 7),(R Z4740 u76 76),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1726,(R (R Z5244 u56 56) u120 120),Z1726,Z1726⟩,⟨Z2610,(R (R Z5780 u56 56) u120 120),Z2610,Z2610⟩,⟨Z3572,(R Z6993 u28 28),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3858,Z7268,(R u1 Z45 1)⟩,⟨Z977,(R (R Z4877 u76 76) u109 109),Z977,Z977⟩,⟨(R u7 Z1990 7),(R Z5467 u91 91),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u117 Z2863 117),(R (R Z6721 u4 4) u28 28),(R u117 Z2863 117),(R u117 Z2863 117)⟩⟩,⟨⟨(R u71 Z324 71),(R Z4167 u84 84),Z7550,(R u71 Z324 71)⟩,⟨(R u71 Z1174 71),(R (R Z5009 u56 56) u120 120),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2210,(R (R Z5574 u56 56) u120 120),Z2210,Z2210⟩,⟨Z3123,(R Z6794 u4 4),Z3123,Z3123⟩⟩,⟨⟨Z515,(R Z4518 u107 107),(R Z7765 u28 28),Z515⟩,⟨Z1578,(R Z5138 u84 84),Z1578,Z1578⟩,⟨(R (R Z2453 u107 107) u109 109),(R (R (R Z5706 u56 56) u100 100) u120 120),(R (R Z2453 u107 107) u109 109),(R (R Z2453 u107 107) u109 109)⟩,⟨Z3427,(R Z6876 u4 4),Z3427,Z3427⟩⟩,⟨⟨Z768,(R (R (R (R Z4765 u56 56) u76 76) u84 84) u120 120),Z768,Z768⟩,⟨(R Z1764 u100 100),Z5267,(R Z1764 u100 100),(R Z1764 u100 100)⟩,⟨Z2643,(R (R (R Z5808 u56 56) u107 107) u120 120),Z2643,Z2643⟩,⟨Z3620,Z7046,Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3880,(R Z7358 u28 28),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u117 Z1067 117),(R Z4908 u84 84),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z2024,(R Z5489 u91 91),Z2024,Z2024⟩,⟨(R u57 Z2947 57),(R Z6742 u4 4),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u7 Z344 7),Z4236,Z7613,(R u7 Z344 7)⟩,⟨(R u57 (R u26 Z1239 26) 57),(R (R (R Z5033 u56 56) u109 109) u120 120),(R u57 (R u26 Z1239 26) 57),(R u57 (R u26 Z1239 26) 57)⟩,⟨Z2256,(R (R (R Z5622 u56 56) u107 107) u120 120),Z2256,Z2256⟩,⟨(R Z3234 u64 64),(R Z6813 u4 4),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨Z602,(R Z4594 u107 107),Z7813,Z602⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R Z5163 u84 84) u107 107),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R (R Z2504 u80 80) u110 110),(R (R (R Z5729 u56 56) u109 109) u120 120),(R (R Z2504 u80 80) u110 110),(R (R Z2504 u80 80) u110 110)⟩,⟨Z3472,Z6896,Z3472,Z3472⟩⟩,⟨⟨(R u1 Z823 1),(R (R (R Z4805 u76 76) u91 91) u109 109),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1819,Z5293,Z1819,Z1819⟩,⟨Z2665,Z5838,Z2665,Z2665⟩,⟨Z3690,(R Z7079 u80 80),Z3690,Z3690⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4007 u76 76),(R Z7439 u80 80),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1103,(R (R Z4934 u56 56) u120 120),Z1103,Z1103⟩,⟨(R (R Z2082 u100 100) u120 120),Z5515,(R (R Z2082 u100 100) u120 120),(R (R Z2082 u100 100) u120 120)⟩,⟨Z3018,(R Z6758 u4 4),Z3018,Z3018⟩⟩,⟨⟨(R u65 Z415 65),(R (R Z4340 u91 91) u109 109),Z7705,(R u65 Z415 65)⟩,⟨(R Z1364 u28 28),(R Z5066 u84 84),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2316,(R Z5656 u100 100),Z2316,Z2316⟩,⟨(R u126 Z3294 126),(R Z6835 u4 4),(R u126 Z3294 126),(R u126 Z3294 126)⟩⟩,⟨⟨Z657,(R (R Z4683 u56 56) u120 120),Z657,Z657⟩,⟨(R u1 Z1675 1),(R (R Z5210 u91 91) u100 100),(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨Z2570,(R Z5756 u107 107),Z2570,Z2570⟩,⟨Z3525,(R Z6935 u80 80),Z3525,Z3525⟩⟩,⟨⟨(R u26 Z875 26),(R Z4833 u76 76),(R u26 Z875 26),(R u26 Z875 26)⟩,⟨(R Z1894 u53 53),(R Z5425 u91 91),(R Z1894 u53 53),(R Z1894 u53 53)⟩,⟨(R (R Z2714 u84 84) u120 120),(R Z5978 u4 4),(R (R Z2714 u84 84) u120 120),(R (R Z2714 u84 84) u120 120)⟩,⟨Z3737,(R Z7133 u28 28),Z3737,Z3737⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),Z3756,Z7153,(R u1 Z13 1)⟩,⟨Z887,(R (R (R Z4840 u76 76) u100 100) u107 107),Z887,Z887⟩,⟨Z1924,(R Z5432 u91 91),Z1924,Z1924⟩,⟨(R u117 Z2746 117),(R Z6014 u4 4),(R u117 Z2746 117),(R u117 Z2746 117)⟩⟩,⟨⟨Z267,(R (R Z4020 u76 76) u109 109),(R (R Z7449 u28 28) u80 80),Z267⟩,⟨Z1115,(R (R Z4957 u91 91) u107 107),Z1115,Z1115⟩,⟨(R u57 Z2097 57),(R (R Z5523 u100 100) u107 107),(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R u57 Z3029 57),(R Z6763 u4 4),(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4347 u91 91),Z7716,(R u65 Z427 65)⟩,⟨(R (R (R Z1443 u76 76) u90 90) u91 91),(R (R Z5088 u84 84) u91 91),(R (R (R Z1443 u76 76) u90 90) u91 91),(R (R (R Z1443 u76 76) u90 90) u91 91)⟩,⟨(R u62 Z2351 62),(R (R Z5664 u100 100) u109 109),(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨Z3317,(R (R Z6842 u4 4) u28 28),Z3317,Z3317⟩⟩,⟨⟨(R Z677 u30 30),(R (R Z4700 u56 56) u120 120),(R Z677 u30 30),(R Z677 u30 30)⟩,⟨(R u65 Z1695 65),(R Z5215 u91 91),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R Z2584 u58 58),(R Z5762 u109 109),(R Z2584 u58 58),(R Z2584 u58 58)⟩,⟨Z3545,(R Z6949 u28 28),Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3818,Z7222,(R u65 Z30 65)⟩,⟨Z938,(R Z4863 u76 76),Z938,Z938⟩,⟨Z1969,(R (R Z5453 u91 91) u100 100),Z1969,Z1969⟩,⟨(R u126 (R u117 Z2806 117) 126),Z6666,(R u126 (R u117 Z2806 117) 126),(R u126 (R u117 Z2806 117) 126)⟩⟩,⟨⟨Z298,(R (R Z4111 u56 56) u120 120),(R Z7523 u28 28),Z298⟩,⟨(R u7 Z1146 7),(R Z4992 u100 100),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R Z2183 u110 110),(R (R Z5548 u56 56) u120 120),(R Z2183 u110 110),(R Z2183 u110 110)⟩,⟨Z3105,(R (R Z6780 u4 4) u80 80),Z3105,Z3105⟩⟩,⟨⟨(R Z491 u90 90),(R (R Z4478 u100 100) u107 107),(R Z7749 u28 28),(R Z491 u90 90)⟩,⟨(R (R Z1496 u94 94) u125 125),(R (R (R Z5112 u56 56) u84 84) u120 120),(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,⟨Z2418,(R (R Z5686 u100 100) u109 109),Z2418,Z2418⟩,⟨Z3382,(R Z6861 u4 4),Z3382,Z3382⟩⟩,⟨⟨(R u7 Z722 7),(R Z4745 u76 76),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1744,(R (R Z5249 u100 100) u107 107),Z1744,Z1744⟩,⟨Z2620,(R (R Z5790 u107 107) u109 109),Z2620,Z2620⟩,⟨Z3589,Z7011,Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3863,Z7288,(R u65 Z66 65)⟩,⟨Z1025,(R (R (R Z4886 u56 56) u76 76) u120 120),Z1025,Z1025⟩,⟨(R u7 Z1997 7),(R (R (R Z5473 u91 91) u107 107) u109 109),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z2869,(R Z6731 u4 4),Z2869,Z2869⟩⟩,⟨⟨(R u71 Z329 71),(R (R (R Z4180 u56 56) u84 84) u120 120),(R Z7578 u28 28),(R u71 Z329 71)⟩,⟨(R Z1205 u56 56),Z5016,(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨Z2245,Z5586,Z2245,Z2245⟩,⟨(R u62 Z3182 62),(R Z6801 u4 4),(R u62 Z3182 62),(R u62 Z3182 62)⟩⟩,⟨⟨(R (R (R Z543 u76 76) u91 91) u107 107),Z4536,Z7779,(R (R (R Z543 u76 76) u91 91) u107 107)⟩,⟨Z1589,(R Z5147 u84 84),Z1589,Z1589⟩,⟨Z2472,(R (R Z5714 u56 56) u120 120),Z2472,Z2472⟩,⟨Z3443,Z6885,Z3443,Z3443⟩⟩,⟨⟨Z777,(R Z4774 u76 76),Z777,Z777⟩,⟨Z1773,Z5272,Z1773,Z1773⟩,⟨Z2648,(R Z5816 u107 107),Z2648,Z2648⟩,⟨Z3645,Z7055,Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R (R Z189 u76 76) u100 100),Z3886,(R Z7400 u80 80),(R (R Z189 u76 76) u100 100)⟩,⟨Z1080,(R Z4914 u84 84),Z1080,Z1080⟩,⟨Z2048,(R (R (R Z5496 u56 56) u91 91) u120 120),Z2048,Z2048⟩,⟨(R u121 Z2953 121),(R Z6747 u4 4),(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u71 Z367 71),(R Z4318 u91 91),(R Z7633 u28 28),(R u71 Z367 71)⟩,⟨(R u121 Z1280 121),Z5041,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2261,Z5637,Z2261,Z2261⟩,⟨Z3254,(R Z6818 u4 4),Z3254,Z3254⟩⟩,⟨⟨Z626,(R Z4618 u107 107),Z7827,Z626⟩,⟨Z1641,(R Z5172 u84 84),Z1641,Z1641⟩,⟨(R u121 Z2535 121),(R (R Z5735 u56 56) u120 120),(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3500,Z6904,Z3500,Z3500⟩⟩,⟨⟨(R u65 Z845 65),(R (R Z4812 u76 76) u91 91),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1826,Z5301,Z1826,Z1826⟩,⟨Z2674,(R (R Z5851 u56 56) u120 120),Z2674,Z2674⟩,⟨Z3708,Z7091,Z3708,Z3708⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3760,Z7163,(R u1 Z18 1)⟩,⟨(R (R Z912 u84 84) u90 90),(R (R Z4847 u76 76) u100 100),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨Z1930,(R Z5437 u91 91),Z1930,Z1930⟩,⟨(R u117 Z2761 117),Z6059,(R u117 Z2761 117),(R u117 Z2761 117)⟩⟩,⟨⟨Z284,Z4055,(R Z7464 u80 80),Z284⟩,⟨(R Z1124 u94 94),(R (R (R Z4963 u56 56) u91 91) u120 120),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R (R Z2131 u107 107) u109 109),(R Z5527 u100 100),(R (R Z2131 u107 107) u109 109),(R (R Z2131 u107 107) u109 109)⟩,⟨(R u57 Z3033 57),(R Z6767 u4 4),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z436,(R (R (R Z4360 u56 56) u91 91) u120 120),(R Z7733 u28 28),Z436⟩,⟨Z1447,(R (R (R Z5093 u84 84) u91 91) u107 107),Z1447,Z1447⟩,⟨(R u62 Z2360 62),(R (R (R Z5669 u56 56) u100 100) u120 120),(R u62 Z2360 62),(R u62 Z2360 62)⟩,⟨Z3325,(R (R Z6846 u4 4) u28 28),Z3325,Z3325⟩⟩,⟨⟨(R (R (R Z701 u80 80) u94 94) u110 110),(R (R Z4727 u56 56) u120 120),(R (R (R Z701 u80 80) u94 94) u110 110),(R (R (R Z701 u80 80) u94 94) u110 110)⟩,⟨(R u65 Z1703 65),Z5222,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2590,Z5768,Z2590,Z2590⟩,⟨Z3551,Z6964,Z3551,Z3551⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3824,Z7243,(R u65 Z34 65)⟩,⟨(R (R Z964 u84 84) u91 91),(R (R (R Z4868 u76 76) u107 107) u109 109),(R (R Z964 u84 84) u91 91),(R (R Z964 u84 84) u91 91)⟩,⟨(R Z1975 u110 110),(R Z5457 u91 91),(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨(R u126 Z2818 126),(R Z6713 u4 4),(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨(R u7 Z314 7),(R (R Z4142 u84 84) u100 100),(R Z7529 u28 28),(R u7 Z314 7)⟩,⟨(R u71 Z1161 71),(R (R (R Z4999 u56 56) u100 100) u120 120),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R Z2188 u110 110),(R (R (R Z5556 u56 56) u107 107) u120 120),(R Z2188 u110 110),(R Z2188 u110 110)⟩,⟨Z3115,(R (R Z6786 u4 4) u80 80),Z3115,Z3115⟩⟩,⟨⟨Z497,(R Z4490 u100 100),(R Z7753 u28 28),Z497⟩,⟨Z1554,(R Z5126 u84 84),Z1554,Z1554⟩,⟨Z2435,(R Z5691 u100 100),Z2435,Z2435⟩,⟨Z3388,(R Z6866 u4 4),Z3388,Z3388⟩⟩,⟨⟨(R u71 Z745 71),(R Z4750 u76 76),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1757,Z5258,Z1757,Z1757⟩,⟨Z2630,(R Z5796 u107 107),Z2630,Z2630⟩,⟨Z3609,Z7027,Z3609,Z3609⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3873,(R Z7299 u80 80),(R u65 Z70 65)⟩,⟨(R Z1049 u53 53),(R Z4893 u76 76),(R Z1049 u53 53),(R Z1049 u53 53)⟩,⟨(R u71 Z2013 71),(R (R (R (R Z5478 u56 56) u91 91) u107 107) u120 120),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u57 Z2940 57),(R Z6735 u4 4),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u71 Z333 71),Z4210,(R Z7591 u28 28),(R u71 Z333 71)⟩,⟨Z1222,(R Z5022 u107 107),Z1222,Z1222⟩,⟨Z2249,(R Z5599 u107 107),Z2249,Z2249⟩,⟨(R u126 Z3201 126),(R Z6806 u4 4),(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨Z553,Z4567,Z7799,Z553⟩,⟨(R Z1601 u91 91),(R Z5151 u84 84),(R Z1601 u91 91),(R Z1601 u91 91)⟩,⟨Z2485,(R Z5718 u107 107),Z2485,Z2485⟩,⟨Z3452,Z6889,Z3452,Z3452⟩⟩,⟨⟨Z782,(R (R (R Z4781 u56 56) u76 76) u120 120),Z782,Z782⟩,⟨Z1791,(R (R (R Z5282 u56 56) u107 107) u120 120),Z1791,Z1791⟩,⟨Z2657,(R Z5821 u109 109),Z2657,Z2657⟩,⟨Z3653,Z7063,Z3653,Z3653⟩⟩⟩,⟨⟨⟨(R (R (R Z193 u76 76) u84 84) u100 100),(R Z3939 u107 107),(R Z7412 u80 80),(R (R (R Z193 u76 76) u84 84) u100 100)⟩,⟨Z1089,(R Z4922 u91 91),Z1089,Z1089⟩,⟨(R Z2055 u56 56),(R (R (R Z5506 u56 56) u91 91) u120 120),(R Z2055 u56 56),(R Z2055 u56 56)⟩,⟨(R u121 Z2961 121),(R Z6751 u4 4),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4331 u91 91),Z7665,(R u1 Z389 1)⟩,⟨(R (R (R u26 Z1312 26) u28 28) u58 58),(R (R Z5054 u56 56) u120 120),(R (R (R u26 Z1312 26) u28 28) u58 58),(R (R (R u26 Z1312 26) u28 28) u58 58)⟩,⟨(R (R Z2289 u100 100) u107 107),Z5646,(R (R Z2289 u100 100) u107 107),(R (R Z2289 u100 100) u107 107)⟩,⟨(R Z3258 u125 125),(R Z6825 u4 4),(R Z3258 u125 125),(R Z3258 u125 125)⟩⟩,⟨⟨(R Z647 u109 109),(R (R (R Z4640 u56 56) u109 109) u120 120),Z7843,(R Z647 u109 109)⟩,⟨(R (R Z1655 u80 80) u94 94),(R Z5181 u84 84),(R (R Z1655 u80 80) u94 94),(R (R Z1655 u80 80) u94 94)⟩,⟨(R u121 (R u117 Z2544 117) 121),(R (R Z5744 u56 56) u120 120),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3512,Z6920,Z3512,Z3512⟩⟩,⟨⟨(R u65 Z853 65),(R Z4819 u76 76),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1835,(R (R Z5311 u56 56) u120 120),Z1835,Z1835⟩,⟨Z2681,(R (R Z5861 u56 56) u120 120),Z2681,Z2681⟩,⟨Z3715,Z7102,Z3715,Z3715⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3776,Z7168,(R u65 Z22 65)⟩,⟨(R (R Z916 u84 84) u90 90),(R Z4853 u76 76),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨Z1949,(R Z5442 u91 91),Z1949,Z1949⟩,⟨(R (R u117 Z2769 117) u125 125),Z6215,(R (R u117 Z2769 117) u125 125),(R (R u117 Z2769 117) u125 125)⟩⟩,⟨⟨Z290,Z4068,(R Z7484 u80 80),Z290⟩,⟨Z1129,(R (R Z4976 u56 56) u120 120),Z1129,Z1129⟩,⟨(R Z2159 u58 58),Z5532,(R Z2159 u58 58),(R Z2159 u58 58)⟩,⟨(R u121 Z3055 121),(R Z6772 u4 4),(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨(R u26 Z456 26),(R Z4391 u109 109),(R Z7738 u28 28),(R u26 Z456 26)⟩,⟨(R Z1469 u30 30),(R (R (R (R Z5099 u56 56) u84 84) u91 91) u120 120),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨(R u62 Z2367 62),(R (R Z5673 u100 100) u107 107),(R u62 Z2367 62),(R u62 Z2367 62)⟩,⟨Z3337,(R Z6851 u4 4),Z3337,Z3337⟩⟩,⟨⟨Z705,(R (R Z4736 u76 76) u91 91),Z705,Z705⟩,⟨Z1723,Z5233,Z1723,Z1723⟩,⟨Z2605,(R (R Z5776 u56 56) u120 120),Z2605,Z2605⟩,⟨Z3568,(R Z6982 u28 28),Z3568,Z3568⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3835,Z7258,(R u1 Z42 1)⟩,⟨(R Z969 u91 91),(R (R Z4874 u76 76) u107 107),(R Z969 u91 91),(R Z969 u91 91)⟩,⟨(R u7 Z1984 7),(R Z5462 u91 91),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R Z2850 u56 56),(R Z6718 u4 4),(R Z2850 u56 56),(R Z2850 u56 56)⟩⟩,⟨⟨(R u71 Z320 71),(R (R Z4154 u84 84) u107 107),Z7544,(R u71 Z320 71)⟩,⟨(R u71 Z1169 71),Z5005,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2204,Z5566,Z2204,Z2204⟩,⟨Z3119,(R (R Z6790 u4 4) u80 80),Z3119,Z3119⟩⟩,⟨⟨Z509,(R (R (R Z4503 u56 56) u100 100) u120 120),(R Z7761 u28 28),Z509⟩,⟨Z1566,(R (R Z5131 u84 84) u100 100),Z1566,Z1566⟩,⟨(R (R Z2450 u107 107) u109 109),(R Z5697 u100 100),(R (R Z2450 u107 107) u109 109),(R (R Z2450 u107 107) u109 109)⟩,⟨Z3415,(R Z6872 u4 4),Z3415,Z3415⟩⟩,⟨⟨(R u71 Z751 71),(R (R Z4757 u76 76) u84 84),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R Z1761 u100 100),Z5262,(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨Z2637,(R Z5801 u107 107),Z2637,Z2637⟩,⟨Z3616,(R Z7038 u80 80),Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3877,(R Z7333 u28 28),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u117 Z1058 117),(R Z4904 u84 84),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R u71 Z2021 71),(R (R Z5482 u91 91) u109 109),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u57 Z2944 57),(R Z6739 u4 4),(R u57 Z2944 57),(R u57 Z2944 57)⟩⟩,⟨⟨(R u7 Z338 7),(R Z4223 u109 109),(R Z7595 u28 28),(R u7 Z338 7)⟩,⟨(R (R Z1233 u84 84) u120 120),(R Z5028 u107 107),(R (R Z1233 u84 84) u120 120),(R (R Z1233 u84 84) u120 120)⟩,⟨Z2253,(R (R Z5614 u56 56) u120 120),Z2253,Z2253⟩,⟨Z3231,(R Z6810 u4 4),Z3231,Z3231⟩⟩,⟨⟨(R (R Z571 u4 4) u28 28),Z4587,Z7809,(R (R Z571 u4 4) u28 28)⟩,⟨(R Z1605 u91 91),(R (R Z5158 u84 84) u107 107),(R Z1605 u91 91),(R Z1605 u91 91)⟩,⟨(R Z2501 u110 110),(R Z5724 u107 107),(R Z2501 u110 110),(R Z2501 u110 110)⟩,⟨Z3469,Z6893,Z3469,Z3469⟩⟩,⟨⟨(R u1 Z814 1),(R (R Z4802 u76 76) u91 91),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R (R Z1815 u100 100) u107 107),(R Z5286 u109 109),(R (R Z1815 u100 100) u107 107),(R (R Z1815 u100 100) u107 107)⟩,⟨Z2662,(R Z5831 u109 109),Z2662,Z2662⟩,⟨Z3672,(R Z7074 u80 80),Z3672,Z3672⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z3996 u76 76),(R Z7421 u80 80),(R u7 (R u1 Z206 1) 7)⟩,⟨(R Z1098 u30 30),(R Z4929 u109 109),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨(R (R Z2079 u100 100) u120 120),Z5510,(R (R Z2079 u100 100) u120 120),(R (R Z2079 u100 100) u120 120)⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z6755 u4 4),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z4336 u91 91) u107 107),(R Z7693 u28 28),(R u1 Z398 1)⟩,⟨Z1361,(R Z5060 u84 84),Z1361,Z1361⟩,⟨(R (R (R Z2293 u76 76) u100 100) u107 107),(R Z5653 u100 100),(R (R (R Z2293 u76 76) u100 100) u107 107),(R (R (R Z2293 u76 76) u100 100) u107 107)⟩,⟨(R Z3263 u125 125),(R Z6831 u4 4),(R Z3263 u125 125),(R Z3263 u125 125)⟩⟩,⟨⟨Z652,Z4671,Z652,Z652⟩,⟨(R u1 Z1663 1),(R (R (R Z5191 u56 56) u84 84) u120 120),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u121 (R u117 Z2551 117) 121),(R (R Z5753 u107 107) u109 109),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3521,Z6927,Z3521,Z3521⟩⟩,⟨⟨Z864,(R Z4828 u76 76),Z864,Z864⟩,⟨Z1873,(R Z5421 u91 91),Z1873,Z1873⟩,⟨(R Z2691 u56 56),(R Z5958 u4 4),(R Z2691 u56 56),(R Z2691 u56 56)⟩,⟨Z3732,(R Z7129 u28 28),Z3732,Z3732⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3783,Z7211,(R u65 Z26 65)⟩,⟨Z922,(R (R Z4859 u76 76) u107 107),Z922,Z922⟩,⟨Z1957,(R (R Z5447 u91 91) u100 100),Z1957,Z1957⟩,⟨(R u62 Z2789 62),(R Z6551 u28 28),(R u62 Z2789 62),(R u62 Z2789 62)⟩⟩,⟨⟨Z294,(R Z4088 u107 107),(R Z7512 u28 28),Z294⟩,⟨(R u7 Z1139 7),Z4986,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2164,(R (R Z5539 u56 56) u120 120),Z2164,Z2164⟩,⟨(R (R (R Z3093 u28 28) u58 58) u64 64),(R Z6776 u4 4),(R (R (R Z3093 u28 28) u58 58) u64 64),(R (R (R Z3093 u28 28) u58 58) u64 64)⟩⟩,⟨⟨Z484,(R Z4422 u100 100),(R Z7743 u28 28),Z484⟩,⟨Z1485,(R (R Z5103 u84 84) u100 100),Z1485,Z1485⟩,⟨Z2404,(R (R Z5679 u100 100) u107 107),Z2404,Z2404⟩,⟨Z3373,(R Z6857 u4 4),Z3373,Z3373⟩⟩,⟨⟨(R u7 Z714 7),(R Z4741 u76 76),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1729,Z5245,Z1729,Z1729⟩,⟨Z2611,(R (R Z5786 u56 56) u120 120),Z2611,Z2611⟩,⟨Z3574,(R Z6995 u28 28),Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3859,Z7274,(R u65 Z62 65)⟩,⟨Z983,(R (R (R (R Z4880 u56 56) u76 76) u109 109) u120 120),Z983,Z983⟩,⟨(R u7 Z1992 7),(R Z5468 u91 91),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u117 Z2864 117),(R Z6724 u4 4),(R u117 Z2864 117),(R u117 Z2864 117)⟩⟩,⟨⟨(R u71 Z325 71),(R Z4172 u84 84),Z7557,(R u71 Z325 71)⟩,⟨(R u71 Z1175 71),Z5010,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2212,Z5576,Z2212,Z2212⟩,⟨(R u62 (R u57 Z3125 57) 62),(R Z6795 u4 4),(R u62 (R u57 Z3125 57) 62),(R u62 (R u57 Z3125 57) 62)⟩⟩,⟨⟨Z518,(R Z4523 u109 109),(R Z7766 u28 28),Z518⟩,⟨Z1581,(R (R Z5140 u84 84) u109 109),Z1581,Z1581⟩,⟨Z2454,(R Z5709 u109 109),Z2454,Z2454⟩,⟨Z3430,(R Z6878 u4 4),Z3430,Z3430⟩⟩,⟨⟨Z770,(R (R Z4767 u76 76) u84 84),Z770,Z770⟩,⟨Z1767,(R Z5268 u107 107),Z1767,Z1767⟩,⟨Z2644,(R Z5809 u107 107),Z2644,Z2644⟩,⟨Z3633,Z7048,Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3881,(R Z7359 u28 28),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1070,(R Z4910 u84 84),Z1070,Z1070⟩,⟨Z2030,(R (R (R Z5491 u56 56) u91 91) u120 120),Z2030,Z2030⟩,⟨(R (R u57 Z2948 57) u58 58),(R Z6743 u4 4),(R (R u57 Z2948 57) u58 58),(R (R u57 Z2948 57) u58 58)⟩⟩,⟨⟨(R u71 Z361 71),(R (R Z4243 u56 56) u120 120),Z7614,(R u71 Z361 71)⟩,⟨(R u57 (R u26 Z1242 26) 57),(R Z5035 u109 109),(R u57 (R u26 Z1242 26) 57),(R u57 (R u26 Z1242 26) 57)⟩,⟨Z2257,(R Z5623 u107 107),Z2257,Z2257⟩,⟨(R Z3235 u64 64),(R Z6814 u4 4),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨Z609,(R Z4600 u107 107),Z7815,Z609⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R Z5164 u84 84) u107 107),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R (R Z2506 u80 80) u110 110),(R Z5730 u109 109),(R (R Z2506 u80 80) u110 110),(R (R Z2506 u80 80) u110 110)⟩,⟨Z3473,Z6897,Z3473,Z3473⟩⟩,⟨⟨(R u1 Z825 1),(R (R Z4806 u76 76) u91 91),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1820,(R (R Z5295 u56 56) u120 120),Z1820,Z1820⟩,⟨Z2666,(R (R Z5840 u56 56) u120 120),Z2666,Z2666⟩,⟨Z3691,(R Z7080 u80 80),Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4012 u76 76),(R Z7440 u80 80),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1105,(R Z4952 u91 91),Z1105,Z1105⟩,⟨Z2083,Z5516,Z2083,Z2083⟩,⟨(R u57 Z3019 57),(R Z6759 u4 4),(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4342 u91 91),Z7707,(R u65 Z418 65)⟩,⟨(R Z1365 u28 28),(R Z5067 u84 84),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2318,(R Z5657 u100 100),Z2318,Z2318⟩,⟨(R u126 Z3302 126),(R Z6837 u4 4),(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨Z663,(R (R Z4684 u56 56) u120 120),Z663,Z663⟩,⟨(R u1 Z1678 1),(R Z5211 u91 91),(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨Z2576,(R (R (R Z5758 u56 56) u107 107) u120 120),Z2576,Z2576⟩,⟨Z3528,(R (R Z6936 u28 28) u80 80),Z3528,Z3528⟩⟩,⟨⟨Z877,(R (R (R Z4835 u56 56) u76 76) u120 120),Z877,Z877⟩,⟨(R Z1897 u53 53),(R Z5426 u91 91),(R Z1897 u53 53),(R Z1897 u53 53)⟩,⟨(R (R (R Z2715 u84 84) u100 100) u120 120),(R (R Z5990 u4 4) u28 28),(R (R (R Z2715 u84 84) u100 100) u120 120),(R (R (R Z2715 u84 84) u100 100) u120 120)⟩,⟨Z3739,(R Z7135 u28 28),Z3739,Z3739⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z14 1),Z3757,Z7154,(R u1 Z14 1)⟩,⟨Z897,(R (R Z4842 u76 76) u100 100),Z897,Z897⟩,⟨Z1925,(R Z5433 u91 91),Z1925,Z1925⟩,⟨(R u117 Z2749 117),(R Z6018 u4 4),(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨Z268,(R Z4022 u76 76),(R (R Z7451 u28 28) u80 80),Z268⟩,⟨Z1118,(R (R Z4958 u91 91) u109 109),Z1118,Z1118⟩,⟨(R u57 Z2100 57),(R (R Z5524 u100 100) u109 109),(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u57 Z3030 57),(R (R Z6764 u4 4) u80 80),(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4352 u91 91),Z7723,(R u65 Z428 65)⟩,⟨(R (R (R (R Z1444 u76 76) u84 84) u90 90) u91 91),(R (R Z5089 u84 84) u91 91),(R (R (R (R Z1444 u76 76) u84 84) u90 90) u91 91),(R (R (R (R Z1444 u76 76) u84 84) u90 90) u91 91)⟩,⟨(R u62 Z2354 62),(R Z5665 u100 100),(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨Z3319,(R (R Z6843 u4 4) u28 28),Z3319,Z3319⟩⟩,⟨⟨(R Z678 u30 30),(R (R Z4722 u56 56) u120 120),(R Z678 u30 30),(R Z678 u30 30)⟩,⟨(R u65 Z1698 65),(R Z5216 u91 91),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R Z2585 u58 58),(R (R (R Z5765 u56 56) u109 109) u120 120),(R Z2585 u58 58),(R Z2585 u58 58)⟩,⟨Z3546,Z6955,Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3820,Z7223,(R u65 Z31 65)⟩,⟨Z940,(R (R (R Z4865 u56 56) u76 76) u120 120),Z940,Z940⟩,⟨(R Z1971 u110 110),(R Z5454 u91 91),(R Z1971 u110 110),(R Z1971 u110 110)⟩,⟨(R u126 (R u117 Z2807 117) 126),Z6675,(R u126 (R u117 Z2807 117) 126),(R u126 (R u117 Z2807 117) 126)⟩⟩,⟨⟨(R u7 Z302 7),(R (R Z4112 u56 56) u120 120),(R Z7524 u28 28),(R u7 Z302 7)⟩,⟨(R u7 Z1148 7),(R (R Z4994 u100 100) u109 109),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R Z2185 u110 110),Z5550,(R Z2185 u110 110),(R Z2185 u110 110)⟩,⟨Z3106,(R (R Z6782 u4 4) u80 80),Z3106,Z3106⟩⟩,⟨⟨(R (R Z492 u76 76) u90 90),(R (R Z4480 u100 100) u107 107),(R Z7750 u28 28),(R (R Z492 u76 76) u90 90)⟩,⟨(R (R Z1497 u94 94) u125 125),(R Z5114 u84 84),(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,⟨Z2423,(R Z5687 u100 100),Z2423,Z2423⟩,⟨Z3384,(R Z6863 u4 4),Z3384,Z3384⟩⟩,⟨⟨(R u7 Z723 7),(R Z4746 u76 76),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1746,(R Z5251 u100 100),Z1746,Z1746⟩,⟨Z2623,(R (R Z5791 u107 107) u109 109),Z2623,Z2623⟩,⟨Z3591,Z7014,Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3864,(R Z7293 u80 80),(R u65 Z67 65)⟩,⟨Z1044,(R Z4887 u76 76),Z1044,Z1044⟩,⟨(R u71 Z2007 71),(R (R Z5474 u91 91) u107 107),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R Z2876 u120 120),(R Z6732 u4 4),(R Z2876 u120 120),(R Z2876 u120 120)⟩⟩,⟨⟨(R u71 Z330 71),(R Z4182 u84 84),(R Z7588 u28 28),(R u71 Z330 71)⟩,⟨(R Z1206 u56 56),(R (R Z5018 u56 56) u120 120),(R Z1206 u56 56),(R Z1206 u56 56)⟩,⟨Z2246,(R Z5588 u100 100),Z2246,Z2246⟩,⟨(R u62 Z3191 62),(R Z6802 u4 4),(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨(R (R (R Z544 u76 76) u91 91) u107 107),(R (R Z4542 u56 56) u120 120),Z7791,(R (R (R Z544 u76 76) u91 91) u107 107)⟩,⟨Z1594,(R (R Z5148 u84 84) u107 107),Z1594,Z1594⟩,⟨(R Z2475 u64 64),Z5715,(R Z2475 u64 64),(R Z2475 u64 64)⟩,⟨Z3445,(R Z6886 u80 80),Z3445,Z3445⟩⟩,⟨⟨Z779,(R (R Z4775 u76 76) u107 107),Z779,Z779⟩,⟨Z1787,(R (R Z5274 u56 56) u120 120),Z1787,Z1787⟩,⟨Z2649,(R Z5817 u109 109),Z2649,Z2649⟩,⟨Z3647,(R Z7058 u28 28),Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R (R Z190 u84 84) u100 100),(R Z3895 u76 76),(R (R Z7401 u28 28) u80 80),(R (R Z190 u84 84) u100 100)⟩,⟨Z1082,(R Z4915 u84 84),Z1082,Z1082⟩,⟨Z2052,(R Z5498 u91 91),Z2052,Z2052⟩,⟨(R u121 Z2955 121),(R Z6748 u4 4),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u71 Z370 71),(R (R Z4322 u91 91) u100 100),Z7639,(R u71 Z370 71)⟩,⟨(R (R Z1282 u90 90) u91 91),(R (R Z5044 u56 56) u120 120),(R (R Z1282 u90 90) u91 91),(R (R Z1282 u90 90) u91 91)⟩,⟨Z2262,(R (R Z5640 u56 56) u120 120),Z2262,Z2262⟩,⟨Z3255,(R (R Z6819 u4 4) u28 28),Z3255,Z3255⟩⟩,⟨⟨Z628,(R Z4626 u109 109),Z7828,Z628⟩,⟨Z1650,(R (R (R Z5175 u56 56) u84 84) u120 120),Z1650,Z1650⟩,⟨(R u121 (R u117 Z2538 117) 121),Z5736,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3501,Z6906,Z3501,Z3501⟩⟩,⟨⟨(R u65 Z847 65),(R Z4813 u76 76),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1829,Z5302,Z1829,Z1829⟩,⟨Z2675,Z5852,Z2675,Z2675⟩,⟨Z3710,Z7093,Z3710,Z3710⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3762,Z7164,(R u65 Z19 65)⟩,⟨(R Z913 u84 84),(R (R Z4848 u76 76) u100 100),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1931,(R Z5438 u91 91),Z1931,Z1931⟩,⟨(R u117 Z2764 117),Z6083,(R u117 Z2764 117),(R u117 Z2764 117)⟩⟩,⟨⟨Z287,(R Z4063 u91 91),(R Z7465 u80 80),Z287⟩,⟨(R Z1126 u94 94),(R Z4965 u91 91),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨Z2136,(R (R (R Z5529 u56 56) u100 100) u120 120),Z2136,Z2136⟩,⟨(R u57 Z3034 57),(R Z6768 u4 4),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨Z440,Z4383,(R Z7734 u28 28),Z440⟩,⟨Z1459,(R (R (R Z5094 u84 84) u91 91) u109 109),Z1459,Z1459⟩,⟨(R u62 Z2362 62),(R Z5670 u100 100),(R u62 Z2362 62),(R u62 Z2362 62)⟩,⟨Z3326,(R (R Z6847 u4 4) u28 28),Z3326,Z3326⟩⟩,⟨⟨(R (R (R Z702 u80 80) u94 94) u110 110),Z4732,(R (R (R Z702 u80 80) u94 94) u110 110),(R (R (R Z702 u80 80) u94 94) u110 110)⟩,⟨(R u65 Z1704 65),(R Z5226 u107 107),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2598,Z5769,Z2598,Z2598⟩,⟨Z3563,Z6967,Z3563,Z3563⟩⟩⟩,⟨⟨⟨Z35,Z3825,Z7244,Z35⟩,⟨(R Z966 u84 84),(R (R Z4869 u76 76) u107 107),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R Z1976 u110 110),(R Z5458 u91 91),(R Z1976 u110 110),(R Z1976 u110 110)⟩,⟨Z2825,(R Z6715 u4 4),Z2825,Z2825⟩⟩,⟨⟨(R u7 Z317 7),(R (R Z4143 u84 84) u100 100),Z7539,(R u7 Z317 7)⟩,⟨(R u71 Z1163 71),Z5002,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2194,(R Z5560 u109 109),Z2194,Z2194⟩,⟨Z3116,(R (R Z6787 u4 4) u80 80),Z3116,Z3116⟩⟩,⟨⟨Z499,(R Z4494 u100 100),(R Z7754 u28 28),Z499⟩,⟨Z1557,(R (R Z5127 u84 84) u100 100),Z1557,Z1557⟩,⟨Z2437,(R Z5692 u100 100),Z2437,Z2437⟩,⟨Z3390,(R Z6867 u4 4),Z3390,Z3390⟩⟩,⟨⟨(R u71 Z746 71),(R (R Z4751 u76 76) u84 84),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1758,(R Z5259 u107 107),Z1758,Z1758⟩,⟨Z2632,(R Z5797 u107 107),Z2632,Z2632⟩,⟨Z3613,Z7029,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3874,(R Z7300 u80 80),(R u65 Z71 65)⟩,⟨(R u117 Z1053 117),(R (R (R Z4895 u56 56) u76 76) u120 120),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R u71 Z2016 71),(R (R Z5479 u91 91) u107 107),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u57 Z2941 57),(R Z6736 u4 4),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨Z334,Z4211,(R Z7592 u28 28),Z334⟩,⟨(R Z1229 u84 84),(R Z5023 u107 107),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨Z2250,Z5603,Z2250,Z2250⟩,⟨(R u126 Z3204 126),(R Z6807 u4 4),(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨Z559,(R (R Z4577 u56 56) u120 120),Z7801,Z559⟩,⟨(R Z1602 u91 91),(R Z5152 u84 84),(R Z1602 u91 91),(R Z1602 u91 91)⟩,⟨Z2486,(R Z5719 u107 107),Z2486,Z2486⟩,⟨Z3454,Z6890,Z3454,Z3454⟩⟩,⟨⟨Z783,(R Z4783 u76 76),Z783,Z783⟩,⟨Z1803,(R Z5283 u107 107),Z1803,Z1803⟩,⟨Z2658,(R (R (R Z5825 u56 56) u109 109) u120 120),Z2658,Z2658⟩,⟨Z3656,(R Z7068 u80 80),Z3656,Z3656⟩⟩⟩,⟨⟨⟨Z194,(R Z3976 u76 76),(R (R Z7413 u28 28) u80 80),Z194⟩,⟨Z1092,(R Z4925 u100 100),Z1092,Z1092⟩,⟨Z2058,(R (R (R Z5507 u56 56) u91 91) u120 120),Z2058,Z2058⟩,⟨(R u121 Z2962 121),(R Z6752 u4 4),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4332 u91 91),(R Z7689 u28 28),(R u1 Z392 1)⟩,⟨(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58),(R (R Z5055 u56 56) u120 120),(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58)⟩,⟨(R (R (R Z2290 u76 76) u100 100) u107 107),(R (R Z5650 u56 56) u120 120),(R (R (R Z2290 u76 76) u100 100) u107 107),(R (R (R Z2290 u76 76) u100 100) u107 107)⟩,⟨(R Z3259 u125 125),(R Z6826 u4 4),(R Z3259 u125 125),(R Z3259 u125 125)⟩⟩,⟨⟨(R Z649 u109 109),(R Z4647 u109 109),Z7844,(R Z649 u109 109)⟩,⟨(R (R Z1656 u80 80) u94 94),(R Z5182 u84 84),(R (R Z1656 u80 80) u94 94),(R (R Z1656 u80 80) u94 94)⟩,⟨(R u121 Z2547 121),(R (R Z5750 u56 56) u120 120),(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3515,(R Z6922 u28 28),Z3515,Z3515⟩⟩,⟨⟨(R u65 Z854 65),(R Z4820 u76 76),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1839,Z5312,Z1839,Z1839⟩,⟨Z2682,(R (R Z5866 u56 56) u120 120),Z2682,Z2682⟩,⟨Z3716,Z7103,Z3716,Z3716⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3778,(R Z7178 u28 28),(R u65 Z23 65)⟩,⟨Z917,(R Z4854 u76 76),Z917,Z917⟩,⟨Z1951,(R (R Z5443 u91 91) u100 100),Z1951,Z1951⟩,⟨(R (R u117 Z2770 117) u125 125),Z6286,(R (R u117 Z2770 117) u125 125),(R (R u117 Z2770 117) u125 125)⟩⟩,⟨⟨Z291,(R Z4076 u100 100),(R Z7491 u28 28),Z291⟩,⟨(R u7 Z1132 7),Z4978,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R Z2160 u58 58),(R Z5533 u107 107),(R Z2160 u58 58),(R Z2160 u58 58)⟩,⟨(R (R Z3069 u91 91) u107 107),(R Z6773 u4 4),(R (R Z3069 u91 91) u107 107),(R (R Z3069 u91 91) u107 107)⟩⟩,⟨⟨(R u26 Z459 26),Z4399,(R Z7740 u28 28),(R u26 Z459 26)⟩,⟨(R Z1470 u30 30),(R (R Z5100 u84 84) u91 91),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R u62 Z2368 62),(R (R Z5674 u100 100) u107 107),(R u62 Z2368 62),(R u62 Z2368 62)⟩,⟨Z3339,(R Z6852 u4 4),Z3339,Z3339⟩⟩,⟨⟨(R u7 Z707 7),(R Z4738 u76 76),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1724,Z5234,Z1724,Z1724⟩,⟨Z2607,Z5777,Z2607,Z2607⟩,⟨Z3569,Z6988,Z3569,Z3569⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3841,Z7261,(R u1 Z43 1)⟩,⟨Z971,(R (R Z4875 u76 76) u107 107),Z971,Z971⟩,⟨(R u7 Z1986 7),(R Z5463 u91 91),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R Z2851 u53 53),(R Z6719 u4 4),(R Z2851 u53 53),(R Z2851 u53 53)⟩⟩,⟨⟨(R u71 Z321 71),(R (R Z4159 u84 84) u109 109),Z7547,(R u71 Z321 71)⟩,⟨(R u71 Z1171 71),Z5006,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2207,(R (R Z5569 u56 56) u120 120),Z2207,Z2207⟩,⟨Z3120,(R (R Z6791 u4 4) u80 80),Z3120,Z3120⟩⟩,⟨⟨Z512,(R (R (R Z4504 u56 56) u100 100) u120 120),(R Z7763 u28 28),Z512⟩,⟨Z1571,(R (R (R (R Z5135 u56 56) u84 84) u100 100) u120 120),Z1571,Z1571⟩,⟨(R Z2451 u109 109),(R (R (R Z5699 u56 56) u100 100) u120 120),(R Z2451 u109 109),(R Z2451 u109 109)⟩,⟨Z3424,(R Z6874 u4 4),Z3424,Z3424⟩⟩,⟨⟨(R Z754 u80 80),(R (R Z4758 u76 76) u84 84),(R Z754 u80 80),(R Z754 u80 80)⟩,⟨(R Z1762 u100 100),(R (R Z5265 u56 56) u120 120),(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨Z2640,(R (R (R Z5804 u56 56) u107 107) u120 120),Z2640,Z2640⟩,⟨Z3618,Z7041,Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3878,Z7337,(R u7 (R u1 Z100 1) 7)⟩,⟨(R u117 Z1062 117),(R (R Z4906 u84 84) u91 91),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R u71 Z2022 71),(R (R (R (R Z5485 u56 56) u91 91) u109 109) u120 120),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u57 Z2945 57),(R Z6740 u4 4),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u7 Z342 7),Z4226,(R Z7596 u28 28),(R u7 Z342 7)⟩,⟨(R (R Z1234 u84 84) u120 120),(R Z5029 u109 109),(R (R Z1234 u84 84) u120 120),(R (R Z1234 u84 84) u120 120)⟩,⟨Z2254,Z5616,Z2254,Z2254⟩,⟨(R Z3232 u64 64),(R Z6811 u4 4),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R (R Z572 u4 4) u28 28),(R (R Z4591 u107 107) u109 109),Z7810,(R (R Z572 u4 4) u28 28)⟩,⟨Z1606,(R (R Z5159 u84 84) u107 107),Z1606,Z1606⟩,⟨(R (R Z2502 u80 80) u110 110),(R Z5725 u109 109),(R (R Z2502 u80 80) u110 110),(R (R Z2502 u80 80) u110 110)⟩,⟨Z3470,Z6894,Z3470,Z3470⟩⟩,⟨⟨(R u1 Z817 1),(R (R Z4803 u76 76) u91 91),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R (R Z1816 u100 100) u107 107),(R (R (R Z5289 u56 56) u109 109) u120 120),(R (R Z1816 u100 100) u107 107),(R (R Z1816 u100 100) u107 107)⟩,⟨Z2663,(R (R (R Z5835 u56 56) u109 109) u120 120),Z2663,Z2663⟩,⟨Z3677,(R Z7075 u80 80),Z3677,Z3677⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z4002 u76 76) u100 100),(R Z7436 u80 80),(R u7 (R u1 Z207 1) 7)⟩,⟨(R Z1101 u30 30),Z4930,(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨(R Z2080 u120 120),Z5511,(R Z2080 u120 120),(R Z2080 u120 120)⟩,⟨(R u126 (R u121 Z2996 121) 126),(R Z6756 u4 4),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u1 Z401 1),(R (R Z4338 u91 91) u109 109),(R Z7694 u28 28),(R u1 Z401 1)⟩,⟨(R Z1362 u28 28),(R Z5062 u84 84),(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨(R (R Z2294 u76 76) u100 100),(R (R Z5654 u100 100) u107 107),(R (R Z2294 u76 76) u100 100),(R (R Z2294 u76 76) u100 100)⟩,⟨(R u126 Z3291 126),(R Z6832 u4 4),(R u126 Z3291 126),(R u126 Z3291 126)⟩⟩,⟨⟨Z653,Z4676,Z653,Z653⟩,⟨(R u1 Z1672 1),(R Z5208 u91 91),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2560,(R Z5754 u107 107),Z2560,Z2560⟩,⟨Z3522,(R Z6932 u80 80),Z3522,Z3522⟩⟩,⟨⟨(R u26 Z869 26),(R (R Z4829 u76 76) u107 107),(R u26 Z869 26),(R u26 Z869 26)⟩,⟨Z1876,(R (R Z5423 u91 91) u109 109),Z1876,Z1876⟩,⟨Z2694,(R Z5959 u4 4),Z2694,Z2694⟩,⟨Z3733,(R Z7130 u28 28),Z3733,Z3733⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3789,(R Z7217 u28 28),(R u65 Z27 65)⟩,⟨Z924,(R (R Z4860 u76 76) u109 109),Z924,Z924⟩,⟨Z1962,(R (R Z5448 u91 91) u100 100),Z1962,Z1962⟩,⟨(R u62 Z2790 62),(R Z6562 u28 28),(R u62 Z2790 62),(R u62 Z2790 62)⟩⟩,⟨⟨Z295,(R Z4092 u109 109),Z7515,Z295⟩,⟨(R u7 Z1141 7),(R (R Z4988 u56 56) u120 120),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2166,Z5541,Z2166,Z2166⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),(R Z6777 u4 4),(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R (R Z487 u76 76) u90 90),(R Z4434 u107 107),(R Z7744 u28 28),(R (R Z487 u76 76) u90 90)⟩,⟨Z1487,(R Z5104 u84 84),Z1487,Z1487⟩,⟨Z2407,(R (R Z5680 u100 100) u109 109),Z2407,Z2407⟩,⟨Z3375,(R Z6858 u4 4),Z3375,Z3375⟩⟩,⟨⟨(R u7 Z716 7),(R (R Z4742 u76 76) u107 107),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1734,Z5246,Z1734,Z1734⟩,⟨Z2612,(R (R Z5787 u56 56) u120 120),Z2612,Z2612⟩,⟨Z3575,(R Z6996 u28 28),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3860,Z7276,(R u65 Z63 65)⟩,⟨(R Z992 u28 28),(R (R Z4882 u76 76) u109 109),(R Z992 u28 28),(R Z992 u28 28)⟩,⟨(R u7 Z1993 7),(R (R (R Z5470 u56 56) u91 91) u120 120),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u117 Z2865 117),(R Z6726 u4 4),(R u117 Z2865 117),(R u117 Z2865 117)⟩⟩,⟨⟨(R u71 Z326 71),(R (R (R Z4177 u56 56) u84 84) u120 120),Z7559,(R u71 Z326 71)⟩,⟨Z1182,(R Z5013 u109 109),Z1182,Z1182⟩,⟨Z2242,Z5580,Z2242,Z2242⟩,⟨(R u62 (R u57 Z3130 57) 62),(R (R Z6796 u4 4) u28 28),(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨Z519,Z4526,(R Z7768 u28 28),Z519⟩,⟨Z1582,(R Z5141 u84 84),Z1582,Z1582⟩,⟨Z2459,Z5710,Z2459,Z2459⟩,⟨Z3433,(R Z6879 u4 4),Z3433,Z3433⟩⟩,⟨⟨Z771,(R Z4771 u76 76),Z771,Z771⟩,⟨Z1768,(R Z5269 u109 109),Z1768,Z1768⟩,⟨Z2645,(R Z5810 u107 107),Z2645,Z2645⟩,⟨Z3641,Z7049,Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3882,Z7375,(R u71 (R u65 Z126 65) 71)⟩,⟨Z1076,(R Z4911 u84 84),Z1076,Z1076⟩,⟨Z2032,(R Z5492 u91 91),Z2032,Z2032⟩,⟨(R u121 Z2949 121),(R Z6744 u4 4),(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u71 Z363 71),(R (R Z4244 u56 56) u120 120),Z7615,(R u71 Z363 71)⟩,⟨(R u57 Z1248 57),Z5036,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2258,(R (R (R Z5629 u56 56) u109 109) u120 120),Z2258,Z2258⟩,⟨Z3245,(R Z6815 u4 4),Z3245,Z3245⟩⟩,⟨⟨Z620,(R Z4604 u107 107),Z7817,Z620⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R Z5165 u84 84) u109 109),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨Z2507,(R Z5731 u109 109),Z2507,Z2507⟩,⟨Z3475,Z6898,Z3475,Z3475⟩⟩,⟨⟨(R u1 Z827 1),(R (R Z4807 u76 76) u91 91),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1821,Z5296,Z1821,Z1821⟩,⟨Z2668,(R (R Z5844 u56 56) u120 120),Z2668,Z2668⟩,⟨Z3694,(R Z7085 u28 28),Z3694,Z3694⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R (R Z4014 u76 76) u107 107),(R Z7442 u80 80),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1106,(R Z4953 u91 91),Z1106,Z1106⟩,⟨(R u57 Z2086 57),(R (R Z5518 u56 56) u120 120),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u57 Z3020 57),(R Z6760 u4 4),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4343 u91 91),Z7710,(R u65 Z421 65)⟩,⟨(R Z1366 u28 28),(R (R (R Z5070 u56 56) u84 84) u120 120),(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨Z2319,(R Z5658 u100 100),Z2319,Z2319⟩,⟨(R u126 Z3303 126),(R (R Z6839 u4 4) u28 28),(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨Z665,Z4686,Z665,Z665⟩,⟨(R u65 Z1689 65),(R Z5212 u91 91),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2579,(R Z5759 u107 107),Z2579,Z2579⟩,⟨Z3530,(R Z6938 u80 80),Z3530,Z3530⟩⟩,⟨⟨(R u26 Z879 26),(R Z4837 u76 76),(R u26 Z879 26),(R u26 Z879 26)⟩,⟨(R u117 Z1900 117),(R (R (R Z5428 u56 56) u91 91) u120 120),(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R (R Z2716 u84 84) u100 100),(R Z5998 u4 4),(R (R Z2716 u84 84) u100 100),(R (R Z2716 u84 84) u100 100)⟩,⟨Z3750,Z7146,Z3750,Z3750⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3758,Z7156,(R u1 Z16 1)⟩,⟨Z909,(R (R Z4843 u76 76) u100 100),Z909,Z909⟩,⟨Z1927,(R (R Z5434 u91 91) u107 107),Z1927,Z1927⟩,⟨(R u117 Z2755 117),Z6030,(R u117 Z2755 117),(R u117 Z2755 117)⟩⟩,⟨⟨Z269,(R Z4032 u76 76),(R Z7456 u80 80),Z269⟩,⟨Z1121,(R Z4959 u91 91),Z1121,Z1121⟩,⟨(R u121 Z2117 121),(R Z5525 u100 100),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u57 Z3031 57),(R Z6765 u4 4),(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R u65 Z430 65),(R (R (R Z4358 u56 56) u91 91) u120 120),Z7725,(R u65 Z430 65)⟩,⟨(R (R (R Z1445 u76 76) u84 84) u91 91),(R (R (R Z5090 u84 84) u91 91) u100 100),(R (R (R Z1445 u76 76) u84 84) u91 91),(R (R (R Z1445 u76 76) u84 84) u91 91)⟩,⟨(R u62 Z2356 62),(R Z5666 u100 100),(R u62 Z2356 62),(R u62 Z2356 62)⟩,⟨Z3321,(R (R Z6844 u4 4) u28 28),Z3321,Z3321⟩⟩,⟨⟨Z683,(R (R Z4723 u56 56) u120 120),Z683,Z683⟩,⟨(R u65 Z1700 65),(R (R (R Z5219 u56 56) u91 91) u120 120),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R Z2586 u58 58),(R Z5766 u109 109),(R Z2586 u58 58),(R Z2586 u58 58)⟩,⟨Z3547,Z6957,Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3821,Z7240,(R u65 Z32 65)⟩,⟨Z943,(R Z4866 u76 76),Z943,Z943⟩,⟨(R Z1972 u110 110),(R (R Z5455 u91 91) u107 107),(R Z1972 u110 110),(R Z1972 u110 110)⟩,⟨(R u126 Z2815 126),Z6683,(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨(R u7 Z304 7),(R (R Z4130 u84 84) u91 91),(R Z7526 u28 28),(R u7 Z304 7)⟩,⟨(R u7 Z1149 7),(R Z4995 u100 100),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2186,(R Z5552 u107 107),Z2186,Z2186⟩,⟨Z3107,(R (R (R Z6783 u4 4) u28 28) u80 80),Z3107,Z3107⟩⟩,⟨⟨Z493,(R (R Z4483 u100 100) u109 109),(R Z7751 u28 28),Z493⟩,⟨(R (R Z1498 u94 94) u125 125),(R Z5120 u84 84),(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,⟨Z2426,(R Z5688 u100 100),Z2426,Z2426⟩,⟨Z3385,(R Z6864 u4 4),Z3385,Z3385⟩⟩,⟨⟨(R u7 Z725 7),(R (R (R Z4748 u56 56) u76 76) u120 120),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1755,(R (R (R Z5255 u56 56) u100 100) u120 120),Z1755,Z1755⟩,⟨Z2626,(R (R (R (R Z5793 u56 56) u107 107) u109 109) u120 120),Z2626,Z2626⟩,⟨Z3593,Z7017,Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3866,(R Z7294 u80 80),(R u65 Z68 65)⟩,⟨(R Z1046 u53 53),(R Z4888 u76 76),(R Z1046 u53 53),(R Z1046 u53 53)⟩,⟨(R u71 Z2010 71),(R (R Z5475 u91 91) u107 107),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u57 Z2938 57),(R (R Z6733 u4 4) u80 80),(R u57 Z2938 57),(R u57 Z2938 57)⟩⟩,⟨⟨(R u71 Z331 71),(R Z4186 u84 84),(R Z7589 u28 28),(R u71 Z331 71)⟩,⟨(R Z1207 u56 56),Z5020,(R Z1207 u56 56),(R Z1207 u56 56)⟩,⟨Z2247,(R (R (R Z5595 u56 56) u100 100) u120 120),Z2247,Z2247⟩,⟨(R (R u62 (R (R Z3194 u30 30) u58 58) 62) u64 64),(R Z6803 u4 4),(R (R u62 (R (R Z3194 u30 30) u58 58) 62) u64 64),(R (R u62 (R (R Z3194 u30 30) u58 58) 62) u64 64)⟩⟩,⟨⟨Z547,(R (R Z4543 u56 56) u120 120),Z7792,Z547⟩,⟨Z1595,(R (R Z5149 u84 84) u109 109),Z1595,Z1595⟩,⟨(R Z2477 u64 64),Z5716,(R Z2477 u64 64),(R Z2477 u64 64)⟩,⟨Z3446,Z6887,Z3446,Z3446⟩⟩,⟨⟨Z780,(R (R Z4776 u76 76) u109 109),Z780,Z780⟩,⟨Z1788,(R (R Z5277 u107 107) u109 109),Z1788,Z1788⟩,⟨Z2652,(R Z5818 u109 109),Z2652,Z2652⟩,⟨Z3649,Z7060,Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R (R (R Z191 u76 76) u84 84) u100 100),(R Z3903 u84 84),(R Z7407 u80 80),(R (R (R Z191 u76 76) u84 84) u100 100)⟩,⟨Z1086,(R (R (R Z4918 u56 56) u84 84) u120 120),Z1086,Z1086⟩,⟨(R Z2053 u56 56),(R (R (R Z5500 u56 56) u91 91) u120 120),(R Z2053 u56 56),(R Z2053 u56 56)⟩,⟨(R u121 Z2956 121),(R (R Z6749 u4 4) u80 80),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R Z386 u80 80),(R Z4326 u91 91),(R Z7648 u28 28),(R Z386 u80 80)⟩,⟨(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58),Z5046,(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58)⟩,⟨Z2265,Z5642,Z2265,Z2265⟩,⟨Z3256,(R Z6823 u4 4),Z3256,Z3256⟩⟩,⟨⟨Z631,(R Z4627 u109 109),Z7830,Z631⟩,⟨(R (R Z1653 u80 80) u94 94),(R Z5176 u84 84),(R (R Z1653 u80 80) u94 94),(R (R Z1653 u80 80) u94 94)⟩,⟨(R u121 Z2541 121),(R (R Z5740 u56 56) u120 120),(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3505,Z6918,Z3505,Z3505⟩⟩,⟨⟨(R u65 Z849 65),(R Z4815 u76 76),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1830,(R (R Z5304 u56 56) u120 120),Z1830,Z1830⟩,⟨Z2676,(R (R Z5854 u56 56) u120 120),Z2676,Z2676⟩,⟨Z3712,Z7099,Z3712,Z3712⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3763,Z7165,(R u65 Z20 65)⟩,⟨(R (R Z914 u84 84) u90 90),(R Z4849 u76 76),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨Z1937,(R (R (R Z5440 u56 56) u91 91) u120 120),Z1937,Z1937⟩,⟨(R (R u117 Z2766 117) u125 125),(R Z6130 u28 28),(R (R u117 Z2766 117) u125 125),(R (R u117 Z2766 117) u125 125)⟩⟩,⟨⟨Z288,(R Z4064 u91 91),(R Z7479 u80 80),Z288⟩,⟨(R Z1127 u94 94),Z4966,(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨Z2151,(R Z5530 u100 100),Z2151,Z2151⟩,⟨(R u121 Z3045 121),(R (R Z6769 u4 4) u28 28),(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨(R u26 Z452 26),(R Z4386 u107 107),(R Z7736 u28 28),(R u26 Z452 26)⟩,⟨Z1461,(R (R Z5096 u84 84) u91 91),Z1461,Z1461⟩,⟨(R u62 Z2364 62),(R Z5671 u100 100),(R u62 Z2364 62),(R u62 Z2364 62)⟩,⟨Z3328,(R Z6848 u4 4),Z3328,Z3328⟩⟩,⟨⟨(R (R Z703 u94 94) u110 110),(R (R Z4733 u76 76) u84 84),(R (R Z703 u94 94) u110 110),(R (R Z703 u94 94) u110 110)⟩,⟨Z1706,Z5228,Z1706,Z1706⟩,⟨Z2599,(R (R Z5771 u56 56) u120 120),Z2599,Z2599⟩,⟨Z3564,(R Z6972 u28 28),Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3830,(R Z7252 u28 28),(R u1 Z40 1)⟩,⟨(R (R Z967 u84 84) u91 91),(R (R Z4870 u76 76) u107 107),(R (R Z967 u84 84) u91 91),(R (R Z967 u84 84) u91 91)⟩,⟨Z1977,(R Z5459 u91 91),Z1977,Z1977⟩,⟨Z2842,(R (R Z6716 u4 4) u80 80),Z2842,Z2842⟩⟩,⟨⟨(R u71 Z318 71),(R Z4147 u84 84),Z7541,(R u71 Z318 71)⟩,⟨(R u71 Z1165 71),(R Z5003 u107 107),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2196,(R (R (R Z5563 u56 56) u109 109) u120 120),Z2196,Z2196⟩,⟨Z3117,(R (R Z6788 u4 4) u80 80),Z3117,Z3117⟩⟩,⟨⟨Z500,(R (R (R Z4501 u56 56) u100 100) u120 120),(R Z7759 u28 28),Z500⟩,⟨Z1559,(R (R Z5128 u84 84) u100 100),Z1559,Z1559⟩,⟨(R (R Z2448 u107 107) u109 109),(R (R (R Z5695 u56 56) u100 100) u120 120),(R (R Z2448 u107 107) u109 109),(R (R Z2448 u107 107) u109 109)⟩,⟨Z3412,(R Z6869 u4 4),Z3412,Z3412⟩⟩,⟨⟨(R u71 Z748 71),(R (R Z4755 u76 76) u84 84),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R Z1759 u100 100),(R Z5260 u109 109),(R Z1759 u100 100),(R Z1759 u100 100)⟩,⟨Z2633,(R (R (R Z5799 u56 56) u107 107) u120 120),Z2633,Z2633⟩,⟨Z3614,Z7032,Z3614,Z3614⟩⟩⟩,⟨⟨⟨Z87,Z3875,(R Z7302 u80 80),Z87⟩,⟨Z1054,(R (R (R Z4901 u56 56) u76 76) u120 120),Z1054,Z1054⟩,⟨(R u71 Z2018 71),(R (R Z5480 u91 91) u107 107),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u57 Z2942 57),(R Z6737 u4 4),(R u57 Z2942 57),(R u57 Z2942 57)⟩⟩,⟨⟨(R u7 Z336 7),Z4215,(R Z7593 u28 28),(R u7 Z336 7)⟩,⟨(R (R Z1230 u84 84) u120 120),(R (R (R Z5026 u56 56) u107 107) u120 120),(R (R Z1230 u84 84) u120 120),(R (R Z1230 u84 84) u120 120)⟩,⟨Z2251,Z5607,Z2251,Z2251⟩,⟨(R u126 (R (R (R Z3210 u94 94) u110 110) u125 125) 126),(R (R Z6808 u4 4) u28 28),(R u126 (R (R (R Z3210 u94 94) u110 110) u125 125) 126),(R u126 (R (R (R Z3210 u94 94) u110 110) u125 125) 126)⟩⟩,⟨⟨(R Z569 u28 28),(R (R Z4578 u56 56) u120 120),Z7806,(R Z569 u28 28)⟩,⟨Z1603,(R (R (R Z5154 u56 56) u84 84) u120 120),Z1603,Z1603⟩,⟨Z2488,(R (R (R Z5722 u56 56) u107 107) u120 120),Z2488,Z2488⟩,⟨Z3456,(R Z6891 u28 28),Z3456,Z3456⟩⟩,⟨⟨Z784,(R (R Z4799 u76 76) u91 91),Z784,Z784⟩,⟨(R (R Z1813 u100 100) u107 107),(R Z5284 u107 107),(R (R Z1813 u100 100) u107 107),(R (R Z1813 u100 100) u107 107)⟩,⟨Z2660,(R Z5827 u109 109),Z2660,Z2660⟩,⟨Z3663,(R Z7069 u80 80),Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z3978 u76 76) u84 84),(R Z7416 u80 80),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1095,Z4926,Z1095,Z1095⟩,⟨Z2071,(R Z5508 u91 91),Z2071,Z2071⟩,⟨(R u121 Z2963 121),(R Z6753 u4 4),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u1 Z395 1),(R (R Z4334 u91 91) u107 107),(R Z7690 u28 28),(R u1 Z395 1)⟩,⟨Z1355,(R (R Z5058 u84 84) u91 91),Z1355,Z1355⟩,⟨(R (R Z2291 u76 76) u107 107),(R (R Z5651 u56 56) u120 120),(R (R Z2291 u76 76) u107 107),(R (R Z2291 u76 76) u107 107)⟩,⟨(R Z3260 u125 125),(R Z6827 u4 4),(R Z3260 u125 125),(R Z3260 u125 125)⟩⟩,⟨⟨(R Z650 u109 109),(R (R Z4662 u56 56) u120 120),Z7849,(R Z650 u109 109)⟩,⟨(R (R Z1658 u80 80) u94 94),(R (R (R Z5184 u56 56) u84 84) u120 120),(R (R Z1658 u80 80) u94 94),(R (R Z1658 u80 80) u94 94)⟩,⟨(R u121 Z2548 121),(R (R Z5751 u56 56) u120 120),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3517,Z6924,Z3517,Z3517⟩⟩,⟨⟨(R u65 Z856 65),(R (R (R Z4823 u56 56) u76 76) u120 120),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R Z1844 u4 4),(R (R Z5419 u91 91) u100 100),(R Z1844 u4 4),(R Z1844 u4 4)⟩,⟨Z2686,(R (R Z5867 u56 56) u120 120),Z2686,Z2686⟩,⟨Z3719,Z7124,Z3719,Z3719⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3780,(R Z7189 u80 80),(R u65 Z24 65)⟩,⟨Z919,(R (R (R Z4856 u56 56) u76 76) u120 120),Z919,Z919⟩,⟨Z1954,(R (R Z5444 u91 91) u100 100),Z1954,Z1954⟩,⟨(R (R u117 Z2771 117) u125 125),Z6359,(R (R u117 Z2771 117) u125 125),(R (R u117 Z2771 117) u125 125)⟩⟩,⟨⟨Z292,Z4078,(R Z7502 u28 28),Z292⟩,⟨(R u7 Z1135 7),Z4981,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R Z2161 u58 58),(R Z5534 u109 109),(R Z2161 u58 58),(R Z2161 u58 58)⟩,⟨Z3071,(R Z6774 u4 4),Z3071,Z3071⟩⟩,⟨⟨Z462,(R (R Z4411 u56 56) u120 120),(R Z7741 u28 28),Z462⟩,⟨(R Z1472 u30 30),(R (R Z5101 u84 84) u91 91),(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨Z2401,(R (R (R (R Z5677 u56 56) u100 100) u107 107) u120 120),Z2401,Z2401⟩,⟨Z3341,(R Z6854 u4 4),Z3341,Z3341⟩⟩,⟨⟨(R u7 Z710 7),(R (R Z4739 u76 76) u100 100),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1725,Z5236,Z1725,Z1725⟩,⟨Z2608,Z5778,Z2608,Z2608⟩,⟨Z3570,(R Z6992 u28 28),Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3854,Z7262,(R u1 Z44 1)⟩,⟨Z974,(R (R Z4876 u76 76) u109 109),Z974,Z974⟩,⟨(R u7 Z1987 7),(R (R Z5465 u91 91) u109 109),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u117 Z2862 117),(R Z6720 u4 4),(R u117 Z2862 117),(R u117 Z2862 117)⟩⟩,⟨⟨(R u71 Z322 71),(R Z4163 u84 84),Z7548,(R u71 Z322 71)⟩,⟨(R u71 Z1172 71),Z5007,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2209,Z5571,Z2209,Z2209⟩,⟨Z3121,(R Z6793 u4 4),Z3121,Z3121⟩⟩,⟨⟨Z514,Z4515,(R Z7764 u28 28),Z514⟩,⟨Z1572,(R (R Z5136 u84 84) u100 100),Z1572,Z1572⟩,⟨(R Z2452 u107 107),(R (R (R Z5705 u56 56) u100 100) u120 120),(R Z2452 u107 107),(R Z2452 u107 107)⟩,⟨Z3425,(R Z6875 u4 4),Z3425,Z3425⟩⟩,⟨⟨Z761,(R (R Z4761 u76 76) u84 84),Z761,Z761⟩,⟨Z1763,Z5266,Z1763,Z1763⟩,⟨Z2642,(R Z5806 u107 107),Z2642,Z2642⟩,⟨Z3619,(R Z7043 u28 28),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3879,(R Z7353 u28 28),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u117 Z1064 117),(R Z4907 u84 84),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R u71 Z2023 71),(R Z5488 u91 91),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u57 Z2946 57),(R Z6741 u4 4),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u7 Z343 7),Z4227,Z7608,(R u7 Z343 7)⟩,⟨Z1235,(R Z5030 u109 109),Z1235,Z1235⟩,⟨Z2255,(R (R Z5617 u107 107) u109 109),Z2255,Z2255⟩,⟨(R Z3233 u64 64),(R Z6812 u4 4),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨Z599,(R (R Z4592 u107 107) u109 109),Z7812,Z599⟩,⟨Z1614,(R (R (R (R Z5162 u56 56) u84 84) u107 107) u120 120),Z1614,Z1614⟩,⟨(R (R Z2503 u80 80) u110 110),(R Z5726 u109 109),(R (R Z2503 u80 80) u110 110),(R (R Z2503 u80 80) u110 110)⟩,⟨Z3471,Z6895,Z3471,Z3471⟩⟩,⟨⟨(R u1 Z821 1),(R (R (R Z4804 u76 76) u91 91) u107 107),(R u1 Z821 1),(R u1 Z821 1)⟩,⟨(R Z1817 u107 107),Z5292,(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨Z2664,(R (R (R Z5836 u56 56) u109 109) u120 120),Z2664,Z2664⟩,⟨Z3689,(R Z7077 u80 80),Z3689,Z3689⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4006 u76 76),(R Z7437 u80 80),(R u71 (R u65 Z221 65) 71)⟩,⟨(R Z1102 u30 30),Z4931,(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨(R (R Z2081 u100 100) u120 120),Z5514,(R (R Z2081 u100 100) u120 120),(R (R Z2081 u100 100) u120 120)⟩,⟨(R u126 (R u121 Z2997 121) 126),(R Z6757 u4 4),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R u1 Z402 1),(R (R Z4339 u91 91) u109 109),(R Z7695 u28 28),(R u1 Z402 1)⟩,⟨(R Z1363 u28 28),(R Z5063 u84 84),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2310,(R (R Z5655 u100 100) u109 109),Z2310,Z2310⟩,⟨(R u126 Z3293 126),(R Z6834 u4 4),(R u126 Z3293 126),(R u126 Z3293 126)⟩⟩,⟨⟨Z654,(R (R Z4681 u56 56) u120 120),Z654,Z654⟩,⟨(R u1 Z1674 1),(R Z5209 u91 91),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨Z2567,(R Z5755 u107 107),Z2567,Z2567⟩,⟨Z3524,(R Z6933 u80 80),Z3524,Z3524⟩⟩,⟨⟨(R u26 Z873 26),(R Z4832 u76 76),(R u26 Z873 26),(R u26 Z873 26)⟩,⟨Z1893,(R Z5424 u91 91),Z1893,Z1893⟩,⟨(R (R Z2713 u100 100) u120 120),(R Z5962 u4 4),(R (R Z2713 u100 100) u120 120),(R (R Z2713 u100 100) u120 120)⟩,⟨Z3735,(R Z7132 u28 28),Z3735,Z3735⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3793,Z7219,(R u65 Z28 65)⟩,⟨Z926,(R Z4861 u76 76),Z926,Z926⟩,⟨Z1963,(R (R Z5449 u91 91) u100 100),Z1963,Z1963⟩,⟨(R u62 Z2792 62),(R Z6563 u28 28),(R u62 Z2792 62),(R u62 Z2792 62)⟩⟩,⟨⟨Z296,Z4096,Z7518,Z296⟩,⟨(R u7 Z1143 7),Z4990,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2171,(R Z5543 u109 109),Z2171,Z2171⟩,⟨(R (R (R Z3097 u28 28) u58 58) u64 64),(R Z6778 u4 4),(R (R (R Z3097 u28 28) u58 58) u64 64),(R (R (R Z3097 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R (R Z489 u76 76) u90 90),(R (R Z4458 u56 56) u120 120),(R Z7745 u28 28),(R (R Z489 u76 76) u90 90)⟩,⟨Z1490,(R (R Z5106 u84 84) u107 107),Z1490,Z1490⟩,⟨Z2408,(R (R Z5681 u100 100) u109 109),Z2408,Z2408⟩,⟨Z3376,(R Z6859 u4 4),Z3376,Z3376⟩⟩,⟨⟨(R u7 Z719 7),(R (R Z4743 u76 76) u109 109),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1735,(R Z5247 u100 100),Z1735,Z1735⟩,⟨Z2613,Z5788,Z2613,Z2613⟩,⟨Z3578,(R Z6999 u28 28),Z3578,Z3578⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3861,Z7285,(R u65 Z64 65)⟩,⟨(R (R Z994 u4 4) u28 28),(R Z4883 u76 76),(R (R Z994 u4 4) u28 28),(R (R Z994 u4 4) u28 28)⟩,⟨(R u7 Z1995 7),(R Z5471 u91 91),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u117 Z2866 117),(R Z6727 u4 4),(R u117 Z2866 117),(R u117 Z2866 117)⟩⟩,⟨⟨(R u71 Z327 71),(R (R (R Z4178 u56 56) u84 84) u120 120),Z7561,(R u71 Z327 71)⟩,⟨Z1193,Z5014,Z1193,Z1193⟩,⟨Z2243,(R (R Z5584 u56 56) u120 120),Z2243,Z2243⟩,⟨(R u62 (R u57 Z3131 57) 62),(R Z6798 u4 4),(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨(R (R Z540 u76 76) u91 91),Z4527,Z7774,(R (R Z540 u76 76) u91 91)⟩,⟨Z1583,(R Z5142 u84 84),Z1583,Z1583⟩,⟨Z2461,Z5711,Z2461,Z2461⟩,⟨Z3437,(R Z6881 u4 4),Z3437,Z3437⟩⟩,⟨⟨Z772,(R (R Z4772 u76 76) u100 100),Z772,Z772⟩,⟨Z1770,Z5270,Z1770,Z1770⟩,⟨Z2646,(R (R (R Z5814 u56 56) u107 107) u120 120),Z2646,Z2646⟩,⟨Z3642,Z7050,Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3883,Z7393,(R u71 (R u65 Z127 65) 71)⟩,⟨Z1077,(R (R Z4912 u84 84) u107 107),Z1077,Z1077⟩,⟨Z2041,(R Z5493 u91 91),Z2041,Z2041⟩,⟨(R u121 Z2951 121),(R Z6745 u4 4),(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u71 Z364 71),(R Z4315 u91 91),Z7623,(R u71 Z364 71)⟩,⟨(R u57 Z1251 57),Z5037,(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨Z2259,Z5633,Z2259,Z2259⟩,⟨Z3246,(R Z6816 u4 4),Z3246,Z3246⟩⟩,⟨⟨Z621,(R (R (R Z4610 u56 56) u107 107) u120 120),Z7823,Z621⟩,⟨Z1637,(R (R (R (R Z5169 u56 56) u84 84) u109 109) u120 120),Z1637,Z1637⟩,⟨(R u57 Z2509 57),Z5732,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3495,Z6899,Z3495,Z3495⟩⟩,⟨⟨(R u65 Z840 65),(R (R Z4808 u76 76) u91 91),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1823,Z5297,Z1823,Z1823⟩,⟨Z2669,Z5846,Z2669,Z2669⟩,⟨Z3696,Z7087,Z3696,Z3696⟩⟩⟩,⟨⟨⟨Z247,(R (R Z4018 u76 76) u109 109),(R (R Z7446 u28 28) u80 80),Z247⟩,⟨Z1108,(R Z4955 u91 91),Z1108,Z1108⟩,⟨(R u57 Z2089 57),Z5519,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u57 Z3021 57),(R Z6761 u4 4),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4344 u91 91),Z7713,(R u65 Z422 65)⟩,⟨(R (R (R (R Z1441 u76 76) u84 84) u90 90) u91 91),(R Z5071 u84 84),(R (R (R (R Z1441 u76 76) u84 84) u90 90) u91 91),(R (R (R (R Z1441 u76 76) u84 84) u90 90) u91 91)⟩,⟨Z2320,(R (R (R Z5660 u56 56) u100 100) u120 120),Z2320,Z2320⟩,⟨(R u126 Z3306 126),(R (R Z6840 u4 4) u28 28),(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨Z667,(R (R Z4698 u56 56) u120 120),Z667,Z667⟩,⟨(R u65 Z1692 65),(R (R Z5213 u91 91) u107 107),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R Z2581 u58 58),(R Z5760 u107 107),(R Z2581 u58 58),(R Z2581 u58 58)⟩,⟨Z3531,(R Z6939 u80 80),Z3531,Z3531⟩⟩,⟨⟨(R u26 Z882 26),(R (R Z4838 u76 76) u100 100),(R u26 Z882 26),(R u26 Z882 26)⟩,⟨(R u117 Z1903 117),(R Z5429 u91 91),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R (R (R Z2717 u84 84) u100 100) u120 120),(R Z6002 u4 4),(R (R (R Z2717 u84 84) u100 100) u120 120),(R (R (R Z2717 u84 84) u100 100) u120 120)⟩,⟨Z3752,Z7147,Z3752,Z3752⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34584 ok34584)
