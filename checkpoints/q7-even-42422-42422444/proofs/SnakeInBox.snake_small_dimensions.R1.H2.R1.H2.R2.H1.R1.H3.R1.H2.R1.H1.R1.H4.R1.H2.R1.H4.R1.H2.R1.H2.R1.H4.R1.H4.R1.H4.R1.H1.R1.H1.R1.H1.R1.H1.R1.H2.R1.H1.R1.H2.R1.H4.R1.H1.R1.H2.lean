import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H4_R1_H1_R1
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
private def s35366 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3342661) (lf 1044936280029069354) (lf 57349)) (node (lf 6375858207) (lf 15435874315) (lf 6375858207) (lf 6375858207)) (node (lf 4899528773) (lf 119860189937736) (lf 4899528773) (lf 4899528773)) (node (lf 131407143526599) (lf 747674506507845644) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 79791760533807327459983364) (lf 3449251) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 90067113590792198824411146) (lf 85767544537116) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 121510062301381) (lf 1103492968507588616) (lf 121510062301381) (lf 121510062301381)) (node (lf 202317522337872) (lf 101165002129428) (lf 202317522337872) (lf 202317522337872))) (node (node (lf 1140957193) (lf 94567328546860) (lf 1140957193) (lf 1140957193)) (node (lf 12550824083) (lf 5637586996) (lf 12550824083) (lf 12550824083)) (node (lf 14698569875) (lf 127555697860712) (lf 14698569875) (lf 14698569875)) (node (lf 1941693) (lf 999900282413105174) (lf 1941693) (lf 1941693))) (node (node (lf 18143619751945) (lf 1144016568389681163) (lf 18143619751945) (lf 18143619751945)) (node (lf 1581121) (lf 126450683002934) (lf 1581121) (lf 1581121)) (node (lf 53332690034775) (lf 7453232278088559411208) (lf 53332690034775) (lf 53332690034775)) (node (lf 3195163) (lf 999903577189629984) (lf 3195163) (lf 3195163)))) (node (node (node (lf 1204357) (lf 3539277) (lf 936856486981271620) (lf 1204357)) (node (lf 87046201075363972919820312) (lf 83566508015640) (lf 87046201075363972919820312) (lf 87046201075363972919820312)) (node (lf 5436416009) (lf 139651667968076) (lf 5436416009) (lf 5436416009)) (node (lf 991337) (lf 7010528436916257636364) (lf 991337) (lf 991337))) (node (node (lf 1663115) (lf 3473791) (lf 1663115) (lf 1663115)) (node (lf 1351139264859291684) (lf 105563585773596) (lf 1351139264859291684) (lf 1351139264859291684)) (node (lf 6376005711) (lf 1103473178103300116) (lf 6376005711) (lf 6376005711)) (node (lf 2007219) (lf 7453232284685629177876) (lf 2007219) (lf 2007219))) (node (node (lf 3422740499) (lf 102258474123275) (lf 3422740499) (lf 3422740499)) (node (lf 34638576050203) (lf 109956934729780) (lf 34638576050203) (lf 34638576050203)) (node (lf 6510272585) (lf 1103509466953613406) (lf 6510272585) (lf 6510272585)) (node (lf 1153061708849987774) (lf 891797393312579610) (lf 1153061708849987774) (lf 1153061708849987774))) (node (node (lf 85232590831888008332066826) (lf 1117002667811340360) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 6644359235) (lf 8265042167208377647162) (lf 6644359235) (lf 6644359235)) (node (lf 140202833862863) (lf 8191237149027105013768) (lf 140202833862863) (lf 140202833862863)) (node (lf 3211559) (lf 7453250307880231714852) (lf 3211559) (lf 3211559)))) (node (node (node (lf 1409359877) (lf 3440987) (lf 1071978769453793374) (lf 1409359877)) (node (lf 15235113123) (lf 9371810764144247308312) (lf 15235113123) (lf 15235113123)) (node (lf 1044945627757707400) (lf 14630469718) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 130857723248842) (lf 7674737324360576057356) (lf 130857723248842) (lf 130857723248842))) (node (node (lf 6346382602072256233604) (lf 83571944112152) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 1433647) (lf 1116978477548617756) (lf 1433647) (lf 1433647)) (node (lf 16040714439) (lf 936833392740794394) (lf 16040714439) (lf 16040714439)) (node (lf 8121147479) (lf 7674728321559367811092) (lf 8121147479) (lf 8121147479))) (node (node (lf 46732801155093) (lf 105557411676171) (lf 46732801155093) (lf 46732801155093)) (node (lf 855786745484361882) (lf 126450683002932) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 12691900401952093700120) (lf 7674512142180183867400) (lf 12691900401952093700120) (lf 12691900401952093700120)) (node (lf 3482023) (lf 909828290133966874) (lf 3482023) (lf 3482023))) (node (node (lf 8043618171440365453450) (lf 688139) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 11953832472922519257092) (lf 139650460008506) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 123710025212113) (lf 6124985642184786214924) (lf 123710025212113) (lf 123710025212113)) (node (lf 3522861) (lf 828755801064947750) (lf 3522861) (lf 3522861)))) (node (node (node (lf 11074183301) (lf 3162479) (lf 7674755370644922777670) (lf 11074183301)) (node (lf 127005338427555) (lf 1035911484024733720) (lf 127005338427555) (lf 127005338427555)) (node (lf 1679437) (lf 126458870415456) (lf 1679437) (lf 1679437)) (node (lf 8523735087) (lf 828744804740546580) (lf 8523735087) (lf 8523735087))) (node (node (lf 1187979) (lf 85771235541020) (lf 1187979) (lf 1187979)) (node (lf 16040583343) (lf 105564659515436) (lf 16040583343) (lf 16040583343)) (node (lf 123709085556881) (lf 1103503965503078436) (lf 123709085556881) (lf 123709085556881)) (node (lf 1153058410315284664) (lf 101165136347158) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 84022336846697872777953286) (lf 139647037456438) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 96111964126363120197550110) (lf 105558888153142) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 122610245066907) (lf 8191047997842755108872) (lf 122610245066907) (lf 122610245066907)) (node (lf 3260687) (lf 101166210138144) (lf 3260687) (lf 3260687))) (node (node (lf 846763051944411276) (lf 139646433148939) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 56630687948871) (lf 126456722931776) (lf 56630687948871) (lf 56630687948871)) (node (lf 61029942616135) (lf 7674521151578461880332) (lf 61029942616135) (lf 61029942616135)) (node (lf 3244351) (lf 7453376409769309945894) (lf 3244351) (lf 3244351))))) (node (node (node (node (lf 548869) (lf 3260743) (lf 7674755355251759988778) (lf 548869)) (node (lf 12819095703) (lf 16644137080) (lf 12819095703) (lf 12819095703)) (node (lf 57729796874311) (lf 9371954905720602493000) (lf 57729796874311) (lf 57729796874311)) (node (lf 9076870068535266394278) (lf 891789696731185164) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 7379382255801213173892) (lf 3219847) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 102816082665643) (lf 1144000075715215388) (lf 102816082665643) (lf 102816082665643)) (node (lf 130306155323533) (lf 936823497538797576) (lf 130306155323533) (lf 130306155323533)) (node (lf 1007735) (lf 909808493555613716) (lf 1007735) (lf 1007735))) (node (node (lf 5435957257) (lf 837764098019508268) (lf 5435957257) (lf 5435957257)) (node (lf 1387172460461588500) (lf 864793387331960884) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 5839151175) (lf 1103490773510832196) (lf 5839151175) (lf 5839151175)) (node (lf 69826438225983) (lf 7305793441184017317910) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 84122774184073) (lf 105558888153099) (lf 84122774184073) (lf 84122774184073)) (node (lf 106115691421881) (lf 15033172022) (lf 106115691421881) (lf 106115691421881)) (node (lf 52232909938767) (lf 855785093397463048) (lf 52232909938767) (lf 52232909938767)) (node (lf 3326235) (lf 909835981346619424) (lf 3326235) (lf 3326235)))) (node (node (node (lf 1204359) (lf 3260753) (lf 936857586492899398) (lf 1204359)) (node (lf 2617548835) (lf 837753097467379736) (lf 2617548835) (lf 2617548835)) (node (lf 128106595147973) (lf 136347495612500) (lf 128106595147973) (lf 128106595147973)) (node (lf 16644907238) (lf 8560054939110678544396) (lf 16644907238) (lf 16644907238))) (node (node (lf 80999653353768227677749252) (lf 702645113813434392) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 12684992683) (lf 900805693153017884) (lf 12684992683) (lf 12684992683)) (node (lf 7449731147) (lf 1103472078725873686) (lf 7449731147) (lf 7449731147)) (node (lf 1859795) (lf 7453250299084138692628) (lf 1859795) (lf 1859795))) (node (node (lf 10403094675) (lf 5637570571) (lf 10403094675) (lf 10403094675)) (node (lf 11585104751532957843482) (lf 1117002666804314164) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 5839069209) (lf 630578716770140168) (lf 5839069209) (lf 5839069209)) (node (lf 17249067201) (lf 828752501724708890) (lf 17249067201) (lf 17249067201))) (node (node (lf 102815008792731) (lf 1008918473160097803) (lf 102815008792731) (lf 102815008792731)) (node (lf 14161584323) (lf 102260353433658) (lf 14161584323) (lf 14161584323)) (node (lf 1144037465621479630) (lf 8191246156226359771144) (lf 1144037465621479630) (lf 1144037465621479630)) (node (lf 3408169) (lf 936849888569327652) (lf 3408169) (lf 3408169)))) (node (node (node (lf 2483134469) (lf 3162463) (lf 7453376422963449479230) (lf 2483134469)) (node (lf 3557138469) (lf 109961363914776) (lf 3557138469) (lf 3557138469)) (node (lf 50033081294923) (lf 1117015860944044118) (lf 50033081294923) (lf 50033081294923)) (node (lf 130857051963562) (lf 7674755338759085572108) (lf 130857051963562) (lf 130857051963562))) (node (node (lf 139275) (lf 1008889888743620632) (lf 139275) (lf 139275)) (node (lf 4228243495) (lf 9150593952646429409308) (lf 4228243495) (lf 4228243495)) (node (lf 53331750412365) (lf 16443179040) (lf 53331750412365) (lf 53331750412365)) (node (lf 8523800631) (lf 8191264177221939052564) (lf 8523800631) (lf 8523800631))) (node (node (lf 83418980732527781374738436) (lf 9328820278) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 12953559213) (lf 1117012562409111604) (lf 12953559213) (lf 12953559213)) (node (lf 52232909840411) (lf 6051207670890045292552) (lf 52232909840411) (lf 52232909840411)) (node (lf 3227913) (lf 7453376403172240179226) (lf 3227913) (lf 3227913))) (node (node (lf 18143888236557) (lf 139646433132555) (lf 18143888236557) (lf 18143888236557)) (node (lf 112713432342661) (lf 1008911876090396736) (lf 112713432342661) (lf 112713432342661)) (node (lf 140752589668572) (lf 7231790286609372577804) (lf 140752589668572) (lf 140752589668572)) (node (lf 3473717) (lf 882806693175001126) (lf 3473717) (lf 3473717)))) (node (node (node (lf 1105927) (lf 3342703) (lf 8560226107782356140102) (lf 1105927)) (node (lf 126455515504774) (lf 9371927857734559154200) (lf 126455515504774) (lf 126455515504774)) (node (lf 59928551710733) (lf 136354877866086) (lf 59928551710733) (lf 59928551710733)) (node (lf 16040911055) (lf 7674521155976508391444) (lf 16040911055) (lf 16040911055))) (node (node (lf 1695889) (lf 918820090991050763) (lf 1695889) (lf 1695889)) (node (lf 12886327468) (lf 11543412780) (lf 12886327468) (lf 12886327468)) (node (lf 941365585509941392) (lf 101166210834470) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 1007707) (lf 936831191234117654) (lf 1007707) (lf 1007707))) (node (node (lf 711652314142883974) (lf 918836583665713163) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 106115691405471) (lf 1035933474257109046) (lf 106115691405471) (lf 106115691405471)) (node (lf 999920078253867162) (lf 855758700152094728) (lf 999920078253867162) (lf 999920078253867162)) (node (lf 3178773) (lf 1044926379994693664) (lf 3178773) (lf 3178773))) (node (node (lf 8117414155484147122316) (lf 14630469643) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 98531217821735768226848774) (lf 112163608428616) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 61029808136231) (lf 6125012663782550487052) (lf 61029808136231) (lf 61029808136231)) (node (lf 3375425) (lf 8191264187117543702566) (lf 3375425) (lf 3375425))))) (node (node (node (node (lf 286731) (lf 3195211) (lf 882809992917844030) (lf 286731)) (node (lf 35736342732825) (lf 702645110525100056) (lf 35736342732825) (lf 35736342732825)) (node (lf 57729259986953) (lf 9150620998433449492552) (lf 57729259986953) (lf 57729259986953)) (node (lf 9076870067985174806694) (lf 6272640659568023879692) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 1138699) (lf 3441021) (lf 1138699) (lf 1138699)) (node (lf 12550774955) (lf 85767678771228) (lf 12550774955) (lf 12550774955)) (node (lf 8117504253868195217548) (lf 134699569905676) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 1007699) (lf 7305649324896429572116) (lf 1007699) (lf 1007699))) (node (node (lf 14026940557) (lf 94563771711499) (lf 14026940557) (lf 14026940557)) (node (lf 11437512780695877238806) (lf 1144016568389681204) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 5839052823) (lf 999907976779907142) (lf 5839052823) (lf 5839052823)) (node (lf 141304358887647) (lf 8781559988681230073878) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 84122707067016) (lf 1116998269764829248) (lf 84122707067016) (lf 84122707067016)) (node (lf 12953559225) (lf 16643981366) (lf 12953559225) (lf 12953559225)) (node (lf 105785658228184424664186958) (lf 936849886690279432) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (node (lf 3473693) (lf 1044946171204288544) (lf 3473693) (lf 3473693)))) (node (node (node (lf 1335435) (lf 3408215) (lf 936859785516154954) (lf 1335435)) (node (lf 11208532131) (lf 1008889885857595416) (lf 11208532131) (lf 11208532131)) (node (lf 128106595147913) (lf 15033172052) (lf 128106595147913) (lf 128106595147913)) (node (lf 16040960227) (lf 909828289194442764) (lf 16040960227) (lf 16040960227))) (node (node (lf 95117487743109) (lf 83572212269080) (lf 95117487743109) (lf 95117487743109)) (node (lf 12684992677) (lf 1008892084881096732) (lf 12684992677) (lf 12684992677)) (node (lf 14027448523) (lf 936831193717538838) (lf 14027448523) (lf 14027448523)) (node (lf 2007157) (lf 936849887495585812) (lf 2007157) (lf 2007157))) (node (node (lf 12013723795) (lf 119852807651339) (lf 12013723795) (lf 12013723795)) (node (lf 105016045559963) (lf 123151745450036) (lf 105016045559963) (lf 105016045559963)) (node (lf 6510256153) (lf 5682263782215928414216) (lf 6510256153) (lf 6510256153)) (node (lf 1157564758855778496) (lf 7305658335394219212826) (lf 1157564758855778496) (lf 1157564758855778496))) (node (node (lf 120409073885339) (lf 1144026463994478603) (lf 120409073885339) (lf 120409073885339)) (node (lf 15235342531) (lf 1144016568389894202) (lf 15235342531) (lf 15235342531)) (node (lf 1144037465621381278) (lf 8781559980984648679432) (lf 1144037465621381278) (lf 1144037465621381278)) (node (lf 3195179) (lf 7453340379872779288612) (lf 3195179) (lf 3195179)))) (node (node (node (lf 4630814725) (lf 3318163) (lf 8191264200311683235902) (lf 4630814725)) (node (lf 11074289796) (lf 1008889885857841176) (lf 11074289796) (lf 11074289796)) (node (lf 13893214411) (lf 17046683734) (lf 13893214411) (lf 13893214411)) (node (lf 7315497005) (lf 8191291194421656813580) (lf 7315497005) (lf 7315497005))) (node (node (lf 90119) (lf 1143997876691730439) (lf 90119) (lf 90119)) (node (lf 1433767) (lf 9371981903129110954012) (lf 1433767) (lf 1433767)) (node (lf 6510223437) (lf 114357061681184) (lf 6510223437) (lf 6510223437)) (node (lf 16712130791) (lf 8781587009179482718228) (lf 16712130791) (lf 16712130791))) (node (node (lf 702645114753925252) (lf 119852807667723) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 1564735) (lf 16643981364) (lf 1564735) (lf 1564735)) (node (lf 12765696389844702937114) (lf 7231799291609604079624) (lf 12765696389844702937114) (lf 12765696389844702937114)) (node (lf 3195149) (lf 8560199061995336056858) (lf 3195149) (lf 3195149))) (node (node (lf 1279038238836817932) (lf 123154362794070) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 109964384813188) (lf 981890277923536960) (lf 109964384813188) (lf 109964384813188)) (node (lf 1859683) (lf 8191020978444014092300) (lf 1859683) (lf 1859683)) (node (lf 3424567) (lf 999900283486847014) (lf 3424567) (lf 3424567)))) (node (node (node (lf 581639) (lf 3482023) (lf 8560289163674697580624) (lf 581639)) (node (lf 7046750217) (lf 9371954879332323426328) (lf 7046750217) (lf 7046750217)) (node (lf 12249124497688531386380) (lf 1103466580228128776) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 140203773452495) (lf 828747003763834900) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 1302663) (lf 85767678558219) (lf 1302663) (lf 1302663)) (node (lf 12886311056) (lf 119858310889516) (lf 12886311056) (lf 12886311056)) (node (lf 1728595) (lf 1103509463195516966) (lf 1728595) (lf 1728595)) (node (lf 2105589) (lf 7305658333195195957270) (lf 2105589) (lf 2105589))) (node (node (lf 86871553228934) (lf 102263641784378) (lf 86871553228934) (lf 86871553228934)) (node (lf 140200551866543) (lf 5772050486) (lf 140200551866543) (lf 140200551866543)) (node (lf 15101305051) (lf 1044909887320227848) (lf 15101305051) (lf 15101305051)) (node (lf 3326229) (lf 108863999754272) (lf 3326229) (lf 3326229))) (node (node (lf 2214846487) (lf 1144034161448697946) (lf 2214846487) (lf 2214846487)) (node (lf 127007486189767) (lf 1117002666804412488) (lf 127007486189767) (lf 127007486189767)) (node (lf 128108608643271) (lf 7231817308207136849932) (lf 128108608643271) (lf 128108608643271)) (node (lf 3506497) (lf 8560226090190170095654) (lf 3506497) (lf 3506497))))) (node (node (node (node (lf 548899) (lf 3375437) (lf 999903583229689918) (lf 548899)) (node (lf 53330676293661) (lf 9371648634557661675544) (lf 53330676293661) (lf 53330676293661)) (node (lf 7047028805) (lf 119860458373196) (lf 7047028805) (lf 7047028805)) (node (lf 860263) (lf 7674593209172499939340) (lf 860263) (lf 860263))) (node (node (lf 614411) (lf 3359103) (lf 614411) (lf 614411)) (node (lf 1417261) (lf 7379535384781250838556) (lf 1417261) (lf 1417261)) (node (lf 8707854109071898083468) (lf 1103490769752735756) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 111830139851395718072385586) (lf 8560027921910960783380) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 1204243) (lf 11543085067) (lf 1204243) (lf 1204243)) (node (lf 16644513944) (lf 12885426228) (lf 16644513944) (lf 16644513944)) (node (lf 6510272597) (lf 999910175803162698) (lf 6510272597) (lf 6510272597)) (node (lf 140204310257855) (lf 765696601867157530) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 101165338624136) (lf 109960223162440) (lf 101165338624136) (lf 101165338624136)) (node (lf 4765294659) (lf 105565599039546) (lf 4765294659) (lf 4765294659)) (node (lf 105785658223678075989245982) (lf 7674701293364533772296) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (node (lf 3211553) (lf 7453232293481722200100) (lf 3211553) (lf 3211553)))) (node (node (node (lf 1597603) (lf 3277145) (lf 999913478834339920) (lf 1597603)) (node (lf 11476983971) (lf 8264979098121896673304) (lf 11476983971) (lf 11476983971)) (node (lf 128107132035209) (lf 16643981396) (lf 128107132035209) (lf 128107132035209)) (node (lf 16040878283) (lf 7453340366678639755276) (lf 16040878283) (lf 16040878283))) (node (node (lf 95118293049477) (lf 837753102903230488) (lf 95118293049477) (lf 95118293049477)) (node (lf 15906218125) (lf 1144000075715477532) (lf 15906218125) (lf 15906218125)) (node (lf 13893198023) (lf 765696606900404250) (lf 13893198023) (lf 13893198023)) (node (lf 2040053) (lf 7453340371076686266388) (lf 2040053) (lf 2040053))) (node (node (lf 1220629) (lf 126453166161972) (lf 1220629) (lf 1220629)) (node (lf 855787295844221098) (lf 139646433132596) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 8120967241) (lf 7010429355525432049672) (lf 8120967241) (lf 8120967241)) (node (lf 3293443) (lf 828755800259641370) (lf 3293443) (lf 3293443))) (node (node (lf 120409073868947) (lf 119852807913479) (lf 120409073868947) (lf 120409073868947)) (node (lf 42336097181763) (lf 123157785346106) (lf 42336097181763) (lf 42336097181763)) (node (lf 6510338081) (lf 5534689831825006821388) (lf 6510338081) (lf 6510338081)) (node (lf 3375405) (lf 7674737337554715590692) (lf 3375405) (lf 3375405)))) (node (node (node (lf 13221568645) (lf 3514795) (lf 7674737355146901635140) (lf 13221568645)) (node (lf 3691372583) (lf 1143997876692221976) (lf 3691372583) (lf 3691372583)) (node (lf 13893198019) (lf 9150593986731289870426) (lf 13893198019) (lf 13893198019)) (node (lf 1957999) (lf 675621310113693716) (lf 1957999) (lf 1957999))) (node (node (lf 385055) (lf 85770967089180) (lf 385055) (lf 385055)) (node (lf 12819226795) (lf 94563771793452) (lf 12819226795) (lf 12819226795)) (node (lf 123709085573325) (lf 1103473179177041956) (lf 123709085573325) (lf 123709085573325)) (node (lf 136905775456441) (lf 7453178242589612261398) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 85771907383428) (lf 1105974) (lf 85771907383428) (lf 85771907383428)) (node (lf 69823350956087) (lf 102260353220662) (lf 69823350956087) (lf 69823350956087)) (node (lf 122610379350171) (lf 8191029983444245594120) (lf 122610379350171) (lf 122610379350171)) (node (lf 3326221) (lf 882795691481792544) (lf 3326221) (lf 3326221))) (node (node (lf 103914386186381) (lf 1138774) (lf 103914386186381) (lf 103914386186381)) (node (lf 43435608825923) (lf 9150566950839874437184) (lf 43435608825923) (lf 43435608825923)) (node (lf 1859779) (lf 675616912067182604) (lf 1859779) (lf 1859779)) (node (lf 3473723) (lf 7674701309857208188966) (lf 3473723) (lf 3473723)))) (node (node (node (lf 1630343) (lf 3252619) (lf 1630343) (lf 1630343)) (node (lf 162734700527624) (lf 94568469331996) (lf 162734700527624) (lf 162734700527624)) (node (lf 130306155323595) (lf 1103486371437723656) (lf 130306155323595) (lf 130306155323595)) (node (lf 7449944145) (lf 7453178241490100633620) (lf 7449944145) (lf 7449944145))) (node (node (lf 1695903) (lf 10469212171) (lf 1695903) (lf 1695903)) (node (lf 3959873587) (lf 139649520484396) (lf 3959873587) (lf 3959873587)) (node (lf 6107619411) (lf 134703329247300) (lf 6107619411) (lf 6107619411)) (node (lf 2007277) (lf 855785094336987158) (lf 2007277) (lf 2007277))) (node (node (lf 1677910037) (lf 1008908580172857402) (lf 1677910037) (lf 1677910037)) (node (lf 1144019871287689374) (lf 139646433132598) (lf 1144019871287689374) (lf 1144019871287689374)) (node (lf 15101304989) (lf 7674584199774221926408) (lf 15101304989) (lf 15101304989)) (node (lf 3277079) (lf 127555697704992) (lf 3277079) (lf 3277079))) (node (node (lf 4228112411) (lf 1117015861950873696) (lf 4228112411) (lf 4228112411)) (node (lf 1035941177416278150) (lf 13422477384) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 131407277777063) (lf 8191048000041778364428) (lf 131407277777063) (lf 131407277777063)) (node (lf 3178821) (lf 855785095679164458) (lf 3178821) (lf 3178821)))))) (node (node (node (node (node (lf 90117) (lf 3162439) (lf 7453340383171314171946) (lf 90117)) (node (lf 10671579287) (lf 16643981319) (lf 10671579287) (lf 10671579287)) (node (lf 57729259987013) (lf 9371927884122838220872) (lf 57729259987013) (lf 57729259987013)) (node (lf 135805726941383) (lf 101164465258508) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 110511187370117) (lf 3473785) (lf 110511187370117) (lf 110511187370117)) (node (lf 10994466657705893576714) (lf 85767678754844) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 130306155323589) (lf 909801899774525448) (lf 130306155323589) (lf 130306155323589)) (node (lf 202317388120144) (lf 855765297221861396) (lf 202317388120144) (lf 202317388120144))) (node (node (lf 2214731789) (lf 94561624227851) (lf 2214731789) (lf 2214731789)) (node (lf 102266595197074) (lf 5771804724) (lf 102266595197074) (lf 102266595197074)) (node (lf 119860928987282) (lf 134706147819630) (lf 119860928987282) (lf 119860928987282)) (node (lf 1810621) (lf 7305766419586253045782) (lf 1810621) (lf 1810621))) (node (node (lf 2214797333) (lf 918839882200645643) (lf 2214797333) (lf 2214797333)) (node (lf 21475369022) (lf 1008926169741606966) (lf 21475369022) (lf 21475369022)) (node (lf 53332690034767) (lf 7674593206973476683784) (lf 53332690034767) (lf 53332690034767)) (node (lf 3244315) (lf 1044939574134423584) (lf 3244315) (lf 3244315)))) (node (node (node (lf 1335429) (lf 3178833) (lf 999906881764573252) (lf 1335429)) (node (lf 87046201075363972919787536) (lf 10200973336) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 57729796874249) (lf 123151745466452) (lf 57729796874249) (lf 57729796874249)) (node (lf 860233) (lf 7305676342096147333132) (lf 860233) (lf 860233))) (node (node (lf 1155085) (lf 3506559) (lf 1155085) (lf 1155085)) (node (lf 1351139264859291660) (lf 9371810766343270563868) (lf 1351139264859291660) (lf 1351139264859291660)) (node (lf 7449747535) (lf 1103475377126588436) (lf 7449747535) (lf 7449747535)) (node (lf 2023651) (lf 7674593213570546450452) (lf 2023651) (lf 2023651))) (node (node (lf 5570256915) (lf 105557411659787) (lf 5570256915) (lf 5570256915)) (node (lf 32439015923739) (lf 1008916274136809524) (lf 32439015923739) (lf 32439015923739)) (node (lf 8120967255) (lf 1103512766159634536) (lf 8120967255) (lf 8120967255)) (node (lf 1153061708313116862) (lf 909811792090497050) (lf 1153061708313116862) (lf 1153061708313116862))) (node (node (lf 85232590957989897477251082) (lf 112155823800331) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 97322144410151951708749891) (lf 109963645616186) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (node (lf 140202833862815) (lf 8560172030501967134728) (lf 140202833862815) (lf 140202833862815)) (node (lf 3227943) (lf 855785095276511268) (lf 3227943) (lf 3227943)))) (node (node (node (lf 2483101701) (lf 3473755) (lf 1071984267011932264) (lf 2483101701)) (node (lf 8338730055520019054755) (lf 900803493995544600) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 1044949476249747592) (lf 1117012562409111638) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 130857723248810) (lf 8191246158425383026700) (lf 130857723248810) (lf 130857723248810))) (node (node (lf 7526974222789667537028) (lf 83572212547608) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 3154468903) (lf 119857237147676) (lf 3154468903) (lf 3154468903)) (node (lf 16040845519) (lf 1103509462390210586) (lf 16040845519) (lf 16040845519)) (node (lf 8121147447) (lf 7674737328758622568468) (lf 8121147447) (lf 8121147447))) (node (node (lf 46732801187861) (lf 112159514787894) (lf 46732801187861) (lf 46732801187861)) (node (lf 12953559227) (lf 136347495612468) (lf 12953559227) (lf 12953559227)) (node (lf 12691900407449786056728) (lf 8191020976244990836744) (lf 12691900407449786056728) (lf 12691900407449786056728)) (node (lf 3383707) (lf 936849887898239002) (lf 3383707) (lf 3383707))) (node (node (lf 8043618172539877081226) (lf 126452897726548) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 11953868501719538221060) (lf 9371981919621785370682) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 141302345490641) (lf 6272559594774731063308) (lf 141302345490641) (lf 141302345490641)) (node (lf 3375413) (lf 7453250308979743342630) (lf 3375413) (lf 3375413)))) (node (node (node (lf 13221666949) (lf 3211631) (lf 8191264204709729747014) (lf 13221666949)) (node (lf 95668720124038) (lf 1116976278525362200) (lf 95668720124038) (lf 95668720124038)) (node (lf 44535388921925) (lf 136354475212896) (lf 44535388921925) (lf 44535388921925)) (node (lf 69826438291535) (lf 7010438369321756573716) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 1187975) (lf 837755296490422283) (lf 1187975) (lf 1187975)) (node (lf 12953444525) (lf 109962706092076) (lf 12953444525) (lf 12953444525)) (node (lf 123709085524113) (lf 1103509463061299236) (lf 123709085524113) (lf 123709085524113)) (node (lf 1121531563521933496) (lf 855766396733489174) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 84023517438318590189256710) (lf 139646432886795) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 96114251527134608856825886) (lf 981890277923356726) (lf 96114251527134608856825886) (lf 96114251527134608856825886)) (node (lf 122610245001371) (lf 738665108095631368) (lf 122610245001371) (lf 122610245001371)) (node (lf 3293455) (lf 891803990382395424) (lf 3293455) (lf 3293455))) (node (node (lf 990878240020267148) (lf 139647305891926) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 98530627489893313900199942) (lf 136352327729216) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 61029942616103) (lf 8191029985643268849676) (lf 61029942616103) (lf 61029942616103)) (node (lf 3277119) (lf 7674737338654227218470) (lf 3277119) (lf 3277119))))) (node (node (node (node (lf 155655) (lf 3293511) (lf 8191264189316566958122) (lf 155655)) (node (lf 14966579351) (lf 17046683659) (lf 14966579351) (lf 14966579351)) (node (lf 44535120453641) (lf 126457259802696) (lf 44535120453641) (lf 44535120453641)) (node (lf 8781695141208057757862) (lf 909804095509102604) (lf 8781695141208057757862) (lf 8781695141208057757862))) (node (node (lf 900799099506311300) (lf 3375485) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 11745468587) (lf 837755296490635292) (lf 11745468587) (lf 11745468587)) (node (lf 121509793800333) (lf 1103509461182251016) (lf 121509793800333) (lf 121509793800333)) (node (lf 974947) (lf 936830091722489876) (lf 974947) (lf 974947))) (node (node (lf 5436088337) (lf 864785690750451723) (lf 5436088337) (lf 5436088337)) (node (lf 34638307581975) (lf 102260353220660) (lf 34638307581975) (lf 34638307581975)) (node (lf 6376054855) (lf 1103496271069052996) (lf 6376054855) (lf 6376054855)) (node (lf 14093884496544902529118) (lf 7674737329858134196246) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 101715094462613) (lf 981890277923356683) (lf 101715094462613) (lf 101715094462613)) (node (lf 12953575613) (lf 1117015860944044086) (lf 12953575613) (lf 12953575613)) (node (lf 69825364451415) (lf 882806691161735176) (lf 69825364451415) (lf 69825364451415)) (node (lf 3375389) (lf 936857579513495584) (lf 3375389) (lf 3375389)))) (node (node (node (lf 1335431) (lf 3342673) (lf 999907981276201030) (lf 1335431)) (node (lf 2885984291) (lf 864774695634255896) (lf 2885984291) (lf 2885984291)) (node (lf 110514274869385) (lf 139646433149012) (lf 110514274869385) (lf 110514274869385)) (node (lf 15638249672) (lf 8781415867995595816972) (lf 15638249672) (lf 15638249672))) (node (node (lf 81000833945388945089052676) (lf 702645114081869848) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 11611234445) (lf 109961632350236) (lf 11611234445) (lf 11611234445)) (node (lf 6375989319) (lf 134702523662358) (lf 6375989319) (lf 6375989319)) (node (lf 1859763) (lf 7674611227969055965204) (lf 1859763) (lf 1859763))) (node (node (lf 12013707411) (lf 9328820276) (lf 12013707411) (lf 12013707411)) (node (lf 11585104749883086422042) (lf 13690830900) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 8120885273) (lf 7453115184498247565320) (lf 8120885273) (lf 8120885273)) (node (lf 17249018081) (lf 7305649328194964455450) (lf 17249018081) (lf 17249018081))) (node (node (lf 120407194837147) (lf 13691314252) (lf 120407194837147) (lf 120407194837147)) (node (lf 15235326147) (lf 981886979388637242) (lf 15235326147) (lf 15235326147)) (node (lf 1008928926708908190) (lf 8560181037701221892104) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3457321) (lf 999900283352629284) (lf 3457321) (lf 3457321)))) (node (node (node (lf 4630618117) (lf 3211615) (lf 7674737351848366751806) (lf 4630618117)) (node (lf 94569074278532) (lf 9371846792941266337816) (lf 94569074278532) (lf 94569074278532)) (node (lf 99739700883462732043010058) (lf 1144037459110920278) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 1941613) (lf 8191264172823892541452) (lf 1941613) (lf 1941613))) (node (node (lf 253969) (lf 10201653272) (lf 253969) (lf 253969)) (node (lf 7449468967) (lf 126454307012636) (lf 7449468967) (lf 7449468967)) (node (lf 53331750412361) (lf 134702925594656) (lf 53331750412361) (lf 53331750412361)) (node (lf 7986798647) (lf 8781559987581718446100) (lf 7986798647) (lf 7986798647))) (node (node (lf 83418980840616371656237074) (lf 9060401206) (lf 83418980840616371656237074) (lf 83418980840616371656237074)) (node (lf 12953559197) (lf 15033172020) (lf 12953559197) (lf 12953559197)) (node (lf 50033349713947) (lf 6124994647185017716744) (lf 50033349713947) (lf 50033349713947)) (node (lf 3260681) (lf 7674737332057157451802) (lf 3260681) (lf 3260681))) (node (node (lf 15944730714125) (lf 119855827861590) (lf 15944730714125) (lf 15944730714125)) (node (lf 112163609419970) (lf 12885590080) (lf 112163609419970) (lf 112163609419970)) (node (lf 1153045214564942032) (lf 7305577262904345001996) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 3506485) (lf 891813892429758502) (lf 3506485) (lf 3506485)))) (node (node (node (lf 73735) (lf 3375473) (lf 8560289158177139441734) (lf 73735)) (node (lf 1035923583015338118) (lf 123155503644696) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 44535388872717) (lf 139653412798566) (lf 44535388872717) (lf 44535388872717)) (node (lf 16040911023) (lf 8191029990041315360788) (lf 16040911023) (lf 16040911023))) (node (node (lf 1302667) (lf 85770967351324) (lf 1302667) (lf 1302667)) (node (lf 11678351504) (lf 1035922479140995116) (lf 11678351504) (lf 11678351504)) (node (lf 1008921229322190992) (lf 909818392046288934) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 1007675) (lf 999881586956828694) (lf 1007675) (lf 1007675))) (node (node (lf 711652314142883974) (lf 102263641767994) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 140200686117051) (lf 1116998268757737526) (lf 140200686117051) (lf 140200686117051)) (node (lf 999920078253801626) (lf 891787497707929608) (lf 999920078253801626) (lf 999920078253801626)) (node (lf 3195157) (lf 891806189405683744) (lf 3195157) (lf 3195157))) (node (node (lf 990895282651824268) (lf 14630871130) (lf 990895282651824268) (lf 990895282651824268)) (node (lf 98531217821735768159698950) (lf 109956934828104) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 108203214782563847118798886) (lf 6272586616372495335436) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3408193) (lf 8560199068592405823526) (lf 3408193) (lf 3408193))))) (node (node (node (node (lf 548875) (lf 3244363) (lf 891817192172601406) (lf 548875)) (node (lf 53328528777241) (lf 8264843990133075312664) (lf 53328528777241) (lf 53328528777241)) (node (lf 5436416069) (lf 13690896460) (lf 5436416069) (lf 5436416069)) (node (lf 1908841) (lf 828753600296828940) (lf 1908841) (lf 1908841))) (node (node (lf 106507) (lf 3473789) (lf 106507) (lf 106507)) (node (lf 12550791339) (lf 10469425180) (lf 12550791339) (lf 12550791339)) (node (lf 8707800064226900869260) (lf 1103472078054785036) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 1007667) (lf 7453223277486374420500) (lf 1007667) (lf 1007667))) (node (node (lf 1187977) (lf 94567328825388) (lf 1187977) (lf 1187977)) (node (lf 136902151184537) (lf 918839882200645684) (lf 136902151184537) (lf 136902151184537)) (node (lf 52232641470487) (lf 1103509465343000646) (lf 52232641470487) (lf 52232641470487)) (node (lf 141304358887615) (lf 8191291199919214952470) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 101165338640532) (lf 1144019867529101376) (lf 101165338640532) (lf 101165338640532)) (node (lf 17248559289) (lf 17046683702) (lf 17248559289) (lf 17248559289)) (node (lf 105784551419033653416149022) (lf 1044936277747367944) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3490077) (lf 1071967769371164704) (lf 3490077) (lf 3490077)))) (node (node (node (lf 1597579) (lf 3178841) (lf 999910180299456586) (lf 1597579)) (node (lf 11476967587) (lf 10200989720) (lf 11476967587) (lf 11476967587)) (node (lf 128107132035269) (lf 1117015860944044116) (lf 128107132035269) (lf 128107132035269)) (node (lf 16040960203) (lf 936849886958714892) (lf 16040960203) (lf 16040960203))) (node (node (lf 95118293082253) (lf 83571943850008) (lf 95118293082253) (lf 95118293082253)) (node (lf 11611185293) (lf 10469670940) (lf 11611185293) (lf 11611185293)) (node (lf 14027448519) (lf 1103509462121775126) (lf 14027448519) (lf 14027448519)) (node (lf 991349) (lf 999900282278887444) (lf 991349) (lf 991349))) (node (node (lf 14161207443) (lf 119856096297012) (lf 14161207443) (lf 14161207443)) (node (lf 105015911276699) (lf 688180) (lf 105015911276699) (lf 105015911276699)) (node (lf 8120868937) (lf 666607513789169672) (lf 8120868937) (lf 8120868937)) (node (lf 3195139) (lf 7453232287984164061210) (lf 3195139) (lf 3195139))) (node (node (lf 102815008776339) (lf 9060401236) (lf 102815008776339) (lf 102815008776339)) (node (lf 14161633475) (lf 12482953274) (lf 14161633475) (lf 14161633475)) (node (lf 1144036915530023070) (lf 8191291192222633558024) (lf 1144036915530023070) (lf 1144036915530023070)) (node (lf 3244331) (lf 7674701308757696561188) (lf 3244331) (lf 3244331)))) (node (node (node (lf 9463472261) (lf 3342687) (lf 8191291221909447508030) (lf 9463472261)) (node (lf 94569074278532) (lf 10201235480) (lf 94569074278532) (lf 94569074278532)) (node (lf 120410282221763) (lf 1144040757645852758) (lf 120410282221763) (lf 120410282221763)) (node (lf 1941709) (lf 8781650055176219508748) (lf 1941709) (lf 1941709))) (node (node (lf 253963) (lf 1143997877296545816) (lf 253963) (lf 253963)) (node (lf 1564847) (lf 864785690750517292) (lf 1564847) (lf 1564847)) (node (lf 6510223433) (lf 122053643190304) (lf 6510223433) (lf 6510223433)) (node (lf 17114783975) (lf 8560289130689348747284) (lf 17114783975) (lf 17114783975))) (node (node (lf 702645114753925252) (lf 119856096297014) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 35738356244535) (lf 17046683700) (lf 35738356244535) (lf 35738356244535)) (node (lf 12765696388194831515674) (lf 7305586267904576503816) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 3244301) (lf 8781559990880253329434) (lf 3244301) (lf 3244301))) (node (node (lf 86322065875085) (lf 123151745466379) (lf 86322065875085) (lf 86322065875085)) (node (lf 112163408068740) (lf 1008911876090413120) (lf 112163408068740) (lf 112163408068740)) (node (lf 6913024067) (lf 8559955859918876213260) (lf 6913024067) (lf 6913024067)) (node (lf 3359035) (lf 1044936279760633894) (lf 3359035) (lf 3359035)))) (node (node (node (lf 1122439) (lf 3539313) (lf 8781695136252470034526) (lf 1122439)) (node (lf 7046733833) (lf 126454038577176) (lf 7046733833) (lf 7046733833)) (node (lf 12249124497688531337228) (lf 1103472077786349576) (lf 12249124497688531337228) (lf 12249124497688531337228)) (node (lf 1144045712428351662) (lf 7010456383720266088468) (lf 1144045712428351662) (lf 1144045712428351662))) (node (node (lf 1433735) (lf 85771235803164) (lf 1433735) (lf 1433735)) (node (lf 1466419) (lf 123156845821996) (lf 1466419) (lf 1466419)) (node (lf 5839167571) (lf 909820591472197674) (lf 5839167571) (lf 5839167571)) (node (lf 2105581) (lf 7453232285785140805654) (lf 2105581) (lf 2105581))) (node (node (lf 1253401) (lf 102260353220619) (lf 1253401) (lf 1253401)) (node (lf 140200551866527) (lf 119852807913526) (lf 140200551866527) (lf 140200551866527)) (node (lf 14832853197) (lf 828752500516749320) (lf 14832853197) (lf 14832853197)) (node (lf 3162391) (lf 111063023042592) (lf 3162391) (lf 3162391))) (node (node (lf 4228128799) (lf 15033491552) (lf 4228128799) (lf 4228128799)) (node (lf 927851487757353094) (lf 1144024264971288648) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 128108608643239) (lf 7305604284502109274124) (lf 128108608643239) (lf 128108608643239)) (node (lf 3522881) (lf 8560289140584953397286) (lf 3522881) (lf 3522881))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3440973) (lf 1071961177267748926) (lf 77978150488493595035746308)) (node (lf 35736342700049) (lf 8264916047727113371672) (lf 35736342700049) (lf 35736342700049)) (node (lf 4899512329) (lf 123158993305676) (lf 4899512329) (lf 4899512329)) (node (lf 8121032807) (lf 8191102043237306908684) (lf 8121032807) (lf 8121032807))) (node (node (lf 1155211) (lf 3383707) (lf 1155211) (lf 1155211)) (node (lf 24741897609229) (lf 102265050841116) (lf 24741897609229) (lf 24741897609229)) (node (lf 1695823) (lf 909804098797781004) (lf 1695823) (lf 1695823)) (node (lf 2023669) (lf 828753600833699860) (lf 2023669) (lf 2023669))) (node (node (lf 1543675923) (lf 1116987273641295883) (lf 1543675923) (lf 1543675923)) (node (lf 136352328261784) (lf 1035933474257109044) (lf 136352328261784) (lf 136352328261784)) (node (lf 5839167561) (lf 1103509465611436106) (lf 5839167561) (lf 5839167561)) (node (lf 140203773386943) (lf 101165404782618) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 1269787) (lf 109960223178824) (lf 1269787) (lf 1269787)) (node (lf 5033730115) (lf 8486367067296275890234) (lf 5033730115) (lf 5033730115)) (node (lf 123710025195727) (lf 8560145008904202862600) (lf 123710025195727) (lf 123710025195727)) (node (lf 3244321) (lf 7674593222366639472676) (lf 3244321) (lf 3244321)))) (node (node (node (lf 7158066364012550996100) (lf 3342681) (lf 1044949475108126800) (lf 7158066364012550996100)) (node (lf 12013854883) (lf 102264782405656) (lf 12013854883) (lf 12013854883)) (node (lf 1044949476249747652) (lf 17046683732) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 16040878251) (lf 8191210129628363997196) (lf 16040878251) (lf 16040878251))) (node (node (lf 112710479093893) (lf 900803497418096664) (lf 112710479093893) (lf 112710479093893)) (node (lf 103915460010125) (lf 1008892084881113116) (lf 103915460010125) (lf 103915460010125)) (node (lf 14966972619) (lf 765696607303057434) (lf 14966972619) (lf 14966972619)) (node (lf 2023543) (lf 7674701299961603538964) (lf 2023543) (lf 2023543))) (node (node (lf 46732801122323) (lf 139646432870411) (lf 46732801122323) (lf 46732801122323)) (node (lf 855787295844221082) (lf 119852807929908) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 6510157849) (lf 7231790284410349322248) (lf 6510157849) (lf 6510157849)) (node (lf 3318163) (lf 7453250302382673575962) (lf 3318163) (lf 3318163))) (node (node (lf 6862900449933387776138) (lf 119852807913483) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 46734412128323) (lf 9371954898024021098554) (lf 46734412128323) (lf 46734412128323)) (node (lf 53332689952801) (lf 5682263784414951669772) (lf 53332689952801) (lf 53332689952801)) (node (lf 3391789) (lf 7674755351953225105444) (lf 3391789) (lf 3391789)))) (node (node (node (lf 10000375941) (lf 3359079) (lf 8191246189211708604484) (lf 10000375941)) (node (lf 6912598055) (lf 981868287690981400) (lf 6912598055) (lf 6912598055)) (node (lf 14698537163) (lf 126458467762266) (lf 14698537163) (lf 14698537163)) (node (lf 8523735143) (lf 6051207677487115059220) (lf 8523735143) (lf 8523735143))) (node (node (lf 647199) (lf 85765396856843) (lf 647199) (lf 647199)) (node (lf 16040452267) (lf 11543167020) (lf 16040452267) (lf 16040452267)) (node (lf 123709085573321) (lf 134702523777060) (lf 123709085573321) (lf 123709085573321)) (node (lf 141303956185273) (lf 7674539171474529533974) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 85772108734596) (lf 442379) (lf 85772108734596) (lf 85772108734596)) (node (lf 69823216705591) (lf 1008908577555300406) (lf 69823216705591) (lf 69823216705591)) (node (lf 121510733439131) (lf 693629111553441800) (lf 121510733439131) (lf 121510733439131)) (node (lf 3162383) (lf 891802890870751264) (lf 3162383) (lf 3162383))) (node (node (lf 121506572230797) (lf 126452897726550) (lf 121506572230797) (lf 121506572230797)) (node (lf 47834058006599) (lf 123158187999296) (lf 47834058006599) (lf 47834058006599)) (node (lf 1859747) (lf 7010438364923710062604) (lf 1859747) (lf 1859747)) (node (lf 3506491) (lf 8560145025396877279270) (lf 3506491) (lf 3506491)))) (node (node (node (lf 1122313) (lf 3375481) (lf 1122313) (lf 1122313)) (node (lf 1400875) (lf 85765531271196) (lf 1400875) (lf 1400875)) (node (lf 114912724082829) (lf 1103489669972656136) (lf 114912724082829) (lf 114912724082829)) (node (lf 1657385143260479568) (lf 7674539170375017906196) (lf 1657385143260479568) (lf 1657385143260479568))) (node (node (lf 1695919) (lf 10470121500) (lf 1695919) (lf 1695919)) (node (lf 3959840803) (lf 102258474139700) (lf 3959840803) (lf 3959840803)) (node (lf 5839151171) (lf 134704134553680) (lf 5839151171) (lf 5839151171)) (node (lf 2007261) (lf 891813891356016662) (lf 2007261) (lf 2007261))) (node (node (lf 18143619768329) (lf 1008908580441292858) (lf 18143619768329) (lf 18143619768329)) (node (lf 9371810785588751483038) (lf 119852807929910) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 14832738461) (lf 8781388844198808289288) (lf 14832738461) (lf 14832738461)) (node (lf 3293463) (lf 891817184522125344) (lf 3293463) (lf 3293463))) (node (node (lf 6375596059) (lf 1144037459715145824) (lf 6375596059) (lf 6375596059)) (node (lf 1035941177349128326) (lf 1117002666804428872) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 135805324288199) (lf 8559982881516640485388) (lf 135805324288199) (lf 135805324288199)) (node (lf 3195205) (lf 909828291207708714) (lf 3195205) (lf 3195205)))))) (node (node (node (node (node (lf 155653) (lf 3211591) (lf 7453367404769078444074) (lf 155653)) (node (lf 12819095707) (lf 16644104312) (lf 12819095707) (lf 12819095707)) (node (lf 40136939708425) (lf 123158724870216) (lf 40136939708425) (lf 40136939708425)) (node (lf 131407143297191) (lf 855760899175350284) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 110511187435657) (lf 3539321) (lf 110511187435657) (lf 110511187435657)) (node (lf 10994520702001000833034) (lf 10469408796) (lf 10994520702001000833034) (lf 10994520702001000833034)) (node (lf 114912724033677) (lf 936823497136144392) (lf 114912724033677) (lf 114912724033677)) (node (lf 958547) (lf 882786895388737556) (lf 958547) (lf 958547))) (node (node (lf 5435957261) (lf 94567328563244) (lf 5435957261) (lf 5435957261)) (node (lf 1387172460461703204) (lf 442420) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 5704818709) (lf 936853183950094398) (lf 5704818709) (lf 5704818709)) (node (lf 1153055660864929980) (lf 7453340372176197894166) (lf 1153055660864929980) (lf 1153055660864929980))) (node (node (lf 1677893641) (lf 105558753935371) (lf 1677893641) (lf 1677893641)) (node (lf 175926223028256) (lf 14630469686) (lf 175926223028256) (lf 175926223028256)) (node (lf 69825498701915) (lf 8781397851398063046664) (lf 69825498701915) (lf 69825498701915)) (node (lf 3277083) (lf 1071961172301299744) (lf 3277083) (lf 3277083)))) (node (node (node (lf 1597573) (lf 3211601) (lf 1071964475802632260) (lf 1597573)) (node (lf 87046201075363972785569808) (lf 1035911484024455192) (lf 87046201075363972785569808) (lf 87046201075363972785569808)) (node (lf 7047028745) (lf 704596) (lf 7047028745) (lf 7047028745)) (node (lf 136904835915977) (lf 7453250294686092181516) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 42333143932933) (lf 3539327) (lf 42333143932933) (lf 42333143932933)) (node (lf 1351139264859242508) (lf 7527172387765978988572) (lf 1351139264859242508) (lf 1351139264859242508)) (node (lf 5302214727) (lf 134702523645972) (lf 5302214727) (lf 5302214727)) (node (lf 2023635) (lf 8191102047635353419796) (lf 2023635) (lf 2023635))) (node (node (lf 82814444134824463330082835) (lf 112155286732811) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 11585104751532957909034) (lf 13422362676) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 6510272537) (lf 5460866824533992112136) (lf 6510272537) (lf 6510272537)) (node (lf 17249067257) (lf 936833390257373210) (lf 17249067257) (lf 17249067257))) (node (node (lf 85232590957989897410068490) (lf 112155958018059) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 13356277955) (lf 9150485882748046737466) (lf 13356277955) (lf 13356277955)) (node (lf 140202699612367) (lf 7453376393276635529224) (lf 140202699612367) (lf 140202699612367)) (node (lf 3260711) (lf 891813892295540772) (lf 3260711) (lf 3260711)))) (node (node (node (lf 4630585349) (lf 3490139) (lf 7453367415764194721854) (lf 4630585349)) (node (lf 1351717) (lf 900803494129762328) (lf 1351717) (lf 1351717)) (node (lf 1044949476249731208) (lf 15033172054) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 130857723052202) (lf 8560181039900245147660) (lf 130857723052202) (lf 130857723052202))) (node (node (lf 7527046280383705464964) (lf 981868290979348504) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 4228243499) (lf 123155772080156) (lf 4228243499) (lf 4228243499)) (node (lf 1712209) (lf 134701180551200) (lf 1712209) (lf 1712209)) (node (lf 8523800679) (lf 8191246162823429537812) (lf 8523800679) (lf 8523800679))) (node (node (lf 46732801122309) (lf 9060384822) (lf 46732801122309) (lf 46732801122309)) (node (lf 12685107373) (lf 139646433148980) (lf 12685107373) (lf 12685107373)) (node (lf 12691900407449651839000) (lf 8559955857719852957704) (lf 12691900407449651839000) (lf 12691900407449651839000)) (node (lf 3178761) (lf 999900282681540634) (lf 3178761) (lf 3178761))) (node (node (lf 1286173) (lf 136348502523988) (lf 1286173) (lf 1286173)) (node (lf 11953868503918762827780) (lf 109964048269376) (lf 11953868503918762827780) (lf 11953868503918762827780)) (node (lf 1153045214564942032) (lf 828743704692031500) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 3391797) (lf 7674611237864660615206) (lf 3391797) (lf 3391797)))) (node (node (node (lf 13221798021) (lf 3285391) (lf 8781560015069509140550) (lf 13221798021)) (node (lf 1035923583015338118) (lf 1143997876692238360) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 44535388921869) (lf 139653010145376) (lf 44535388921869) (lf 44535388921869)) (node (lf 13503584176538181550126) (lf 7305586274501646270484) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 1302673) (lf 837755301926486044) (lf 1302673) (lf 1302673)) (node (lf 12953428113) (lf 112161729380396) (lf 12953428113) (lf 12953428113)) (node (lf 1008921229322191048) (lf 101166210785318) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 1153058410180968632) (lf 891795194289324054) (lf 1153058410180968632) (lf 1153058410180968632))) (node (node (lf 84023517546408279848181766) (lf 864793387331960843) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 96114251527134608588390430) (lf 1008911876090232886) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 120410684874907) (lf 747672307484590088) (lf 120410684874907) (lf 120410684874907)) (node (lf 3326223) (lf 909818389160312864) (lf 3326223) (lf 3326223))) (node (node (lf 990895282651873428) (lf 1008926169741606923) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 98531217785703672605851654) (lf 139650862661696) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 57731273252903) (lf 8781325796003048243212) (lf 57731273252903) (lf 57731273252903)) (node (lf 3309887) (lf 8191246172719034187814) (lf 3309887) (lf 3309887))))) (node (node (node (node (lf 548871) (lf 3342663) (lf 8781559999676346351658) (lf 548871)) (node (lf 14966841503) (lf 702645108377616408) (lf 14966841503) (lf 14966841503)) (node (lf 7047028807) (lf 136352864600136) (lf 7047028807) (lf 7047028807)) (node (lf 9076843046387410583718) (lf 936825693675978764) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 900803497552822404) (lf 3391869) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 102815948431523) (lf 864776894657511452) (lf 102815948431523) (lf 102815948431523)) (node (lf 130305886822541) (lf 1103463281961631756) (lf 130305886822541) (lf 130305886822541)) (node (lf 974899) (lf 828752501322055700) (lf 974899) (lf 974899))) (node (node (lf 9731940489) (lf 94563637493771) (lf 9731940489) (lf 9731940489)) (node (lf 11437512784544503578662) (lf 981886979388424244) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 6376054807) (lf 1103509465208782916) (lf 6376054807) (lf 6376054807)) (node (lf 14093884496544902529086) (lf 8191246163922941165590) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 101715094462601) (lf 1008911876090232843) (lf 101715094462601) (lf 101715094462601)) (node (lf 12953575609) (lf 1144037459110920246) (lf 12953575609) (lf 12953575609)) (node (lf 69825364451407) (lf 891813890416492552) (lf 69825364451407) (lf 69825364451407)) (node (lf 3391773) (lf 936859778536783904) (lf 3391773) (lf 3391773)))) (node (node (node (lf 1597575) (lf 3375445) (lf 1044943977549987910) (lf 1597575)) (node (lf 2886000675) (lf 83568521297944) (lf 2886000675) (lf 2886000675)) (node (lf 128107132035271) (lf 14630469716) (lf 128107132035271) (lf 128107132035271)) (node (lf 136355080093896) (lf 855785093665898508) (lf 136355080093896) (lf 136355080093896))) (node (node (lf 81000834017446539126980612) (lf 774702701744422923) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 15906218155) (lf 112160655638556) (lf 15906218155) (lf 15906218155)) (node (lf 7449731143) (lf 1103489670912180246) (lf 7449731143) (lf 7449731143)) (node (lf 1728691) (lf 855785094202769428) (lf 1728691) (lf 1728691))) (node (node (lf 14161191059) (lf 5771788299) (lf 14161191059) (lf 14161191059)) (node (lf 94905178124557991190806554) (lf 1144026463994478644) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 6510256201) (lf 7674476113383164837896) (lf 6510256201) (lf 6510256201)) (node (lf 17249018049) (lf 7453223280784909303834) (lf 17249018049) (lf 17249018049))) (node (node (lf 102814874558611) (lf 13690830859) (lf 102814874558611) (lf 102814874558611)) (node (lf 13624729795) (lf 12482936890) (lf 13624729795) (lf 13624729795)) (node (lf 1144037465621479582) (lf 7674755336560062316552) (lf 1144037465621479582) (lf 1144037465621479582)) (node (lf 3522857) (lf 1044936279626416164) (lf 3522857) (lf 3522857)))) (node (node (node (lf 2483200005) (lf 3244383) (lf 8191246185913173721150) (lf 2483200005)) (node (lf 11544076450) (lf 112160387203096) (lf 11544076450) (lf 11544076450)) (node (lf 12175202411205714526218) (lf 15435874390) (lf 12175202411205714526218) (lf 12175202411205714526218)) (node (lf 893005) (lf 8560199054298754662412) (lf 893005) (lf 893005))) (node (node (lf 385041) (lf 1035911486239457304) (lf 385041) (lf 385041)) (node (lf 7449600047) (lf 136349911810076) (lf 7449600047) (lf 7449600047)) (node (lf 53331750395977) (lf 134703328296992) (lf 53331750395977) (lf 53331750395977)) (node (lf 7986667575) (lf 8191291198819703324692) (lf 7986667575) (lf 7986667575))) (node (node (lf 86321931657363) (lf 5771804683) (lf 86321931657363) (lf 86321931657363)) (node (lf 12684992669) (lf 1117015860944044084) (lf 12684992669) (lf 12684992669)) (node (lf 12765696389844703002698) (lf 828744803935240200) (lf 12765696389844703002698) (lf 12765696389844703002698)) (node (lf 3326217) (lf 8191246166121964421146) (lf 3326217) (lf 3326217))) (node (node (lf 18143888187405) (lf 119852807929867) (lf 18143888187405) (lf 18143888187405)) (node (lf 918844288368394372) (lf 1116998268757901376) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 140752589668560) (lf 7453151215494289850380) (lf 140752589668560) (lf 140752589668560)) (node (lf 3522869) (lf 909828290939273254) (lf 3522869) (lf 3522869)))) (node (node (node (lf 188423) (lf 3408241) (lf 8781650087062056714310) (lf 188423)) (node (lf 2617548809) (lf 8486511163792654336024) (lf 2617548809) (lf 2617548809)) (node (lf 59928820162573) (lf 139654620758136) (lf 59928820162573) (lf 59928820162573)) (node (lf 17114718415) (lf 6051225691885624573972) (lf 17114718415) (lf 17114718415))) (node (node (lf 1433739) (lf 85767544340491) (lf 1433739) (lf 1433739)) (node (lf 105564794618000) (lf 11543429164) (lf 105564794618000) (lf 105564794618000)) (node (lf 1008921229322158224) (lf 909818392448942118) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 1007725) (lf 7453223278585886048278) (lf 1007725) (lf 1007725))) (node (node (lf 83573018345606) (lf 102260219002891) (lf 83573018345606) (lf 83573018345606)) (node (lf 140200686117039) (lf 13422362678) (lf 140200686117039) (lf 140200686117039)) (node (lf 990912328639266970) (lf 909801896485847048) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 3227925) (lf 909820588183601184) (lf 3227925) (lf 3227925))) (node (node (lf 1302559) (lf 1144034161180262490) (lf 1302559) (lf 1302559)) (node (lf 113812943986883) (lf 1008916274136907848) (lf 113812943986883) (lf 113812943986883)) (node (lf 108203214782563847118569510) (lf 828747003226963980) (lf 108203214782563847118569510) (lf 108203214782563847118569510)) (node (lf 3440961) (lf 8781559997477323096102) (lf 3440961) (lf 3440961))))) (node (node (node (node (lf 286739) (lf 3293515) (lf 909831590682116158) (lf 286739)) (node (lf 35736342732817) (lf 85772107743256) (lf 35736342732817) (lf 35736342732817)) (node (lf 57729796874309) (lf 1035940071327039564) (lf 57729796874309) (lf 57729796874309)) (node (lf 8121032807) (lf 7305658327697637818380) (lf 8121032807) (lf 8121032807))) (node (node (lf 221195) (lf 3506557) (lf 221195) (lf 221195)) (node (lf 12550758563) (lf 1144000075715231772) (lf 12550758563) (lf 12550758563)) (node (lf 8707854109071898132620) (lf 1103473177566429196) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 811059) (lf 7674584206371291693076) (lf 811059) (lf 811059))) (node (node (lf 14026940553) (lf 981879282806915083) (lf 14026940553) (lf 14026940553)) (node (lf 12886417560) (lf 105558888153140) (lf 12886417560) (lf 12886417560)) (node (lf 52232641372183) (lf 936859781019861066) (lf 52232641372183) (lf 52232641372183)) (node (lf 140204310388959) (lf 738675003700281370) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 828746454143238280) (lf 1144019866924613643) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 1153027620231151800) (lf 1144040757645852726) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 105785658228184424664121374) (lf 1071957875511640072) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 3522845) (lf 999913472794427424) (lf 3522845) (lf 3522845)))) (node (node (node (lf 1335443) (lf 3211609) (lf 1044946176573243466) (lf 1335443)) (node (lf 12013838499) (lf 1143997876691976216) (lf 12013838499) (lf 12013838499)) (node (lf 114912455598217) (lf 1144037459110920276) (lf 114912455598217) (lf 114912455598217)) (node (lf 16040960171) (lf 1044936278015803404) (lf 16040960171) (lf 16040960171))) (node (node (lf 112710479126669) (lf 83572212285464) (lf 112710479126669) (lf 112710479126669)) (node (lf 15906218149) (lf 1035913683047972892) (lf 15906218149) (lf 15906218149)) (node (lf 14966989007) (lf 134700509429786) (lf 14966989007) (lf 14966989007)) (node (lf 958549) (lf 1044936278552674324) (lf 958549) (lf 958549))) (node (node (lf 12013756563) (lf 123154631229492) (lf 12013756563) (lf 12013756563)) (node (lf 105015911211163) (lf 126450682986548) (lf 105015911211163) (lf 105015911211163)) (node (lf 5704851481) (lf 6051198663690790535176) (lf 5704851481) (lf 5704851481)) (node (lf 3227907) (lf 7674593216869081333786) (lf 3227907) (lf 3227907))) (node (node (lf 120407194820755) (lf 5772050443) (lf 120407194820755) (lf 120407194820755)) (node (lf 15235375299) (lf 8265123232001670463546) (lf 15235375299) (lf 15235375299)) (node (lf 1843297) (lf 8560226073697495678984) (lf 1843297) (lf 1843297)) (node (lf 3260715) (lf 8560145024297365651492) (lf 3260715) (lf 3260715)))) (node (node (node (lf 10000343173) (lf 3408225) (lf 8560226103384309628990) (lf 10000343173)) (node (lf 11544076420) (lf 1035911484024717336) (lf 11544076420) (lf 11544076420)) (node (lf 13758980291) (lf 1144050653250650198) (lf 13758980291) (lf 13758980291)) (node (lf 1941677) (lf 8781695091172493295628) (lf 1941677) (lf 1941677))) (node (node (lf 385035) (lf 1143997877564981272) (lf 385035) (lf 385035)) (node (lf 1958063) (lf 11543150636) (lf 1958063) (lf 1958063)) (node (lf 101553310987325458780586000) (lf 134705073340448) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 2039929) (lf 693636808134836246) (lf 2039929) (lf 2039929))) (node (node (lf 85772108734610) (lf 123151745204235) (lf 85772108734610) (lf 85772108734610)) (node (lf 69823350956091) (lf 864793387331960886) (lf 69823350956091) (lf 69823350956091)) (node (lf 104576584825607806998102042) (lf 7453160220494521352200) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 3260685) (lf 8191291202118238208026) (lf 3260685) (lf 3260685))) (node (node (lf 103914386186389) (lf 123154631229526) (lf 103914386186389) (lf 103914386186389)) (node (lf 112163609419908) (lf 12885606464) (lf 112163609419908) (lf 112163609419908)) (node (lf 6913024035) (lf 8781316788803793485836) (lf 6913024035) (lf 6913024035)) (node (lf 3391803) (lf 1071957877524906022) (lf 3391803) (lf 3391803)))) (node (node (node (lf 1237127) (lf 3359091) (lf 1237127) (lf 1237127)) (node (lf 162734700544036) (lf 136349643374616) (lf 162734700544036) (lf 162734700544036)) (node (lf 114912724082885) (lf 1103473177297993736) (lf 114912724082885) (lf 114912724082885)) (node (lf 7449976937) (lf 7231817312605183361044) (lf 7449976937) (lf 7449976937))) (node (node (lf 1695879) (lf 981870486713761803) (lf 1695879) (lf 1695879)) (node (lf 3691421747) (lf 126455380754476) (lf 3691421747) (lf 3691421747)) (node (lf 6107603027) (lf 1103509463463952426) (lf 6107603027) (lf 6107603027)) (node (lf 2105565) (lf 7674593214670058078230) (lf 2105565) (lf 2105565))) (node (node (lf 18143619768341) (lf 102263910219834) (lf 18143619768341) (lf 18143619768341)) (node (lf 864796144299262110) (lf 123151745450038) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 14832853149) (lf 7231862342004387381256) (lf 14832853149) (lf 14832853149)) (node (lf 3211543) (lf 114361557975072) (lf 3211543) (lf 3211543))) (node (node (lf 6375612447) (lf 15033171979) (lf 6375612447) (lf 6375612447)) (node (lf 8486430125394151096454) (lf 981894675970048072) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 135805726957799) (lf 7453178237092054122508) (lf 135805726957799) (lf 135805726957799)) (node (lf 3547567) (lf 8781650069469870669862) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 1106053) (lf 3457357) (lf 891820490707484740) (lf 1106053)) (node (lf 87045020344130017658339344) (lf 94568200896536) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 57729259970569) (lf 126457528238156) (lf 57729259970569) (lf 57729259970569)) (node (lf 7047274569) (lf 8560036924712169029644) (lf 7047274569) (lf 7047274569))) (node (node (lf 1269899) (lf 3408255) (lf 1269899) (lf 1269899)) (node (lf 59926403964941) (lf 9371783744745506291740) (lf 59926403964941) (lf 59926403964941)) (node (lf 5436465227) (lf 1103496267310956556) (lf 5436465227) (lf 5436465227)) (node (lf 2007267) (lf 7010510426915794632724) (lf 2007267) (lf 2007267))) (node (node (lf 1812111379) (lf 1144008871808172043) (lf 1812111379) (lf 1812111379)) (node (lf 1531963) (lf 1144019866924613684) (lf 1531963) (lf 1531963)) (node (lf 8120885333) (lf 999913474338046032) (lf 8120885333) (lf 8120885333)) (node (lf 1153061708850118878) (lf 855768595756744730) (lf 1153061708850118878) (lf 1153061708850118878))) (node (node (lf 50031738724379) (lf 1008916276754251848) (lf 50031738724379) (lf 50031738724379)) (node (lf 5033746499) (lf 9150449853951027707962) (lf 5033746499) (lf 5033746499)) (node (lf 140202833862875) (lf 7305793433487435923464) (lf 140202833862875) (lf 140202833862875)) (node (lf 3277089) (lf 8560036937906308562980) (lf 3277089) (lf 3277089)))) (node (node (node (lf 1089541) (lf 3359067) (lf 1071971072872398928) (lf 1089541)) (node (lf 15235080355) (lf 9371783742546483036184) (lf 15235080355) (lf 15235080355)) (node (lf 936859236700815496) (lf 1144040757645852756) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 16040681643) (lf 7305793435686459179020) (lf 16040681643) (lf 16040681643))) (node (node (lf 112711552835717) (lf 83571944095768) (lf 112711552835717) (lf 112711552835717)) (node (lf 130303739076749) (lf 10469687324) (lf 130303739076749) (lf 130303739076749)) (node (lf 16040714443) (lf 909811794976522266) (lf 16040714443) (lf 16040714443)) (node (lf 8523817079) (lf 7305793440084505690132) (lf 8523817079) (lf 8523817079))) (node (node (lf 29139004497941) (lf 102258474139659) (lf 29139004497941) (lf 29139004497941)) (node (lf 855787295844155546) (lf 123151745466420) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 8120967193) (lf 7305577260705321746440) (lf 8120967193) (lf 8120967193)) (node (lf 3350935) (lf 7674611231267590848538) (lf 3350935) (lf 3350935))) (node (node (lf 8043492070650799079562) (lf 123154362794068) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 46734412161093) (lf 126456320278586) (lf 46734412161093) (lf 46734412161093)) (node (lf 6510223393) (lf 666609712812425228) (lf 6510223393) (lf 6510223393)) (node (lf 3457325) (lf 8560226089090658467876) (lf 3457325) (lf 3457325)))) (node (node (node (lf 11074117765) (lf 3424615) (lf 8560181070686570725444) (lf 11074117765)) (node (lf 6912663591) (lf 1008889885857857560) (lf 6912663591) (lf 6912663591)) (node (lf 14698504387) (lf 136354072559706) (lf 14698504387) (lf 14698504387)) (node (lf 7449927727) (lf 6124994653782087483412) (lf 7449927727) (lf 7449927727))) (node (node (lf 647215) (lf 85771235524636) (lf 647215) (lf 647215)) (node (lf 12819226791) (lf 837764094328520748) (lf 12819226791) (lf 12819226791)) (node (lf 123709085556937) (lf 1103486373316771876) (lf 123709085556937) (lf 123709085556937)) (node (lf 1153058410315284712) (lf 738672804677025814) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 1237015) (lf 1138742) (lf 1237015) (lf 1237015)) (node (lf 69823216705567) (lf 12482723894) (lf 69823216705567) (lf 69823216705567)) (node (lf 121510733373595) (lf 7453178234893030866952) (lf 121510733373595) (lf 121510733373595)) (node (lf 3211535) (lf 909817289648668704) (lf 3211535) (lf 3211535))) (node (node (lf 103914386137229) (lf 136348502523990) (lf 103914386137229) (lf 103914386137229)) (node (lf 56630687899719) (lf 9150593972437638709312) (lf 56630687899719) (lf 56630687899719)) (node (lf 1892455) (lf 7305586270103599759372) (lf 1892455) (lf 1892455)) (node (lf 3522875) (lf 7453367402570055188518) (lf 3522875) (lf 3522875)))) (node (node (node (lf 1677860873) (lf 3408249) (lf 1677860873) (lf 1677860873)) (node (lf 25841543503907) (lf 864776894657495068) (lf 25841543503907) (lf 25841543503907)) (node (lf 121509793849541) (lf 1103490769484300296) (lf 121509793849541) (lf 121509793849541)) (node (lf 202317522370664) (lf 738671705165398036) (lf 202317522370664) (lf 202317522370664))) (node (node (lf 7600842271574581133446) (lf 1144000075715018763) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 3959840787) (lf 105557411676212) (lf 3959840787) (lf 3959840787)) (node (lf 5839151123) (lf 134705074077790) (lf 5839151123) (lf 5839151123)) (node (lf 2007229) (lf 909828289865531414) (lf 2007229) (lf 2007229))) (node (node (lf 2214797335) (lf 12482723851) (lf 2214797335) (lf 2214797335)) (node (lf 1144019871287591070) (lf 123151745466422) (lf 1144019871287591070) (lf 1144019871287591070)) (node (lf 1008927827197264028) (lf 828753600028393480) (lf 1008927827197264028) (lf 1008927827197264028)) (node (lf 3326231) (lf 909831583300042784) (lf 3326231) (lf 3326231))) (node (node (lf 4228112407) (lf 1144037459110920203) (lf 4228112407) (lf 4228112407)) (node (lf 1646665) (lf 1144024264971305032) (lf 1646665) (lf 1646665)) (node (lf 135805324288167) (lf 8781343810401557757964) (lf 135805324288167) (lf 135805324288167)) (node (lf 3227973) (lf 936849888971980842) (lf 3227973) (lf 3227973)))))) (node (node (node (node (node (lf 286725) (lf 3227975) (lf 7453376411968333201450) (lf 286725)) (node (lf 14966579355) (lf 16643981323) (lf 14966579355) (lf 14966579355)) (node (lf 5436416071) (lf 9150593976835685220424) (lf 5436416071) (lf 5436416071)) (node (lf 9076870068535266394310) (lf 882782497342226444) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 684626317392527492) (lf 3187075) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 10994520702000933650442) (lf 1035913683047710748) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 121510062301325) (lf 1103496267042521096) (lf 121510062301325) (lf 121510062301325)) (node (lf 958515) (lf 891794094777696276) (lf 958515) (lf 958515))) (node (node (lf 2214731785) (lf 837764092583575563) (lf 2214731785) (lf 2214731785)) (node (lf 1387172460461703188) (lf 139646432886836) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 12544308434414017740820) (lf 1103509464806129726) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 2089087) (lf 8191210135125922136086) (lf 2089087) (lf 2089087))) (node (node (lf 2214797321) (lf 105562176667712) (lf 2214797321) (lf 2214797321)) (node (lf 21475368992) (lf 1117012562409111606) (lf 21475368992) (lf 21475368992)) (node (lf 69825498701911) (lf 7453250292487068925960) (lf 69825498701911) (lf 69825498701911)) (node (lf 3293467) (lf 891820483057057824) (lf 3293467) (lf 3293467)))) (node (node (node (lf 1138823) (lf 3244369) (lf 909835988728627270) (lf 1138823)) (node (lf 1335331) (lf 1143997876691959832) (lf 1335331) (lf 1335331)) (node (lf 114912455614661) (lf 126450683002964) (lf 114912455614661) (lf 114912455614661)) (node (lf 136355080093896) (lf 8191120057635816423436) (lf 136355080093896) (lf 136355080093896))) (node (node (lf 42334217805837) (lf 85771235328007) (lf 42334217805837) (lf 42334217805837)) (node (lf 11611234469) (lf 900805693018800156) (lf 11611234469) (lf 11611234469)) (node (lf 6375989323) (lf 134700240994326) (lf 6375989323) (lf 6375989323)) (node (lf 2023603) (lf 8560036929110215540756) (lf 2023603) (lf 2023603))) (node (node (lf 10134659219) (lf 9060384820) (lf 10134659219) (lf 10134659219)) (node (lf 11585104751532957909018) (lf 1035937872303685684) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 8120885321) (lf 5682227753418909384712) (lf 8120885321) (lf 8120885321)) (node (lf 17249067233) (lf 999883785980084250) (lf 17249067233) (lf 17249067233))) (node (node (lf 87421711769747) (lf 981896874993221643) (lf 87421711769747) (lf 87421711769747)) (node (lf 13624713411) (lf 112162668904506) (lf 13624713411) (lf 13624713411)) (node (lf 140202699612319) (lf 7674737322161552801800) (lf 140202699612319) (lf 140202699612319)) (node (lf 3309863) (lf 909828290805055524) (lf 3309863) (lf 3309863)))) (node (node (node (lf 1409392645) (lf 3539291) (lf 7674728344649111994430) (lf 1409392645)) (node (lf 29140078338083) (lf 8265042148516679974936) (lf 29140078338083) (lf 29140078338083)) (node (lf 1663051) (lf 1035951066443415638) (lf 1663051) (lf 1663051)) (node (lf 129757540335786) (lf 8781541968785162420236) (lf 129757540335786) (lf 129757540335786))) (node (node (lf 7527046286980976582794) (lf 1008889888475185176) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 7449468971) (lf 8486511165991677591580) (lf 7449468971) (lf 7449468971)) (node (lf 44535523156041) (lf 134701314785312) (lf 44535523156041) (lf 44535523156041)) (node (lf 8523800663) (lf 7674755343157132083220) (lf 8523800663) (lf 8523800663))) (node (node (lf 83417800140907063963435012) (lf 5637586955) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 12685107357) (lf 14630469684) (lf 12685107357) (lf 12685107357)) (node (lf 1794139) (lf 675614713043927048) (lf 1794139) (lf 1794139)) (node (lf 3211529) (lf 7453340374375221149722) (lf 3211529) (lf 3211529))) (node (node (lf 18143888236565) (lf 139647037456468) (lf 18143888236565) (lf 18143888236565)) (node (lf 112713432342723) (lf 112163071557696) (lf 112713432342723) (lf 112713432342723)) (node (lf 123709958095056) (lf 7010429357724455305228) (lf 123709958095056) (lf 123709958095056)) (node (lf 3424565) (lf 855785095410728998) (lf 3424565) (lf 3424565)))) (node (node (node (lf 7231862348606289805445) (lf 3309935) (lf 8191291226307494019142) (lf 7231862348606289805445)) (node (lf 126455045701766) (lf 8265123213309972791320) (lf 126455045701766) (lf 126455045701766)) (node (lf 42336231399437) (lf 9372063005305799114848) (lf 42336231399437) (lf 42336231399437)) (node (lf 17114718439) (lf 7453160227091591118868) (lf 17114718439) (lf 17114718439))) (node (node (lf 1433745) (lf 864776894657298443) (lf 1433745) (lf 1433745)) (node (lf 105564794618000) (lf 981879282807242796) (lf 105564794618000) (lf 105564794618000)) (node (lf 8265082710607389065360) (lf 134702523793446) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 1040507) (lf 909809593067241494) (lf 1040507) (lf 1040507))) (node (node (lf 84023517546408279781031942) (lf 900822184887795723) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 106115691405487) (lf 12885426230) (lf 106115691405487) (lf 106115691405487)) (node (lf 999920078253867210) (lf 101164196823048) (lf 999920078253867210) (lf 999920078253867210)) (node (lf 3424531) (lf 936839987327189024) (lf 3424531) (lf 3424531))) (node (node (lf 990895282651873420) (lf 1008926172627337306) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 98531217821732469624815622) (lf 9371981922920320254016) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 65428391780423) (lf 6051225687487578062860) (lf 65428391780423) (lf 65428391780423)) (node (lf 3350935) (lf 7674755353052736733222) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 155659) (lf 3162443) (lf 8191291210914331230250) (lf 155659)) (node (lf 53328528793629) (lf 702645110390882328) (lf 53328528793629) (lf 53328528793629)) (node (lf 4899528713) (lf 139651399532616) (lf 4899528713) (lf 4899528713)) (node (lf 9076870068535266164902) (lf 7453223273088327909388) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 900803498022609030) (lf 3416479) (lf 900803498022609030) (lf 900803498022609030)) (node (lf 11611234467) (lf 85767544553500) (lf 11611234467) (lf 11611234467)) (node (lf 8707854109071898132676) (lf 666609718919331852) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 1007715) (lf 7010501419716539875348) (lf 1007715) (lf 1007715))) (node (node (lf 1187981) (lf 94567328809004) (lf 1187981) (lf 1187981)) (node (lf 11437512784544503578646) (lf 12482723892) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 7986667591) (lf 936857581996605510) (lf 7986667591) (lf 7986667591)) (node (lf 14093884496544902398014) (lf 7674755344256643710998) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 101715094446217) (lf 12885426187) (lf 101715094446217) (lf 101715094446217)) (node (lf 17248559295) (lf 15435874358) (lf 17248559295) (lf 17248559295)) (node (lf 69825364418591) (lf 909828288926007304) (lf 69825364418591) (lf 69825364418591)) (node (lf 3440925) (lf 999910174259494944) (lf 3440925) (lf 3440925)))) (node (node (node (lf 1204363) (lf 3490133) (lf 1071965575314260038) (lf 1204363)) (node (lf 3422904355) (lf 83568655515672) (lf 3422904355) (lf 3422904355)) (node (lf 114912455614601) (lf 1117012562409111636) (lf 114912455614601) (lf 114912455614601)) (node (lf 16644907208) (lf 891813890684928012) (lf 16644907208) (lf 16644907208))) (node (node (lf 81000834017453136398098442) (lf 83571943833624) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 103915460059301) (lf 85767679016988) (lf 103915460059301) (lf 103915460059301)) (node (lf 7449862223) (lf 1103490770423824406) (lf 7449862223) (lf 7449862223)) (node (lf 1108019663920054450) (lf 909828289731313684) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 10403111059) (lf 9328836660) (lf 10403111059) (lf 10403111059)) (node (lf 105016045559979) (lf 5772050484) (lf 105016045559979) (lf 105016045559979)) (node (lf 8120967253) (lf 5534689829625983565832) (lf 8120967253) (lf 8120967253)) (node (lf 17248821441) (lf 828753601236353050) (lf 17248821441) (lf 17248821441))) (node (node (lf 120407060603027) (lf 13691347020) (lf 120407060603027) (lf 120407060603027)) (node (lf 14161600707) (lf 1035930175722389562) (lf 14161600707) (lf 14161600707)) (node (lf 9371954918371161129118) (lf 8191264170624869285896) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 3162411) (lf 1071957877390688292) (lf 3162411) (lf 3162411)))) (node (node (node (lf 4630683653) (lf 3277151) (lf 7674755366246876266558) (lf 4630683653)) (node (lf 94569074278532) (lf 83568655761432) (lf 94569074278532) (lf 94569074278532)) (node (lf 12175256455500754599946) (lf 16643981398) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 892973) (lf 8781559983183671934988) (lf 892973) (lf 892973))) (node (node (lf 647185) (lf 1116976279532273688) (lf 647185) (lf 647185)) (node (lf 1433771) (lf 139648446742556) (lf 1433771) (lf 1433771)) (node (lf 5436448841) (lf 134703462531104) (lf 5436448841) (lf 5436448841)) (node (lf 17114800375) (lf 8560226080294565445652) (lf 17114800375) (lf 17114800375))) (node (node (lf 86321931657349) (lf 9328836662) (lf 86321931657349) (lf 86321931657349)) (node (lf 864795044787617948) (lf 15435874356) (lf 864795044787617948) (lf 864795044787617948)) (node (lf 12765696389844703002650) (lf 7010438362724686807048) (lf 12765696389844703002650) (lf 12765696389844703002650)) (node (lf 3178765) (lf 7674755346455666966554) (lf 3178765) (lf 3178765))) (node (node (lf 1279039888305635340) (lf 119856096297046) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 918844288368394372) (lf 1144019866924777536) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 140752589652176) (lf 7674512144379207122956) (lf 140752589652176) (lf 140752589652176)) (node (lf 3359031) (lf 936849888703545382) (lf 3359031) (lf 3359031)))) (node (node (node (lf 319495) (lf 3457393) (lf 8191291228506517274698) (lf 319495)) (node (lf 7046750245) (lf 9150593950447406153752) (lf 7046750245) (lf 7046750245)) (node (lf 12249124497688531386436) (lf 1103464381204840456) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 17114718383) (lf 6125012668180596998164) (lf 17114718383) (lf 17114718383))) (node (node (lf 1695883) (lf 85771235786780) (lf 1695883) (lf 1695883)) (node (lf 12886327440) (lf 1035922479141011500) (lf 12886327440) (lf 12886327440)) (node (lf 1008921229187940496) (lf 936839990213214246) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 208915397509228) (lf 828753600967917590) (lf 208915397509228) (lf 208915397509228))) (node (node (lf 86871620378758) (lf 102263910203450) (lf 86871620378758) (lf 86871620378758)) (node (lf 140200686117023) (lf 13690830902) (lf 140200686117023) (lf 140200686117023)) (node (lf 999919527894007962) (lf 936823494652723208) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3277077) (lf 104465953177632) (lf 3277077) (lf 3277077))) (node (node (lf 2214846491) (lf 1144034160575987723) (lf 2214846491) (lf 2214846491)) (node (lf 127007083520195) (lf 13422461000) (lf 127007083520195) (lf 127007083520195)) (node (lf 131407277777123) (lf 7010456379322219577356) (lf 131407277777123) (lf 131407277777123)) (node (lf 3473729) (lf 8191291208715307974694) (lf 3473729) (lf 3473729))))) (node (node (node (node (lf 548883) (lf 3342667) (lf 936853188446388286) (lf 548883)) (node (lf 53328528777233) (lf 8486204919017992585240) (lf 53328528777233) (lf 53328528777233)) (node (lf 44535120437257) (lf 13690912844) (lf 44535120437257) (lf 44535120437257)) (node (lf 7047274569) (lf 7453232280287582666764) (lf 7047274569) (lf 7047274569))) (node (node (lf 352267) (lf 3539325) (lf 352267) (lf 352267)) (node (lf 6862972516324592599178) (lf 7084387479601361141788) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 8707854107422429315212) (lf 1103475376589717516) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 679987) (lf 8191093040436098662420) (lf 679987) (lf 679987))) (node (node (lf 1712273) (lf 1008900883859898412) (lf 1712273) (lf 1712273)) (node (lf 16644571321) (lf 981890277923356724) (lf 16644571321) (lf 16644571321)) (node (lf 103367511432038389123694614) (lf 1103496271471706186) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 140204310388927) (lf 747682203089240090) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 101165338640520) (lf 109956800512007) (lf 101165338640520) (lf 101165338640520)) (node (lf 1597507) (lf 8265006138411358617658) (lf 1597507) (lf 1597507)) (node (lf 105785658228184424395685918) (lf 7453340364479616499720) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (node (lf 3178785) (lf 828753601907441700) (lf 3178785) (lf 3178785)))) (node (node (node (lf 1597587) (lf 3227993) (lf 1071967774337515594) (lf 1597587)) (node (lf 15235063971) (lf 7084387477402337886232) (lf 15235063971) (lf 15235063971)) (node (lf 128106595131529) (lf 15435874388) (lf 128106595131529) (lf 128106595131529)) (node (lf 15906463915) (lf 7305766414088694906892) (lf 15906463915) (lf 15906463915))) (node (node (lf 112711552868493) (lf 837753097467133963) (lf 112711552868493) (lf 112711552868493)) (node (lf 12684992653) (lf 1116978477548601372) (lf 12684992653) (lf 12684992653)) (node (lf 16040730831) (lf 1103472078994309146) (lf 16040730831) (lf 16040730831)) (node (lf 958517) (lf 1071957876316946452) (lf 958517) (lf 958517))) (node (node (lf 14161240211) (lf 425995) (lf 14161240211) (lf 14161240211)) (node (lf 102816351084699) (lf 136347495596084) (lf 102816351084699) (lf 102816351084699)) (node (lf 8120868889) (lf 6124985639985762959368) (lf 8120868889) (lf 8120868889)) (node (lf 3260675) (lf 8560036932408750424090) (lf 3260675) (lf 3260675))) (node (node (lf 120409073901723) (lf 9328836692) (lf 120409073901723) (lf 120409073901723)) (node (lf 1613893) (lf 119859250413626) (lf 1613893) (lf 1613893)) (node (lf 6510338129) (lf 8781695088973470040072) (lf 6510338129) (lf 6510338129)) (node (lf 3309867) (lf 7674728330355460833316) (lf 3309867) (lf 3309867)))) (node (node (node (lf 11074084997) (lf 3490145) (lf 8560289153779092930622) (lf 11074084997)) (node (lf 1368103) (lf 1116976278525345816) (lf 1368103) (lf 1368103)) (node (lf 14698520779) (lf 123159932829786) (lf 14698520779) (lf 14698520779)) (node (lf 15906480301) (lf 5682272796012252938260) (lf 15906480301) (lf 15906480301))) (node (node (lf 385031) (lf 774704907143184412) (lf 385031) (lf 385031)) (node (lf 11745452199) (lf 94563637575724) (lf 11745452199) (lf 11745452199)) (node (lf 114912858317001) (lf 134705744511008) (lf 114912858317001) (lf 114912858317001)) (node (lf 1693419988264583272) (lf 7305604289999667413014) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 83572884127876) (lf 123154631229494) (lf 83572884127876) (lf 83572884127876)) (node (lf 35738356211759) (lf 102260219002934) (lf 35738356211759) (lf 35738356211759)) (node (lf 122610379350219) (lf 7674521149379438624776) (lf 122610379350219) (lf 122610379350219)) (node (lf 3293453) (lf 747687700647411744) (lf 3293453) (lf 3293453))) (node (node (lf 121506572230805) (lf 1106006) (lf 121506572230805) (lf 121506572230805)) (node (lf 1630279) (lf 119859653066816) (lf 1630279) (lf 1630279)) (node (lf 1892579) (lf 5682272791614206427148) (lf 1892579) (lf 1892579)) (node (lf 3440955) (lf 7453340380972290916390) (lf 3440955) (lf 3440955)))) (node (node (node (lf 1368199) (lf 3424627) (lf 1368199) (lf 1368199)) (node (lf 162734700544008) (lf 139648178307096) (lf 162734700544008) (lf 162734700544008)) (node (lf 121510062301387) (lf 134702523547656) (lf 121510062301387) (lf 121510062301387)) (node (lf 7449976913) (lf 7305604288900155785236) (lf 7449976913) (lf 7449976913))) (node (node (lf 1433759) (lf 1008892084880637963) (lf 1433759) (lf 1433759)) (node (lf 3959857203) (lf 136350985551916) (lf 3959857203) (lf 3959857203)) (node (lf 5704933443) (lf 134702926594110) (lf 5704933443) (lf 5704933443)) (node (lf 2105533) (lf 7453250300183650320406) (lf 2105533) (lf 2105533))) (node (node (lf 13745439023113) (lf 981886979388424203) (lf 13745439023113) (lf 13745439023113)) (node (lf 1144019871287689390) (lf 688182) (lf 1144019871287689390) (lf 1144019871287689390)) (node (lf 15101305037) (lf 7453223270889304653832) (lf 15101305037) (lf 15101305037)) (node (lf 3227927) (lf 122058139484192) (lf 3227927) (lf 3227927))) (node (node (lf 2080595991) (lf 15033524320) (lf 2080595991) (lf 2080595991)) (node (lf 1035937878814244998) (lf 1008916274136924232) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 131407277777095) (lf 7674539165976971395084) (lf 131407277777095) (lf 131407277777095)) (node (lf 3457347) (lf 8781695105466144456742) (lf 3457347) (lf 3457347))))) (node (node (node (node (lf 1138821) (lf 3490125) (lf 909834889216999492) (lf 1138821)) (node (lf 87046200935750735069642768) (lf 8486276976612030644248) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 7047094345) (lf 136353133035596) (lf 7047094345) (lf 7047094345)) (node (lf 8121032777) (lf 8781397853597086302220) (lf 8121032777) (lf 8121032777))) (node (node (lf 1400971) (lf 3441023) (lf 1400971) (lf 1400971)) (node (lf 1351104630041640972) (lf 8043645193033766928412) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 5436465223) (lf 1103509461450686476) (lf 5436465223) (lf 5436465223)) (node (lf 2007251) (lf 7231871355800711905300) (lf 2007251) (lf 2007251))) (node (node (lf 1812127763) (lf 3624304651) (lf 1812127763) (lf 1812127763)) (node (lf 34638576115739) (lf 109956800512052) (lf 34638576115739) (lf 34638576115739)) (node (lf 5839167513) (lf 1103509466014089296) (lf 5839167513) (lf 5839167513)) (node (lf 1153061708850118846) (lf 882790193923620890) (lf 1153061708850118846) (lf 1153061708850118846))) (node (node (lf 85231410240267290920763402) (lf 1008916274136809483) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 5570617411) (lf 900822185693216826) (lf 5570617411) (lf 5570617411)) (node (lf 123710025195679) (lf 7674728314962298044424) (lf 123710025195679) (lf 123710025195679)) (node (lf 3326241) (lf 8781397866791225835556) (lf 3326241) (lf 3326241)))) (node (node (node (lf 872488965) (lf 3391835) (lf 1044957171689521246) (lf 872488965)) (node (lf 12013887651) (lf 8265006119719660945432) (lf 12013887651) (lf 12013887651)) (node (lf 8560226109437932765320) (lf 1144050653250650196) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 15235375275) (lf 7453376395475658784780) (lf 15235375275) (lf 15235375275))) (node (node (lf 112711552966797) (lf 83572212531224) (lf 112711552966797) (lf 112711552966797)) (node (lf 8707709974640019669132) (lf 1035913683047989276) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 14966972615) (lf 909811795379175450) (lf 14966972615) (lf 14966972615)) (node (lf 8121147495) (lf 7453367392674450538516) (lf 8121147495) (lf 8121147495))) (node (node (lf 46731190542357) (lf 102263909990454) (lf 46731190542357) (lf 46731190542357)) (node (lf 846779546229620890) (lf 704564) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 12691792315561036808216) (lf 7453151213295266594824) (lf 12691792315561036808216) (lf 12691792315561036808216)) (node (lf 3449251) (lf 8191120065332397817882) (lf 3449251) (lf 3449251))) (node (node (lf 8043618172539944263818) (lf 123151745449995) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 97926090784102505085681668) (lf 136351925076026) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1585320401457250336) (lf 6051198665889813790732) (lf 1585320401457250336) (lf 1585320401457250336)) (node (lf 3506477) (lf 8781695104366632828964) (lf 3506477) (lf 3506477)))) (node (node (node (lf 13221601413) (lf 3457383) (lf 8560226106682844512324) (lf 13221601413)) (node (lf 88859811120685952352403462) (lf 10201251864) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 8043708269824413548682) (lf 139652607492186) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 8523735119) (lf 6272568606372032331796) (lf 8523735119) (lf 8523735119))) (node (node (lf 81605370723245044590002182) (lf 85765531074571) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 16040452263) (lf 102266124582956) (lf 16040452263) (lf 16040452263)) (node (lf 114912724066449) (lf 1103496268921569316) (lf 114912724066449) (lf 114912724066449)) (node (lf 9445854497302812360888) (lf 747680004065984534) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 47832447000599) (lf 136348770959414) (lf 47832447000599) (lf 47832447000599)) (node (lf 69823216672815) (lf 1035930175722176566) (lf 69823216672815) (lf 69823216672815)) (node (lf 122610245066955) (lf 7674539163777948139528) (lf 122610245066955) (lf 122610245066955)) (node (lf 3244303) (lf 1044925280483049504) (lf 3244303) (lf 3244303))) (node (node (lf 121506572181645) (lf 139647037456470) (lf 121506572181645) (lf 121506572181645)) (node (lf 56630151012419) (lf 9371954901322555981888) (lf 56630151012419) (lf 56630151012419)) (node (lf 57731273482279) (lf 7453160222693544607756) (lf 57731273482279) (lf 57731273482279)) (node (lf 3162431) (lf 7674728331454972461094) (lf 3162431) (lf 3162431)))) (node (node (node (lf 4899151881) (lf 3424633) (lf 4899151881) (lf 4899151881)) (node (lf 32438747504683) (lf 900805692213329948) (lf 32438747504683) (lf 32438747504683)) (node (lf 112713566560397) (lf 909801899371872264) (lf 112713566560397) (lf 112713566560397)) (node (lf 202317522370640) (lf 747678904554356756) (lf 202317522370640) (lf 202317522370640))) (node (node (lf 1187857) (lf 1144000076588236828) (lf 1187857) (lf 1187857)) (node (lf 12550824099) (lf 112155286749236) (lf 12550824099) (lf 12550824099)) (node (lf 14698569923) (lf 134705745166440) (lf 14698569923) (lf 14698569923)) (node (lf 1941725) (lf 936849887629803542) (lf 1941725) (lf 1941725))) (node (node (lf 1677910025) (lf 12483387450) (lf 1677910025) (lf 1677910025)) (node (lf 1144019321196232862) (lf 704566) (lf 1144019321196232862) (lf 1144019321196232862)) (node (lf 1826911) (lf 7305658325498614562824) (lf 1826911) (lf 1826911)) (node (lf 3162395) (lf 936853181466918944) (lf 3162395) (lf 3162395))) (node (node (lf 6375596055) (lf 1144037459983581280) (lf 6375596055) (lf 6375596055)) (node (lf 44535120453701) (lf 8265123239698251857992) (lf 44535120453701) (lf 44535120453701)) (node (lf 128108608413863) (lf 738667307118886924) (lf 128108608413863) (lf 128108608413863)) (node (lf 3260741) (lf 999900283755282474) (lf 3260741) (lf 3260741)))))))
set_option maxRecDepth 524288 in
private def p35366 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x483e04f82cf01f916663848598a2af037c8ab8162a41b043c905c07705a203f2904c41709a9481e8bd8222a40b03a4901c0fb05d5480625a85b2a3ff0a1c00a819ea3fb47841b1426980ee09a28fdc03f015947e607482eea3ef1d243d951f3893a01ac1ce91f2a3eb01ac8f9c40b07c91ce6035804304561ce414347658eca037a8f8c29905d547be035817b02c547b60938158a3d7039407b82eaa3d30d4c10e51e78e92209a8f2c0f701e2098a8d7c17b235d1d6e3ad80dea3c70e941e651e187020bba3f1c8650fc544f606f913d0445477e1c091dd85320b9a8edc2b305e1476608f81f7012e0c84185819f2382475e8ac8782a287006c06f91430e65475642887b6a3a7049c8e8c075041605aa3fec8790ff9473e093816882db01d40b6480d8fce20328e6c38d05dd472e0938156a2d745ac06f51c98466092a8e3c75d01bd42c606f84d521621d6a8e2c06b020202a404091c38e921d4a8e0c11f02c10a061908280a37f13e42c0854ea37b1604632518f80ee463a8ddc2d306f546e607b91a8a36f025c14051b584ea1eac441518d8d6646328d9c355070546c644e87d5911e1f528d7c06b020e07c410e8161235b45643cd51ab90ca1ed28d4c0e505dd469e087919aa34b20ac3f3875887e701e425983a507e5468e0308156a3431edc4288756a33f043c15982e6a33b0b4417751718136043c15991708e731edc00d88510e71466e15982eaa3330b4413151978dae4656377887d111e22328c9c7c90f5721c43d5515d81ca03c48ae519180ea049c0b6518f85a244ca8c6c6bd0dad462e44e883f911e20fa8c4c42d09d1461e8ac87b290ff220443f47638ec6037a88ec6b705ee0c1a3e9c383223a1f4a387c6c70b0e1c3a8c2c2f70609449e17c835b064d226644d8899224d1dae3b588890e8d460e25b80fca2d3130c2d747a5821a45a20b4c075041205a2331c06f0ec21e9406f866304bd4606141917f81be450c3d847af910e1eba8bec22d0bd2097a3d1c8790f4545ee3cd874990f21d228bcc06d01be455c0b3517791361f4a8bac6b7060a449436b475191121d42849c6990dde424c43a51738e861c3a8b8c05d01811e863d0916f91121ec28b6c1ef0392037c055916b8eb6221c3a751698136014c060473d901a037c39e87648ebf1d7c06f51678732459606f83e50ebe201e43c8806a2c70e7428a83eaa2c3047c8aa515f80ae42f28aec055010d456e05084b101f945568aa80dea2b321e43bb51578eee21e43af51558ec243640b04773910e1dca8a9c173010d44de06f91370e89454603b8262a29f21943c2514d90061e5a8a5c1f702c145260398086a28f22243c05145897616ca401c8871005450e444875ca2831e5c10f513f8702126c10e80df227b44dc3cb41bf813a06fa3bcc77910ca1e9289dc773110e1d1289cc7990f4f22243b5473b8e761e9a12ac053010d0936126802304a9070e04e812f038544de443875aa26b01dc16e91338462098a046c073011944c6450886f8cfa1d063a0886ea25f01e41d283f6a1570164855512d8e1a1d0e44c87431117222c377512b82260baa842c09d03850de635e908486ef0de407b8376a227444c3e95129847608f4357510186964402893c6bd0f8d449643e87c5911e1f12891c20d06f6448607d85b0a22f1bbc2df91171119447e867803aa23b1d0c3f4511b8d921c3a88cc7e90f9f226c3e75117911e21523e3c6e70e1d1cfe3e383850e7e1fb288ac8992227226c3e15111860e434637790d10f8d443e0af830ea21b0bd412e830c90ef21dc34c483d907a226c3c5510b8d9e1c7a884c84510b21f6a883c89b1079441641e889b10f5440e44087c6a20315ec05a81e6a1ff0d2c38250fd85b20a5a87dc6530ae6115c24744ef8dce1c2c33d8899113621aa272c4e501d213ba87cc6c906b20c3287bc021006e0f3287ac23504660cfa879c36b067543c60398113010d42b61d690ac8dcb1cac37250efa1be36d42068da6a1db054401a8250a1d70d1419f50e981ca03a42d550e7a1961b8a872c4bf041616aa3efc8870fbd438e39490e186921c1286fc41f080e36aa86ec07907e5000600480050002127c203851107c6058c86dc80921b321943bc50d787ea17ee2f885fb0d5d43561058170a1a703bc07a803aa1a3220444850cf846a08dc35750cd80f212e41f950cb8d9e16a2864c0790dba1b441fd4ec5898603f2735ce6b0a223b12863c72d0dc9431636886e2a18700dc0ac50c18b0a16fa424c887109142fe2bb8498a17b01cc21c808aa1771ae437250b98d721b3c37050b780e6044c04550b580e610dc04550b389aa200c858c887104542be16a8672a15b028425c845ea14b170c2e087048b5b02841d390a48b5316b407c85a8a14312cc85050ab80e6045421a808aa15301cc259842f07e9429e0398115086a0222852c4750962117a851c4b3085e0fca850c42f09d9427e3778383111a223c3f5509d8cae1a7c84dc57b069a1c1284cc57b0e09425e2a690958dde20f4849c89b1115424611c8296a11f0a84846c6ef0f7a21c4449508b8d3e422632b85770e09421e26d84e301f9421636b870d10f6420e44d8898a1031aa4352860d0c0e0b7c131507f8c9e1a0a83ec6eb05f20d4c192426b84720b5c135507b8dd2160427c854ca0f3193423750778c9e0a8283ac25d04e9) (ReplayFast.packedGroup 6 0x41be0f79279038e047410f81a10a8e160c952820d0b7a41ba952c5b5093616f42d5906ea4f3126c76384a109463b24765820d24f14a469488374a5470e640a4876f00354a861d283faa53f4a6c3c2529d8056092a94dc31d06e94a662ee83fa8f0b067c3c28286a52f3e3425184a11f261c6c7c7529580ae4522949c71b06f54a46170871ca51f0e641f2528d89660fea945c48901894a1e7059243250e3a22944c4c101f94a1e02380a8a50b092c11b8646a50715ec1a581e4a5030e9421483d0a4ff208c26a527d8ca61c1293dc71b05c20df293cc2e101f949de104816ea4eb00d40ac52738152001c1415271823e07bc3a787550efe1e740cf821d063a49be1c08374a4db441c2c1854ca47f044424280c4a45b0ff42058fe124570e941e8521d8996087a90ac0490456468605491a1050548260a4851b02c50eae37787f307090ea61d583a90d5d47fe0fd875a8e270b84389837ca3f71c9485c51f5861a1f3c3e147438e861c2a8f7c2990499471602a9148a2fb072c893515da2ba05aa8b9c81f10e945b6093816aa2c7049c0c58156a24f047487340df83fe037a3dbc2c50f6d430e01290c2a2371b9c8b946638596198a877c10322d9435e03c90d68e73025c39c50ed894a4872873c2c523fd0a0604b8280a1bf042490450d5813248522ccc4af0b314326038917ca0f3129c8b1489b812647121bcc6e706f1225e35c90c8912b1ae487348938c2643ba448c06121d9223e0f8923e911b01e4916425582260952444c0792455221e0f891ee9103127c8fa4879812647ea43bc6eb224d21c6030824a90d31b9c88d48678842437a432c07521a9020603580808aab1ba42aa45518dd215422a6c6e90a99067e04a819e815b024c0564283812e0a0a0d0c0950341069604a81a487cf01c41f343e580e20f92054c0930151113604c844c87c701c41f143eb80e20faa1f4c07107d1068e04a81a284bf01bc12f416780da059a0b1c06d02c50596036816482c301b40b0444b8132112a055c093015502be04980ae90c3134483c43078d6e0c1a184c6b70611141e35a8506860b1adc1824287812e0a1a227c099089d1b5e35986d68e171b9c38543258dd60c922a9c6e90aa5153e374854e865b1bac196432b8dd60caa194c6eb06510c9e37583268e1b1b9c3864285812e0a12043c075010d21764408876824b22040924859910221723e8c8810fa11fde44787f68f77223c3dd478d911e1e3239ac8790e6920de43c88368edb21e43b6475b910e1d6a407c88710c11fd6443880e8fe71fd43f947dd8fea1f723e6c7f50f991f063fa87c08f5b1fd43d647958fea1e5242bc85910ad211642c8844905f2164417481f90b2207a3c9c8590f250e8e43883a290bf21c442f481d90e2207234cc89b0d31216e44d885a8fcf1f9c43448538fce214a41dc7e7107520ae3f3882a90031f9c400485190a2219a427c865109d20e643288388f3b21943ce473391121cca3fdc8890ff51bbe44b86ee90eb225437747f7911a1bba3b3c8930ddd1cde44886ee8d3321d434c43a38fee0e8a092c7670249006e39b801a8e6b1cd400d47338e66006a935c32103f20b141b0514b823e01b48a5525583de4952934c10d00a645228ccc0772331461635b9184a37f1ba48df470f8dce1c3a87ec09f21f91b9635c86e4a18b1ae486250c78d72431a851c0792145428608a90a088bf028422f40c581360312133c07704cd099603b8264852f027c14b5091813e424236ec6b90db90fd603c83f482e301d40b8408980e60222047c073011d030e04d80c28183026c06040c78136031a0b5c07502d5022e039808a8dbf1ae436f46e38d721b8a370c6b90dc106f604e81bc837702740dd41c1813a07021fbc07907ed0fe603c83f8a39f062c8e750cd875a4332933c057216d457e08a915e84d701dc13552658e4e1c12931c2e1230549860c69014a4bf413c2179048a4bb062c8c8525b830e087a92cc1732321495e14c824aa4ab025408e81c7033d494e2ec803aa4a31f243dec8710f79493e3c0821c83c71a74323416f80ea05ba0f0c1e30e060782926c4a1095640242179006a497046409391ff2487490c0e481c71b99490e70581cb1d111ede04b8321050e1edc428875723fe001405452419ee6071c75751ff812e07e41909241033d1e0604b879d0f32219444487b50f0247fa844c72f069242228e0c24d1f61454e32b848e8f63014c086807322a51dde0fc806f061647023aec0952485037e3d987b110f222243bb875d01be058a924c11d1ccd491e02d8150a48b05cc18a458983923d921fdc07907f5037e2c480dea4870694920c785050d46ae1a2833c8f0b46ac3c247e590a21f9240bc7e7102d43c602b90f0810f0154043477f910e1dfa131c077006a098a91fc11b02ea058291ec2bf2477043c1775239806e0f4a91bc09d040e48a2899c077226548d616882eaa46700e41e9523181ca03a42d9517fa2fe0a1a853c059214d48be039805701151d863b080dea3b301bc8ec522d8862022a915c117096603f2914c117096a03f2913c035005605c254bca8b06b22a5a043c189010d489616a82ee8edf21943b7522385a60dfa910c09722f1487e4018744a43b01ac04c873d23e5486e8a38804a43311842745217a35a088a90ac39d089d484e08b920ea4232014408c8891021)) (q (ReplayFast.packedGroup 6 0x63c77e4ceb81460b0c11681c9248635b47be8321050e1ecc8ac8777010e3b9a51cc2d505cd160e16a82ea84ff001c161822d012e01bc13f8ced1472365c6958d6d0642476404d8781050e355410f87b522de01d42da914f238e068c24d85470b0636bc10590e501fa369416a84ad1b6128e6003822d1472001c6758fdd1fc240527eecceb1fba33ac78282c3045a405408f8f7d00a633b40458fe71fd20a0c14c87a5018a4a0c1734fe98f661ed48ac879d02c6087c28885bd24bd3f9e7be811f19da46b482880531fce0a0c14c87a5018a15ec0f2839105e13f9e07d80f7023e1ed48a7879d0342087c2a385b50b5533ae11690e723b204746758fe1010e3aba7f0c073031a0952675ce671f863bf251cce3921ce476408e8ddf010e3732142d015045a439c08e8eae84ff001c161822d012e01bc0e2827f19da0a146408d971a5635b4190809b07b2071c14382b7057234fc3d987b522de0cf402d91590fc6471c06187770936355403a80fd041636bc25084af1b5a36c424392fb0e0a1c1c39383630432363c0c58a38850b0b0c116828519d638e2142cced038a0b0c116809700de1e9414c828322de471c14282ee9fbb40547e1c073031e0952142c22d058607143d2829905061ed43f187b322b20ae4676838124d20a147be81c71d723c460c79014850b126c16183210eee0d8c38392fb0cbe3c440c6903684ff001c16a827f1a560a141ec427f99da0b54161822d012e01bc13f8fc31c72393c921832100aa0a1c3d9916f22b2471c3bb84ad1bbe38fc0c4842f011109fe16a82c3045a01bc7e1827f1c913f0e16a81c5050a1e92676c1f903de3df2675d2430642021c1438ddf0f6616268ac877687b307143d280c11ada016c0e38d3e850b0ae4322427f812e38e4727832103f2128c8bf400799d63ccc6768fc3050a36040038e17007e040498482d30b123d940f7930d07b20b1c7f682ef01d2045c7f38fdd0102226c3a2874b053a09fc3bf879d033e068c10f81230b76425a7eec3fd0846105c2058feb1fba3f841d285f707e90f667998fc3050a36040038e1726123d9498681ef0b120b4c080803f00d6025490a8f9907b2039408b8fe71fd202043a287470e961d6c3a8879d0156132410f4fe9820200fc03583fd245a105c2058ea11fba3f8408e8065074a3fa41e7874f08c202aa1ecc3d926114c361c68fcca527045c2744fe98efe02543ad819f0946128418e8fed25263fa2985c2c70ebd4c261428d81000e385c080803f1f863ccc7eb82c5064207e49849215260a1e047cc874f0e8a02a40558081053211841fe930b1d4248b47f381171eca493c10f83810b6a0b9c07d84e6a45b018420b922d1fb94c2e9828769023a45f40a48227077a092c0328fdca6133ccc00385891c2d001e087800707b30b4c8e68fcc800f0f647e18f331fae001c7998fc31eca3f5c16283d9050a36040838321249e0e040f78781043e4c143a2810f012a020498491db1f314c261fe85b500d608ac143916f238e126c26584ed1fcd0f660878fcd0f0e043c0e28f331eca071c750805b01820a641428d81020e07bc8b88f991f9a010c7e1822b00d602547eb82c506420a043d9916f0e92471c04083d90232047c77987398316054a1ecc3fd09363f0c39c839707b243747f05307841a0dd2003c005000e439a982c321058a1dfc3d7906f002a0a1a837c32103f2067a142cf3320de3d941428fcca4af0b4c15a92fa850b385c08181c902263f0c1428fd70f0f0e349794285858a0a1490a8ea11f32063c878428583960474162832103f245f40cf822704561e1c7cc91d500ae495c14252f385a60bba837cf331f863d947e692f320de3f5a1b4c36901f94c0e15a8647046e0942980c2d3041a48a297fc2d30226466a97ec20d1d894bee33992f98bae191a937d26f04394bde2de84d4a49f07bc92752f587320f8a837c38d02260b4c173829900e6025404d825500a6467c0c7818d01163e647508ef30456013408e806d20de033408582831fce1ecc21784350e6a3f841cc8fdca0df3bcc0368ea1038e047416981ef022601cc04a91ad1fd208349148ec51fda0b1c8378282a5e70c8416281ef00e60954029818f1d4204740e38785044e08ac7cc82b304954bc632a82bea5df049c0b85263841201d493152ed806e4372975c21f01564ba63a88798a5cf0ea41e852ab89864aaa972c4bf07f53b161708ec4a5c712fc1fc52e18eda1d4a96fc5d70c194b768bd821ea5b70e9496cc4bf21b94aae38d92aaa5af021c77e52158536485296ad1ef25a548263a4876d22b2482404052d3807e04048d052d185ee0c92967c1831d514b3623580aaa55b047c0f78095010a4acc80485bd255a4aba965c1152179393671f85e51c994b2625990dca58f1da43cb8147043a4b1618292c38f8a1fac1c152c18b7a087a95fc42921b94af62fb83faa577436400d52b98966139a956d2ad093e01e480342bd857a0aec38252b78222077c24380c2a56b0e9486e52858ca64a128d6c5b90a1a087c8d68162a56710d42179005200e013c28285110292058c3b98768a547141402792a2a56314540b352af8eb64502956c4a1255a083480552ad8936128c07e82e1201941be0f787b522de453c3ce906f238d4aae1708672a55314140a452a7831e4522952c16323ae068293cc20d0b55) (q (ReplayFast.packedGroup 6 0x495a447c4a10eb51f7e03a820901f91ce608782d304da48ec1c6919b1f4d0f6e4478f4707b607cc79143db815e223c0038f051bea00fc7a382c3045a025c037826d04e23cb47a88f411e460f6c07380e9022e3d3c7f380810e8a1d2c3d787df0eb61e7414184a3093e0a647a98f490bee19cc1748707070208741b281c5039a0c2c73c87391db13f9e2108f4e87b73c8c1368f2d1bea00fc161822d07b602043a2874b0f5e1e741418299197a07140e68e7910e3018493a887087b73c8c7a0826d1e5a37d401f82c3045a025c0378fe907b607147f343db858608b439c8ed906160f6c8f7828287b70ff4161822d012e01bc3d9916f22b21e8c8e3816504be126c1ed85dd07f23d227f4cf231bea00fc161822d012e01bc73c81cd1fcf4b4c14c8cbd07fa1e643cb87510eb602ac24d8461098e13a47a74f0584da3c12749c3910e09223e0578007111e043c08b8e931c723df40e4822d05864b4c14c921523813eee01f841708d63c460408eeda38602aa749cced058608b404b806f06420a1c3d987b522de1d248ac914f0f3a471c136877704fe41bc002811d01023a4c7768fbb1e223dcc90e90309f773b9c90e8f0e9ddb3d7490e8fba9d273a2490e8ec684ff490c13f8ddf03923b9a447cced015e001c13682c3045a223c7498fb11c723df40e492d49d27001c057826d111e0b0c116809700de0c8414387b30f6a45bc8ea874922b2453c3ce91c70eae1ddc24d8e931dda09fc837800501020ff47f38f111c623dcc055821f08c213342da84e720613c46030916284ff0714788873904fe38c239cc061024e1ce2788ce0f03923d72776c49b1bbe3b9c01f81c9043e020405585b509960ff423084e71e1d3a4e921906f000a04740408dcd1d120ff4055821f08c213342da84e71d8d3696707917d1d25223e4478c831f61223e161822d012e01bc19082870f661ed48b7874922b2453c3ce87e3238e1ddc6d28eed20de068c08c8005023a02044478f110702476c7f3c3fd09363d7410f85b5099613b47dd4f118642493c1b18f730b1a062c8e88f8e911f3a24749821d0566223a776c1c522e23e9c7ae81c71d26049c02d87389b4b3bb48b882b3038a3b9c65ec21d111f0e04178429d8ca6191a091d119070502be0038123015e0a746ae47818cda1c7214ec11305a60a7417744f79e82132608984f6853b0e347a040af858608b405780e50226043c6958d6d039207bc14e83e19aaa363c8e783bb1a7e0c7408e8784853b07bc16982c3045a047c3c2831d06ea0e346c740af815e0a721d1d1cf077634fc18e82870f6a453c92a8d6c853b1e1c6c740df853a0b9a057c2d301be02bc0b483a307c207bc7b943e1858648541168fa700ae3dcc1f08797043a0e0498182e687c31ebc1f043a384fe05a60c68169049700848a440af858608b403783a3015e09fc125820d1dfa047c7b991ad20650f7e3b99140849701bc11682c3074602bc13f921500e60f7c77e801f00620b4c161822d023e1e1418e8fa71ee6092c14c82830f6a1e7493743df87460b4c161822d012e01bc07e849b238e45bc143831d07bd09fe0e48f72815f028c1698097071a13dc173924305320a0c3da916f23aa1e748e38757250e02a4057821f008e012c2648ebf21563b1a06fc2c3045a037c13f8e0b03de021c9218dcd023a1e1418e8e3107770824169838d06e909fe104807305a60b0c116809700de026c7f080fd09363dcc0f7827f0ec61d840e291d50f3a08748ef828281bf0b0c116806f07460eec6ef8e31023e0b4c04b838d05ce0a6414184f724861e1406f831d260e392a27bc055254d0eee1d1878707763bf404d807305a60b0c116809700de047c3c2831d07be083481980df07c347c414143df8586025c03783df1ee50eee3c383a305a60b0c116806f038a0f6413f8299041a0a0c3d9915907763bf21efc0fd227e0dd21ddc11f02c6143481940df8f6a453c08f80df03410e8e0f781f71dcd0a7614c828284ff01cc04b809b0f4a03f414c849b2301048e00382c3045a025c03781230226043c08b8d5d1b2e35b46958ced1b5a0c840e487810f0a0a1c982821f000a45bc3a791c7099202aa091c0070586048c7a38d5d1e4609fc6fa829d1db20e8c90a8f2d21e206347a043a3839a021c73c429d84fe37d479181f3197e32f4161822d012e01bc18583e11cf2011c0e6888f02361dd43bd90d900361d443d3916f0e761d8493980ab0292097c14e83bb09ee174c1ef83a30ecd0f86185827f1bea3c8c0f9805507c23cb4878818f1e810f86161822d012e01bc14d82830f6645bc8ac87a3238e059412f83e104de3d246d2808a84ff31fc791827f1e0b320c7964da588623d42641c2b3049909fe1858323038a09fc026c2c3045a01bc447804d02361dd43d3916f028e09241414323858608b43d2829905061ecc8ac832318ff3b647f08f40864701bc185888f04ff39e47e18f408247001c161822d012e01bc13f8ced19d60c8c63f8c831b2e35b419090e70f6e1e041438123053a087c3da916f229e471c445926d03450c8e16192151b4a3ec493390f124c20b0c90a8ced045a3c1408f878506463c44782811f1efa33b475c8047258e1dcc0b18511209210bc215904f208a16f423592ea9b4b0b0c90a822d22fa47646d280871d5e3a4c7eec18d21e136967338eed21e2) (ReplayFast.packedGroup 6 0x43c4161822d05420eba191ceaf03063dca150c17321e2044c039825524860a843c3832287b705cc8e243bb839248521d8c17321e23c8c73c8f2d02ea3b647a08fe11bea073490a43af8f62490c71892151f4d0c8e71c92151f610a868738da5023a48546e6404d800e05cc0268d811eca06040bd8ea123223bca110c3b1075e1aba026c04d09923f32057c097058a0c848bf404d800e05cc8788f990456044c7998ea1023a3d940ba81c71f9a3bcc87381691fad001e0578007009a361c0838f6c809b001c05780cb01fe3db4081810b1c4a402402684c91ff501367b68f3b1d5204740e38ffb00a63f8404592b31ded001e057804d0202041c70580af009a041c003826d19063d7210ac2d3071a1ce206fc4b307e90136057800701be357410a804d1e8e4bfc796805301fe3c8c0858f4f04de42f47a8404d89ee013410acdf502063c8a026ce7901fe3c8c19181c509963cb463f830b0099037e0578007042a037c15083bb09920882150c0df0542363c169838d1ada042c39c8dac8543016c7e180ff0542022c21c903525fe09bc7d343d9856e07743d2424f85724a2a06fc0df049e08821d1c3a30206042c72443a39c1604147c642219c62040c7b940df844234fc13f8d8f019a032c08e822d0f0a0c74169838d074635541ba820d1b5e037c8ac850d02c5037e06680ff0f66037a142c85d10821532110c09b05a608b406580cd01fe01cc1278f7305424c0414290331d5e0a6417781c705060e043da879d0b720882150cf73021640c2142c05305a61e94062857b03ca0e2c176424f85a603fc8e64215815e001c12782150542131c14283bb9a56040c6b6428589920a12150c215049e001c05780cd0542363c92e83ba85433f0c80a828581fe476496b4215849e001c05780ff19d6085469584c91c61085600380af01fe093c1ec82b7067a08546c780cd01fe33ac0e280870541085607f83d9056e0ae402d80cd099232046cb8d6d07760c840858215031636b451b92b707261c12127c007045a02bc066824f04b211bc1ed82848997014c8b882b3018a15ec0f2834b05e111be237811d21ce131e71c81031ef911be74481031b990f6e11680c901fe01bc7f0805301160f6c75c8f7d023a042c82790ab085e4114951904887b708b48ec924921cd09666cb91271a7d093e1169243049e0c8414387b322b21ddc12c827f1fc24902150c22d05420eee1168d971aaa0c843bb9187050d0a8671887a505320a0c3d990150b123bf213fcd3f038e35b212ccee7038e399a127ceb9038e3df2057c007015e093c1508ffb05a63cec1c6826d1f42467c39c8e25201200fc12c8ea900c20f6c7dd9005049a094414c803911360ff41e84259871a0b4c1368fa1233e389401f873920123cec0e582591dee0eec3c19147229e3db43a487990eaa07bc040821f099a02aa12cc26d1f420e34169919f1c4a1ce48048f3b039609fc04a806f03ee452c12c8f6d23de11ba1ddc3bb1eda0c7492a42a1815e3fec0578f3b200607e400382c9049e0254037826d1f42320c71282a100c20f6c263877722c63bda263c03f0eea43643a8874b0ec202ac040849b08c20ff4263929320110f6e0e48f6c85433e846418e251e7607e4164809500de3aa40e582a1022e3db4804846f07b64b02237c03f113602a4265916a85433cec7d08c831c4a3aa40e580951eda0a8414c8cbd07b7072c08e803f012a1e6c3cc87970e921db43a891470eb602040a381490156067c26591850ca20ef4237881f0f950a8601f889b01520ff43a787550eb61e7424d84cb043e40242da84ec84ff00fc3ba875123de02a2127c0af1e76001c6c3824f1ff60b4c089838d02d2132413f82e71dee3aa4712829903ee047c02381cb1eda02a43a9874f0eaa49c48ac877f0f3a08340b181a1043e1604805427f89923aa40898f6d038e05a477b811f03ee01cc037809b00a6095404592ad235a0b2c80592fd2019093e0578d87000e400c7fd8f3b03f2044c264824f1d52389408e804703960f6c70787510f4e451c13f80a90156051c0cf8651230a49441504e0f83f20b24039809500de1dd48e3877709363bdc0c69149011e007c92680fd0416402a1edcf3b049e38942648ea9039604740fc82c9012a01bc16a900d07b63e8493390f1031a3bdc3bb92b321b24024251876087b738942648ea900de3db413f8799238e087c25184ad0b6a4024850900684ff011c3a887a7015209240a3424f89923aa408e81f90226014c7f0808b1dee3db43bb81c70ee64acc3cb92c1201102be003822d058602bc1ed82d3049e09fc6fa803f1e820e3439c8fe701021d143d78f048e73045c177427f849e0b4c1368f2d1e820e348cf424f849e07bc7b9824f03de07dc136873905a60b0c116838d1c1609fc7a947399ee60e34169919f1eb9093e161822d012e01bc39c826d04e2383c7188fa7206a00fc7a480e9022e3dcc81881c91f764b4c80f829900ca093c01c8f910ebe43bc3a4846101020ff41e74f918946127c81b90270bee3e2621483f49e930b4c7b981c923e24b4a707ce0f071a0b4c04b876323aa3c167a482829c1f1e1c08b80e9071a0b4c7078f0503923d4e9698f4985320ba2265c4cb098e4baa782c11701d20b4c7c88f8d252e128c24f8f931f1217dc3394e0f85a6383c72482e9094612847278e4b0e36)))) (q (q (ReplayFast.packedGroup 6 0x3848a491f101d6028404e88c90ad6230c2ce837f1cc623541ad8e049cc7147c4f1835b1cc605fc69c48c98ae2230e46188c90a3e2752461c5190a62230a76ac09b005e007c04e815703c1375e8f7830b1cae3b540e68dd6a3e303ac01781708bdf17bc3574f8584323e128f7c09b013a3c5c73781cd1bd1477e1a4809b003e027c01891db84a20afa437c86f0ecd47664f8835b12a5470e07680e105dd458e00f803104a13c763a0867e9ce71bac3fb4e058136027473991631d06072c7024e739ce63c728b5c7cd22d5470617b9110a34300bc00f8158a33f16142a7519b807e02048e18878a30f026c04e857903cd37de0e681c71bed45fe076917d81c20baa8b5c8850dad39ce73981cd1bdd458e0e381c91b8d45061689140a2af08fc12086aea28308c4132513f8b62449e07284eaa203045c2754f89874a3e22873c4a9073a17a41f550e58bd20fa285ec11f1f2542d604c84a70eb5425e16482010ebd41be2dc85bd1b6541462db8596a09f043c15580c4a093081419a81baa08b1b14386503789820fe2819c2cf05d540c625984e89133226443d502789ea153a80fcfc301fa027419f501588ca118c6e4500d8cfa402e3a088828b8f171c1f1500782fe36e2802d18b0a9d400e324865308bd3fee01f846501553fb62a4844a9fd718141324fe983ee047c0cf4fe785a60dd27f0d1c301513f5e02792a89f87027c16c80fc9f77194c3214fb18a0a14fa3b5c41b0a0a1dac0404fa78236047c6dd476b8ed605227d0c48909d53e6609a90849f2701b48ab4f9183ee067c8eb81629f1f01941284f8d80ca00ea7bec4ad0bc20f927b9c0fb01d20994011808a9edb080c7b2c12f02e13d4e102833505b20dd27a8c35104f60ce27a4c2b905e3043c06242e985e2039c1744f47a2061fb27a0c57b017e07aa79dc62116a13cce10492229e5b4c042e74f058cb63f5277ec5790b913bde396870482b704a40dd415582b600840aa4ef386a20e52773c2911bd53b6616c837c9d971ad43b34ec9822213aa75cc72d06261b82757c79503a13aa632a870487ab1adc3b343cb879600941ea4ea18ece1d043414e898222031273cc3a70799399e17a87cd0609392641788748aab162c2aa4e3186aa0ca2707c64d19d9171639785c48faf1f5c881911c9c170a448754d818ae636026d8c575036215a22a8c5850aa136be34b832a9b5b0b641bd447189a219342384da58126025c1514d97868a1c126c7c14303a1361e23884c50b89360622b85669aef45dc3c54d6d8522190a6aec8450aa5355644582f722ee0caa69fc2910671210e40e88429a570bdc1954ced8132024c268847099d702540498219039d0cb617c835b065932f627a855299070264254875a990315ec880834b01fa026c0f34c7f8ae615b242ec21d25d202a2420c05f01851ede03082508f6b1d4440247b180da145483c90db02cd1d760e680a88c07175c32046018af207aa2e6c045080a0f942e3d21f0101162672785e91c7d13de2b88577037a0084061446f80a6030a1edc09d0b42167407e802903790e8e101812f03750d8e2e686f50b8d0c8e05492e9043d09fe089825980b242d212ac1fd0616058210dc2c3045a468203ec105009611ac056404d837606fc09b8566800f001c0b9804d00fa361c7b6818102f63aa48c88ef684230bac07d84e88347016c0ab407d9eda3fec26492ce809b001c0d1807d0346001c0b9804d1aba3c8c039810304aa37d2026c1a3009a001c13f82590422363c0d180ff07b6001a108c0cb01fe0b0c1168173099235b4081821b1a56016c12782111aaa473c0938d9706420a1c3da87e306c61c1c0b580f701f2082c6d7870925f636c2108c4c9042208546cb4259858608b412c832302e601cc07f825524861e1c237427f8346001c0b9827f02160e8c9348dac84ff068c00381731ada49a41d141a3800e05cc13f81a31e4606040bd8e7923223b62266c11705d5068e003804d034609fa265c5db24a5131e2a385aa854312d42d841a3834649640c382a087c300dc095812d07f60ebe30086030d5d0a860bf8ee6834701bc11682c30346491427b41a389ee0f840b98381071a33b426582a1064202bc263828701ee082c3da914f0fc60d8c26687070936045c6768ec9075e16340d192fb0caa194c0e280c7248513de75781811ee50a861c083e102e633b42658321015e131c143820b0f6a1f8c1b182a1099b04740c0875d0b1a3e3a150c2a11d8d132e75c81811ef9131e03a80af093605ac01780210232492c873810f038a03f417180c087c30f8477381811ccd0f860bb817b1d110ebe75c8ecb1d9207e425780ae85431284764427f809a0b0c1168007054235746b682591b1e357413f8117075e1e1c6cb43bb856e1c121d7c27f022e0b0c1d781ef045a01bc0b98321015e08441438d550f6a049c3f183b1077634ac0e491f10f6d0eee1618127076201d424d81170136093c07e820b1b5e12bc6d892fb0e0e47f21d8c0f702d509fe6c78dad04fe365c16982c303de08b41c691cf1aaa047c3c380e5021e34ac0e4929e875f016c0308d2b077635da13fc1ef045a01bc0b980af094236bc10891d31aa9084611682c306420a1c3da87e3023e0c2c873821124d509666b681ef1a7e09fc0ba83e104b10a8602682c3000e0a8427b83b0854305cc08991c502e6) (ReplayFast.packedGroup 6 0x5fc0c38ede918f01e403b807511b21cb4463831320e63f44370902b1e021b4428889daa43b0bd496245cd873217326bfc07900ee01cc20384211afd267690e899d0a36274290ec5190a5a266a8ecc313118d275e03b807500e6275c6a581851cb9275e03b807302fe05e469b48c793ae232c29289f2917722ec46389d10a76266a463c5250a52267245dc8c71176148446049c3938609744a2506b81ea03c483548b3a3b222ca4edc9db04ba252a839c0f501e241cc39285b0a0e703d407890729d0301d4740817f030e3b82839c6e120d71b3c2d84e819d0201d40398ff582fa3532740c0731acd3986740817b03023982740ce8102ee3b827f9c25f0ef2059a769c2711da53f968358ff31fca17847fa506ba0e641ac2f1906ca0e717942f49072a08340ac2f49040a42b196c38551fd86b221a48f8c38323df1fcc4524f41869a3d028edc575036207928ecc25d1199236607980e305dd22be46c88aea34315d4382519580f201d40398efb1b1a05ec7b8517d81ea038c27651738dfa476a8a1d14900464542887c74b1012102c1f180090101438635486ad0485434609a812b03c942e61a2833aa13315d40f54f45873210041f14f3980a604340444f29893a118c22583bf0ffa204a76ad0d307e93abe26083f49d23175c3244e718cd2175c3034e5b88fe38161d3845e8ac315848424dd9a25245424ffc347213127de2a481a493e307dc08f816693cf0ed435749e381c603841d38063007527562b190ac939f0b0c12f49b780c60f4a4d7c13302e125fe086808a92eb0d340f3860112df04a48424927924e25bc50a8141156525be09e814314a5249e5118a85027e2cca475c07500e60642457c8a9117a050c45748d9924e23640a088ea924f04fc09e892692bf3a442888e5a92bb01dc132803101f9073e41e81ce92af1b4c38e49538e5e43824a7c441251a11124a4c0550119250e2bc85ca927f115c24b49338b0a1532430d17310c124be0109238921f0d641c249018142027c97c48ff8d6e24ba479cd7d1f9210147e548e184ba3f4a458c0070692026c04f916325e1001e003897e8b7f15fc2df4007915622c439780070dc2237607780ed0142027c35186d10d9e2402003c007141123261a8871e9163001c50488ff116223cc46488b11156238407780eb013a273c2d5890e919322ac49988c911b924ce45888ab11ba1b3c4e789d50b0a278a484c0a1013a15d42b5490585861d6a458c8b111ff22ac39690b9069622ac39680ed01d62422458c8b1115603bc07680eb013a23842d589050d9e0dfc4998f4520320d6c8ec819d11fd24ce49989e70b0e27c2499c5810b1627fa48bc39d2285243e0ce8f44920b22ac46e48fb80624542470c72d1156232437048dd8e5a1b82464c0ef01d6028404e86a50d9e16c42b748b19162255c4a48519129d22c6003895f1156232473188e1033a22c448248c98e5a22ac050809d12a615c42b686a50dc1001e00389490a3a253a461c57711f522c6050809b003e027c04e8f391bda029c14d8943250a3ca2003c90f000e27da2a5c4dd0b9d001e464890f115622c42a588dd11f6001c38089af0e5e22ac07680eb013602740538ded033a27ac461890986fe0e52003c0a1013e027432386a90ada001a47dc0a1013600cc00f86531211152e464890f115622c44fb85770ae21bfc47d800785f21bac36186b301da028404d809f0062027432385d10bae099400389af0ca2029c8498ded0a9627aa458ce631162255a489c57b092922c617c86b30dd603bc07680eb004e026c04e81e1190204e445883070f9a1bbc32889ae921f14bc29189b6920319cc32448d78cb21c32464c8ab121e232446b809b005e007c04e890102b2050c472ce811ce207246e248c99cc614bc48b48c58f8a4472455c8ab141225bc46488c511c9242624b849509ba0f42472c90f0a3a244a462c95d23be192c46248c992de242475791f11156282449f897511ca1b0c076809b006202748a88621116a220c3d58ed5048a0e3413a8e0512660c2c46481c70396376276ac3490136027c9784eaf915628244ba91a092f70bd418349759cc625d44bd4e638696461a4bac52312e923be12482f511de0c1272fc8510ec5395e73e81c91b7d375e359835b06f125be076829922f924d675786ee9267026c04e8dd71c0924be8689184925721f43e2918491bb23743618249230a23be3e688851169235643f88b4918b1b0c45f48c3814202742ce856a917f1bac45cc6b3232a22d631086d6916324d4297892a91570c4c76a8313115622e445a89490a3e253a455c8ab118622c40a188be918704fc09e892a915722ac46e814111dd22e645c802f0626007c0a891f1013e027445f896f12560be418387c30f9e26dc366815f125e0c3a45cc02f0626007c0a880ed00624544070914923e222e445588c3030e34bc0af88f2918739fc72c830b071a3a0a45cc02f0626007c0a891f1118622e404d809d1192057c4ba48c3805e0c4c00f815101da00c48a891f111862312464ce571b72072472c48c5918a0be404f809d11aa0c1c3e188c9125e057c18589cf033a39ba497ce5f0642395a46ac09d126624bc0ce815f1cad232617c87cf22ee0c9c0ce89cf0d9a443a462c2f9013a22c44628307033a1f0c72b8e6f22ee0c2c19348c3805e0c4c00f815101da)) (q (ReplayFast.packedGroup 6 0x1a542f54d6b8696354639483949a771a8c34e86a91a1344a41334cafa3ae069264cc05f0181274628f85250a5630ca39ec09500e2142c0fd873d1e8926f602c8437011122ee45d89bd0a4626ca45dc52f0a3a27421dcc2f5212500b61dc802d081e01d403983fd080249246a848a98af607aa43cc563037921760e68757820621721e7c72b0b9d0ee645d802d02f2144409c807500e6419a1b0c47509d10b9e0ff82bb8a2a058a0bbc177082e10748344177a0b2108c82e4069856238f2016cd6b117601e403b82bb1ee23d8c0169275056605da016c07900ee3d8c0208e09020200b4034875301520a6471e817784da3d6a034c07900ea3b9408d80771ec604e40bb83fd22b209547bd9249042a3e1c20b8f8a805b01e470480751dca046c03b8f63027205dc02080f301e2038c01481c51e4206ec18e80691ef607f4164830b04aa1dec13687e51eb60d841c082e705320a9c0168f6a80d300a407881bb063a03cc0718079071a41247b591dd005b01dc03c8f63045a0b0c080809307fa01a4016801d236e1ecc8ea87350eae21e423083b9079e3e1a15dc8a919320aec6b588bb00f201dc03a90291fc63c2c08d88d907020e3493791ae99330aec6b588bb00f201dc0e281cd11523f8c72091711f7122a62108d6a871315cc24a43318ea202a215dc3fd01ea03cc07880e300f201d415d81f103de07cc0fa8efb1dae3c0c78688a91a760e24198837b0b3a13b2454c2bb03e201d403c81f51e1a32bc6b588bb030201cc09c83fd24c242942e08c99032246540f588a885770ff407a80e309da35ac45d8ddd1a120aec0c0807302720ff407a80e300ea064445484e901e6038c7a082ea9a1335ac45d8181027201d40398d090c0232640c888a89a1335ac45d810700821e643a883fd01ea038c6848e2f243202aa71ec01d253938be38186fd0e0201e40798e931c5d342607980f101c601e401481c51e4206ec1a18d089bbb16d46b588bb0302041c07980f101c601e4014821f044607141c082bb1e4206ec64c8d09868a0b9a64cc079117635ac15d81cd030204e41fe8c992506106c71e4c9980ea01e46ee8c9900e642948378e42857707140c0807900e604e40718075003a030c24284890576106c6848f09214a41bc82d42bb81c6071400e80c1038e03c403c807700520aec1a281bb1e5609b47984d6b917635ac92b525f839a497a935c097045a1cca92fc1030155495e4d9807900e6141492f8d9ca49f1db43c1524d88ce02aa6b5c8bb00e601e403a8d531ad605d409c819124d5490602381032481465607a80e3091213a275ec409249d3a4e69e87389ccb20442264d7f91b234f61c98e929a7703c4014908518f70d1c0de499d8f9a0c2245dcd7f07fa00b400e88bb0aee15e41e68029003a056403c8073133a34f420d8ebc933b103c2008d3a91770ff403a8073133a064445d499d9afe0ff44ce80f501c64934273499d98f615fc1b191951cca0ff403c8075133a1084785850d136546562bf836307fa267428589b2a2fb1b5c8928306a17b103420c8d9ca0df1434833c191118135fe63d807900ea01cc6bf925700f201d4039840f1df614340bf8197118135fe63d8d7f07262362815c41b084a41726bfc57f0b9223641fe917d00e640ac45d8407062618bc6bf502b87fa45f403c8e6524da18bc18988ba9ccb15fc03c807500e635ac8378d530a1a27426bfc40d081e36d263dcc7b081e399463d8079005640ac6bf84210f6e3ee61368fb8a05742f463d902b01ea03cc03c807500e6419c0cb91951182149c46786e10da21b3c33988cd11a6196c817528381ea038c941506798f6106c85e90670b8240ac1fe80f501e6038c03c84e924be342439c839125254a16014801d02b1419e81583fd00f2106c210905b20ce4a142e4502b881e01e494b902b0842170c81452978e561cbc18b4c7ba17a0ff403c807318f64a8c6d384131b3a4a5c39788d8a52f4a5c2e752a380e60ff420384012492367a44cc89923194a5e016801d0aee0f3263dc07900ea01cc63d92579b1a35346b3819724ad31ee1fe80f501c631ec2744da19b5610046d14c7ba17a368492f929700f201cc63e840118f54a5e0799297214a4a7e1c88738a52f03cc071928ca5271c14946c65705d54a2e36786dca50f05f40f882229b53199c38f4da187fa03cc03c80731b52101c2008db31b424a142e4872f0e714a16016801d09020f32941c48309d149d607980e305d549ce1368fa8a17b42f446389f90a6626f2938c68d060d49be185904a9aff01e403b8d7f1fc549b6210842520d1497e1fe92489ccb01cc03c925f1a7a01d4732819102fe2304935c51b117949861fe917ca4bf103c475807300ea34bc699925782fa144446052539012201c86c875f001e058a85ec5b52179493e2018d9ea49b00a400e857b02b143be04a90eea17b231c85e460f8f8a0c22305c60f0d46182a925c26d1d294926016801d07a149060e692409e43492479081cb1c1149260e681c71be505de03c80751dca05dc74343bb89160eea922c6bd0e15490e22b8640a17b14e429089dc9ab7195c05f84989a630e742254d2983ee42f2693cd271a6634940e48d309a4f349c69481cb1ab5349e0e681c71a4d490605592e10291476e1a391daa473011404083c10ff61d1a3dac7b5015548b603b807520e7) (q (ReplayFast.packedGroup 6 0x14cc5984bfb813a009c8294bf1980e2fec9548bf098674da419c4c0798664ca46034c33984630cc2938bec980f301c28d8c4897e330a42908bf0968714845a1536b897612f4993505386760cf404f93689f03027404f833c9eff3dfc82985bd1f013dfe2dc85b71efd4da617f830100752d8636186c116c1444635b9110a6cf0b6c38f53658de61c7a9b1c63b0d5d4d860a49139043d4d7e394836b0e414586036916085e70bcc182535da3e21c329add00d23194d661248304a6af18343049355898243729a9d2cf06b247c2997c24926454c9e3929326a4db0d0c9368729265d4d4602d80c0a69f13e42a6530d8b0a4c329a6c6bf0d82314a9a5c41f0832103482c53498d560ce29a3c13912f5399e35b8e66a68b0d6484f534386b248729a0c4f91851310e3818579037a0cfa279c4f318854cfe35a87f6a67b076c15f53378f9a4cda99dc06507a14ce62c58c44a66f1a3418253358a3a312a95bc219256d289e09f8a26a6671a6c34e8606a66306f41be833ca65f0dac8d7532d80464662995c5870e154b5696a8c30a65314742998bf6a64f1b3c38e53258a3a2dfa991c2f50609206e2ba83471035279e1d989e6933b267437753218a3a14bc6224e679cce1bba98fc05d01852f4e2918aae905f0bd4417485990b22f4a98ec51d16794ade1ac92b6a6370444061482f848a0c12348c7cb0f9a20bc37786910a0d4c6628c8c4ca62f10ec02c8442a35f46bc3904abb8a3a2aea98ac4b109d94c4e3688610a623447418382f516b94c3e07c837ca20b44142a9530d8b0e3102984c3491ded4c0e45288d6a5ff1c9493549a1805a268297cc20506f54bae08a808a9a57066c69552e9806e00940ab52e189be03f296bc6b90e561c1296ac52318494b3e36483590e194b36394871ca3831bac35b91c0a24b4474892918ca58f1b4c3085283a506227a962c203025e06f295bc73f12f549b61b5926ca4eb1b9c93a52718fee1cdc43e910324e21b5a724ce490a0d48563629214a567440c18452ad86260e5250cc14302822862522c53114894aa6291853917d5224e0a192a890cf224c43352a9843225ec953cf47070d4a8e2c59018a53b009412852978d361c127dccfb9032d49b6394926c9def1ae477b529386aa2efa945c6110c12189486e4eb787921262759cead1d6e1c24759528390fe463292fc6c906b2497a59bc6b30d6a2cda822c65b208949ee881897aa4eb1fdc43e918ca4df14644ee4b218a5a1464590526d8c7a1c8a935c6cf0e414986094815897f714b4297851917f5291629685191489497e12e8694a4b7148c5274cd58b6e16f466a4d558dd6355249ac6b5028624d2924c52d0a5e2ca291ac5b91d1525d62bc8974a43301941e9432382060c8a8d6c1f5235902be0fc80ae8e7b12ac39e51738df245ca887c109221d3ca61cd8f2891c3186c470509780de425a8ebc10724b544fe25a913ea0a3128482847b183fe1ec21edc20707b50f8626083e0a1db04248764f2b898a3caa762c09b1d894656037926a9d7b104475e502b881e40aa4fbc1fb13ed24fe2b9893e9f4304447d050e5895a4392885c105259940c608b90309f23047c7c844f78af213da3aec0470eb9155627c855485030b14140459984021662864c2c7219141e60389078913700fc44d43798d660de244ac6e5112920862ba8820a1e708ec1334ed780ca3b5a757c49d1d5d38261688e0897bb081c5ee5091840e21e2837c04724bd356e2bd8d5aa013044c91a4d8785be3faa69dc35910d133ce106927a849f04441274169822605a2446c113111933b61a190f28ac3081c2b045f38be634ea65fc725251525fe029897e9977016c95b4c9b8e4a442a48dc2d7212120860d8856a903706c42b486ad067d1d9e04a80971a5518de26182db01f918ce41086e913d224dc31988210c6e1bac373865520de118404c80930ac61d9c64d80c7821e031a3b3d06f0c9606c440d876719da27d2410c9370d6e192c37787c11b4a465240dc59d0362260231bc0950132025c65f8637197518ce31989368ecf20748eb4633a0de1bfc379864b0132024c8048d870caa1adc379864b0132025c40d8821103a21fc3e087672432369448d871d0c6618d467950098caa41bc23086f30c96024c04b89f509a233b440d8821103a21fc3e092192012492438e52578dce1ba44f750098c6a026404980970c6619b48048ec91c494926151891aa4331adc3b386e71415475e35b864b0ece1bac4be51af8d4e0ce28cac6551231246e35d86d30d9e280448d90938c2a1b5a837c6531359419e1688268a0b700d40108250a007400c32150498e8a02021f3c39907cd3ee60b792ef03313e2e08880c6939f08b44e74f878e4e1c827bdc06102b139867308d4d1cc205f46b34f71822e0d8a7b5c6170c3e31a2795c40b02ed304631086191821224e79588929eb7044c17748679e56219c6da4f31964a2fbc0a18aaa9e57103c9364f098c4618846064561826e1582762c073021a3b1277dc053087225fa237c10d08dd3b9602a81270312054a76bc2a723913abe1cd846308953a4e1bf837d06860cfa71ec5f71d5d38be09b8565210938262fc82689bbb014420a83c097bb12ec2b185ae979b194c2ec84550c812f2653c82491509216642c8bc90a3a2f7242cc5190a462f3234ac65b0e1a227c3e88859061a) (ReplayFast.packedGroup 6 0x173aa13c8010eb1509602b8250a8470d3432a93b4a583042c960515d84720b5c8a84d09824e45721d8cd0904d204cc1d8542182264672a0fc05502ad507625c83ad07f5506e217808aa83347c4822541785aa47e485752f7880e4bdaa0ac7211f0e1ca45ed5413895e199295dc311282601b495d52338ae216742b442df85be09a2129c0652466094aa09c30d062207f40b154118976117a425c5930342451c4254dd78cb618546eb4ef78ca63bdaa07cbb906b62e22a06c85f1141502e22e8566a4eb1acc93a4ec988f63b22a04c72b0db9501e2a48f2ea80b17a42f1902ca7eb192c32053d58ca627fa958c65705d14a161cd8051003541ae020811d038e041c0d093d501013d161fd803904cd3c460ff850d25253a0e2558f449b63127c2888f4493f312941ce83e293bb109c96d49c7823a07bc0d049938836119c7884241852e090432049878b7207d48eb4971825e42423b5c0410ed525ae0ff92b092c30e64200894b8a0a0efa463c111096211ec061802508bd22be2eb8d6c90c3193443040f193261b3c46389710d4a41ac07885750ad2066c6d889f312c216e44fc86d5130e271c4b588770faa1fac8d840f193261b3c07980f113f20df446389f30b7201d4039928503224fd44e388af0a4a252c7414993917627724c8d1ef2361261e4f98991118e1b3c4c98587130d252e4c383591295500e80d85e9202550061a3833aa7ff111c32049f9917627e29fec45718fd4fee0ce91bea7f3050c4bd526da4da159a9f9c2f7064d27e69f989dd93f227729fbc107043a45ec04053f393e64fcc46349cb880a417a4b8c9f312e2161c2c289caa7eb234c2c388c0a7e71b3c9f989b327ea14c446053f581e201cc1898fb8a7e7161c4e349619296161c4b053f18faa0c9244fd2cf113e43e29f7cd7d0bd236329f6c2f906a60c3269fc3451a7d4d266b68291269135b632a8d6c93f322ec4e2851913f14ab639692aca21f05d488753eb8e5e250a762c20d1d8924fe329893ea74f1cac77e5031885a40c23aec1030eb949ae392926aa4a715d49d343b98d6e0ee2904c179241145560369154892701b4929449189261bfc248510f83e24a4a20bc417008a02022e3c17b221e102c86c8887002e00142e353e980ae447a953d2a722394f9e17282e301f94f6e393857127b549ae367871d05c249aa9f2c7650fce1992805d00b11694f8e0a1911ca7c3018c1e644e18e3e0b6c270833d026a06f29efc36f06da03f29eec72706da4e729edc59d0b954f662c28868a7af01640464bfb868e03ac076837d17f5043608680c4a7ab451c3a353d386961802514c35514514f466d6820503cd36267e3826d1b114f3e01d81ad20a54f362bf85c8a7970bdc9e14d55849235529e4c7091f454f1e04e809f067d4f1637b81eaa04b053c0335023a022408c3849024a77302849dc53c386aa0c9a9e0c2a10ad52c1e1a98b06a74f06bc9d353bf859e0b54321510b8096442a9dec203025e05aa9ddc20521094ee61d3803aa683058c007875aa527046c0b1523f8766117a39fc73f06092cde35b8b369a53145469451b186aa0e126aac3831e8e4612279d34109e630ba5cec1ab0ad125e6949897896d7092413a4b2181ce03941bd49fb80be48fa4f6c20b032d277e25a84e692f32e741ad8b6a86530d543e391b1065125c64fd89ed0b02277a4b5c96b12f214644b849c7938e14644ef4b1f96422cbc2908b1e94cf02fc4894a5b8d6e355251ec3531479293e52d8a670b162972522ca45149d29a65348a658b0229929dbc06302ad227e3e8889ea76b15e496b53b3825604b435753b18aea159a9d7c35915fd24ae495918ca75b08b405753ab86aa41129d4c64d0ddd25d607e80b312e94e9e28085688c1f183c43653a58c9a3a829a6c6d7231a4d32584cafd06b62c229d1c64d11714e868c9907496530d64594539f962a0d645815283a50649121b4c36706d12fce32a857912a5292e5f98a4b0a6a146c5324bf3985629642948bf294972ff428f8a4aa73b0b5438f539b897e110a9ccc4790e094c5e221931722914e5e07380e506f94e56169837ca7270d641c15249a492222a9c8c81110494e3e368872b271b189436e50058d8e162c27c90050e154e2e363912ca6cf2274386534189ea4d02270c37126ce0ce226cc4e109b203f29c4cb9102722d327a8cf5107052dce2978b7296f71b043618b7a863705cc18d4b298b0a2ca48c58868a34b469426a53878a6e147452e5385a4921f0a9c1c6c709f2162c80287c6a7031c9493593750b554dfe05d88a8a6fb189465f537b833607929bcd1c710223aba88acd3b222a4c8a52dc5850b0e296a9b7d36f07054dde12e85eaa6eb1c9464d84c324d54dce25d85aaa5c3135c970528980f24a229b8c613197d48560a08b4c97d708841fd41a383ca068c0f34a4f949e2fac2928a42948f48545fb851f148d4dbe3a087eea6db1b4c38f535b8c9e4ca630a865b26b5402e8058682a5531e9c4025249a20e153a90ac51b0a6a2972527c5210a76293a8cfc58724293b6619f8ed90675140e01a80390a052d0e35b8b4290d71a942b6485b90b621aa84ac2310c19301e07485b0969b0bd48884b4385ea1cdc8819358966342548134b2989ea467a34ac6c90d292c8e17a86c3061914e629c8b2916862d3229ccb23249214e458f4b239646))))) (q (q (q (ReplayFast.packedGroup 6 0x23a996d32d011553fe21594c4a9fb370c7a98dbaa9f707c40f794efa9de36e2a7cd0cd1b9953de1a388a8a9eb0634a79c40f1a4953c66de81ef29df3db46dd416982d2374c1378dbf1fba37120b4d4af086205a46e554af822653b4047416984fe37240898097059601bc2f484ad073236f46e28169031a371c04783fd08720f94a578dcea9db06346e243eb8bd20e6425683eaa9d71f5c9f9432f865e0d3487e45f5856627ea2f7c5f50bdd53a62148e3c97cf0d3405981ea97870e0c7a3935891cb2f9c4724b9597960d545d64b6996d22f0c1a98b949dd72e4c5f2835317813b865af8b6706b62e625afc35906aa2d72520cb6906b20d545af4a3d944e28f45204d679dd216dc7754a27944e28d25cbcd6702fe3b825b2cb6506b62e5a72cc17f030a061c72c4a89868a2a2252cca1914b12e762ba8b9ca9cf40547604ec7a9ce3b1c2338dcea9cf11ac2318dcca9cb0e647be4d878982361c302803907f5538e0f8851102c9538608d9154a33704048cd54df80b60562a4fc05f293d39967328824a9bb018c0ac549f874e527aa6dc4c107f5536628e8bf8a9af1ae418b8c76a9ab09ac8a082bea9a71ae418b8cfea9a3017c91554cf9f26124ca66c01707c5532e6b98fad1fa609b46c94d73a99609c41378d72a9973e5c1398d7c951343ac1028338945348fc22f94a70d5d285e50b8ab502822a1a513ca291455286650c8a27151135ee13782711af53d5ea658f5704e2358aa65c27304de35925adc35506b22d6a5e7c13503752846507851b14212de65bc8bb106a62f3a8f4c11f0ea61d3c3aa91590efe1e748a591e9033d532620583ff1b45531e08994c580b2022a23ec47d0aae5112a61c02300720f428e5c063239553061aa947ea5f7050c8884e918af24992013c621004d243e4878d3a804f282401380ef00660fec3098e910da203bc07680a1013e32fc36e86f325f54f1e1a193c6a97f1954480509b8cae426aa5cd1090aa53c8601983fa9d23028404f8e909e2b193c84f4411a5f619120bbc613082205da72bce571cd93a1e6ff8f15039639f248bc4a5122d153e27c854e9c03072c7004e6f8f8a4c8a46ecf211cdd001e07680eb000d009e0138a08800f001c1ba40278c2632fc07780ed01d6009c07088fb11ba184c07780ed0142027c74394b8a97b16c42b8856ca9770d6c88d54b98c8a1bcc36e54b78f1252d640b844ea967072410f54b1900e0f92a57c80d28bd52b604f809d243546ae04f809d2355486e1a1833ca0f341e490d89f68c0f1b4c2eb8606a94f00e401b8302a86300dc27f8c7f2862159aa4ac34505560b4c19f820501f906e61a281b9051a30ca0dcc03b0372414aa49c291068a0afca31c10f018545ae359861510dd17ce13585f30c85288615587a4941b288451681431419342e228864099f318545a74ccda4161822656c4bb0986190259ec6c322d64c8a534d4a7027229a40c88b3d1eda518a59ed49518490896040917b044929a6a53817329261bec3788c250a0a333459e8cff1a1a06348558cb30b9e347c88781f10b7a45643cd8a6925812cf6a4994a7184a141466681730df61bc4a558437087233e468585cf031a16f4656910f03e22cf48ac81430f364b02a55c6b90c5d333637d86f10d72335c66684372156173c5f854a9900620caa53c6b914be060c18c8cc8a43f487c4fc54a58ea241baa51c5b509d5528640187f8a93f11fc1e9549d890a21023dac10513f211943da549b8212105aa4ad495167d52663268c16a92f185461b549582862af2a49c6b90c42313aa48c53714bd523e37d86f1291b138c2e74961809e2582a45c77b06161f941b24a69967a050c6114a4f949e29a453854898caa521e2eb8642a6ef1b2c9bb4b6ba3262daaa42c5d72907199c321548182524242a3fc6eb213d23261c1865911914df69be8a50a8fb51e4308537d948e4e1c9be8a6ea8f70a3487546078cce181aa3cc2dd1bb151de3748736a8eb199c993482188ae2082a39c4c30976180aa38c6d30cce1822a37c1f703de07ec775546d8dfe1c040f3402b807200c40158023068e30caa35c2310f6d51a69939301193549162c29244a6c3046c0f89360a8cf15c42bc81bc821b014c086546586b60be41924f1b8d8622d26f6c65505220cf419c86ab026a42443234be797ce3c6c6f644ef8cb61b1427754638dfa1bec0f24be7839a37b25cdc1cd038e37a25b4cbe717360d6c5b454618a22443aa2fc1f302161d929f6c6cb04ba4fb296fc4b307f13c7e83e83530fa5381e39493df0e41243e8f7890e9be337c40e581c71c0d37c66f881cd1e3d39be7378dca9c07380c6e04e87a5be19ca742d2c91cef00940454e759cea07247424e6f9d0e072473b4e039cde072473f4ded9c06071c6f6545d806e05c278dc1cb1e35515e3109456a8b709245a85459960a092456d54578c3231a247dc8fb01f9515602180809feb061c7fa4d49830e05f46a45453823e058aa28d0cf0f6d513e08f81a0a89b0d2c0f3544ba2ae0a5aa24c4bb0ac63812a23c205066a0132a22c4bb1c09510e0c381ef27ed51060f8817b27ed50fe2a381bca87b0c2c0b2543b85921d6aa1cc42707e550de01f8080a86b193c571543381ca03e4274432785f20c9aa18c207037550be105816ea85b025c04a8deaa42f07c490b8160a85705d46e25429a156) (ReplayFast.packedGroup 6 0x1f843f191592a4a1d827d3c23d1b7a5464a7d8dcd0976482ca8b8dc105aa17a46ea4e77822a12d439e8dcb1b7a01cc11e920f1b86546407e920b26020b546e08dc71baa07cc0b48db90a220faa6eec49307c51cf696c873d1ba60094446473da5b20eb46e683a51b920e5c73b8dcf1d8e12746e78415057636f42de84d5104e1ff46ee873c9cef4b6408a8e76991f08f41609516907709bc39ed2671b7d0f9e39d89ce847b1cf4692823d07fa0f9c6e780e5298a104c6e4473d847a0f9c2108dce84b7105c6e4423d847a37041f38dcf04b612846e8820d1b8e082c6dc830b1b7a081c7d382bb0b7a05f4899921684b70f9c6e782bb047a37040f68c8f04b636f4844873d1b8e0824102820d1b723e9c6e885bb02fa14347c9816305961df4415883b10a613542a1853f20a2193499f86bd26cd1cf61f38dcf0576096c8448dbd047a370403781ed05921d843ce90e51b72082c6e885bb22661cf4111516b804a0222899c0e501ee478239ec20b0e7a3742872c23d1b8201bc1f38dcf057642240f682c90ebe1e8c185825f002a05f48aa508987ce373c15d823d1b82025406a8dbb040608141038db91b8e37442868ff29fbb0e9495f42bb821636f212dc5dd0576372c1f38dcf04b634946de8fdd085637242de82bb1b9650741f38dcf1b9a3b1c1cd90099cca13527eec2bb1b9603e41fc425b9fba08f412d8dc09fbb177415d8dcb047a370407c90091b923e247ee5009a2660f9c6e7823d1b8201bc0f684170e8a09743b9875b012a003c6dd8161040636e27eec2711ba51816040800907c90aee30282ba8cc70ffc97a42bb87ce373c15d8db91b7a082c6e885bb06c6101c2858bf68c0b0f9c6e7849f057636e41018dbb012a07b411e8dc100de36f408582091b8e0b243b0884f0ebe201c1058dd101f203dc1fe850b20a20fa487287070bba19cc6ea42bb9b7a14441f38dcf080e127c11e8dc1191e042c2de817d05761df4406882b10760fa487284d50a8619348b543e7847a370407286631a4a36f48448dd304de37146df922f1fba10bc1f38db91b96202486c82bb82fa08f46e094e3057618121f3d0891ba6198c692823d1b820ff421784351b9637242f283e70a1614448048dd0a113198c6928c8d087203e407280f705d61ce42769089286542d60b9808ea013082c6dc46638cc6371c71ec2151b89198e8048dd3047a37040f680f70592198c6dc8203041636ec6e88dbd012a041c89992f11c7a1e5c94f4e3d847a370403781ed216a1d6c6e684af095637546e5842d075a38f2978c3810e714a7e2dc82228cc744cc11e8dc1061607b4331877702ca36ec10387e58a1a3742331c23d1b820c2c16481ed01f203dc3bd90d90fca1cec1368dbf099a1ce415383811b7a370c1b28107012e08b44e787070cc617748578dd4a2870a9c2665009847a09c46e04f738bae18f430446058616371a15dc1ed041208141068db91f4e0aec6e8423d81ca03dc3028db91ee608f48a8802329da45227b9c0e501ee05cc89991431a49181607280f722a2008c3028173229244cc692460581ee454401c802304d2039411e808b20123dcc302842f1ba6548c6ea500981ee454401180e5047a022c1fe8dbd22ba370c04b82690bba07b46e58dc50a2240246e7810b093e0fa4a678809058a43646e38163040a3e9a804c0f722a24574118873920120e44978423d81ca03dc1778dc5071a08f46de473d81ca03dc0b991331a4a4524011873d22a2370239ed1331a4a36f40be8db9040636ec0b980e52292015c6df82c90e7a09bc6e951e58a163a0c2cb89bd909e202239ec1871a4a05cc4de8dc9011e10c421c8dcb1b9e042c39e5133830e36f2845c51507d108f68f28dd31a4a041c6e381ed01f2039407b806b191a44cc8a8915d04d237146df8023007208f411d8dc30bba17fc2fe85f90d5e372c6ea84ad2a2217343a48dc928aa0ff42058dcf0e724a7c1e6839305d6422c27651e5a3ca3492a98c2a705d547968f28273046236faa97c5111b7154b61048170aa5712ec6e85529a31e36faa93c49d07361132a92c00f02c142a62178e772151548e33c8dceaa4309bc6df4ff383fa01b418580110ebe45e43d1801504bd004600780111fe5547e16082d105a637046e3822d13e30c2c12f877913e1547633c8dd2aa373734a0e8dca99e70e3467954f982e605ec0b58db8a97b1454a83543d8946373a858c20d0e3618f4a5e85b287d742ac6e48115011642c46e583eb1b8a202410a90d9287a371a858c0571b7e044c6de826f1ba6009485890a31b9d42c685894f8a683209c4119159268142c624e8099021610c412c808f0116372480a80251c7a37547b98dc100de0b2c6e2818d1b7216f420981f121613dce21885ff1ee60fd2a8cc01f014203840138dcd1ba6022c21c8dcf086253ec6e5551780e6044c07e5515854e0ba2a89c1c50375544604b82c50ebd484e16192131b8554361d690a29f1b0ea47c654fb880e53eca86817304fe4054089810b00e2127404c85bd25ee208c414875b0f3a0b04a87d1e104455436a868dd104fe40546e48113021612748a4802125ee209c4038db123a236e2a86c27f202a042c24e85bb09aa209c403850b13f153be0ff81fb29dd542e11c8231068a4bc2a84c38d1b89541e0b88db8aa0b128c6ea5503a1ba03a404555018872)) (q (ReplayFast.packedGroup 6 0x370403784ad21aa471a858c9bd034a0b446e0806f025e36ec1678dc30bde02543c490b1238e05a469290d5820e36f24dec12f1b7606941698dc7059e370c19082d11b8208b43c4916f050d17be0978dbb03de36f20d2c02f005208f44de80fd01fe06946e382631b8201bc0978dbb012a04cc0988789006e323487e8dd30bde372c86b83fd085210b42188dc91b9e34940228dc5071a4e5c6de81ef211247343a28dd10eb61c6ca8245ef805e00a411e89bd01fa03fc0d28dc704c63704037812f1b7602543c485ef1baa17a42568dbd03de37143b1838d10a24e5c302c7070cc917be01782631b8226f487e8dd3034a371c0998131191a17bc3028dc30ce604c409993628c0b00dc0978131026626f40178029047a03f464682631b8243f46e985ef0c0a03fc0d28dc700de36ec04a878904f652bc35794b10e3637440fd8765102e435431c8dcca96308f474954af8e2e3a4a9d6c39d296a1d929b3ce3d1b9d26f607481a51b8e542417741a584c63704037812f1b7602543c481f9034a16644de849b0982130c25e87651b9637446e6881721ab152486a49bd834a098c6e08133026200bc64689bd0bde374c87ec23d04e2545c69249bd834a16640978dbb04c637040998131006e18144de93671b9926f601b81a5137a536c6e58599025e36ec04a878903f2098c6e0806f026204cc3028765102e0e74037823d191a113c2a393ad0d5e18ec87e53ad8e2a16ca4dec1a50b3204bc6dd80950f1207e41318dc100de00dc09881330c0a1d9440b8dd1275a37342a4844f073a26f29d6cdbb26cf01bc31e90fda75a370a302c6051ba212ac4ded4db1b95181664694db1b9618142528dcc8c0b19cc31c87150d5d1666014802f047a03fc15d80fd096e373a0d2c12f1b76098c6e08029005e08f46ea81a501fe0aec07e8dcf096612d42588dcb1ba237342a4850b21ce26f42cc41a59baa06940978dbb012a1e240fc82631b8201bc8588765102e1d8c42880370c0a374487e85e90bc6372c6e9941d07ee48bc6e684291b9e15247578dc8a1fb1c243c494128c0b42c401b92e51b9637141318dc10bd201bc0978dbb012a1e240fc875f0e92201ca178173031a53d43028d24a16312b4254951a834b37541318dc100de04bc01b8029005e08f485886a30da605bc0d2849b095e128c2568dd11b9e372c2d89087259106962ee8dd51b7607e41a880950f1200dc0108029006a1d8c3b08851229e1e7433287091ba2069425d94730c921c0432a9053052d06960b981f9023208f42d985b10a8e16d40d28dbd06aa088a858c133026232342eb86ae8f130b0401a91510f1127de1368dbe8f1337041618dc30592371c87e833526ce0b2c6ea823d0f12374438d90b10a0216ca3c4cdc10586370c1658dd50c7a37341648dc721fa0cd46dd831d047a00bc16093672a2e34946de80dd023200dc2a489f70f061e243a48817089e00241ce8dcb26aa0ff484450fd9b8208f401782c126ce0b246e3802901fa0b0c6e1803521fa0b941ba53679b820b246e382c1047a4d9c1bf82cb1baa12f46e684c11b960e742618dd10586370c1648dc701ba046418e83351b761524a5b89f6a6cf0b2c3368dd4a4270b2c6ea823d096e484a9b1c71726c54cfe38e86a30c81473603584a1057608f43af8749082e05cc0b790069ccb128c2628dcd1d8e47341cd8e64a53f00e41fd941d29b60fdc6e68dd5097e374424d951d086210a46928dc9202a16dc1cd8e6521bd48be21692c8a3cb128c25684a91b9e372c6e680a11111478615d8c8d082e37241d4808107fa102c2118dcb1ba617fc1fb519589460b343af514380de370c04b87450eb61f8e6e381f31b7908563a288030e8e0ff410a842d0866371c6e58dc905920e643f18dc3045a465408c914305aa375425685e907c9450e3f18dc3042a371c3a5879d0e8a1ebc11e8739099a0e0414c8dbd236e0a040c381f3063a36eca89821c8fc70b3c8a145cd8b7607d46e5849f0b9a196c8f245cd8b7607d42bf8dcb093e131433c8dd306c6142c8f2866113a61f8a1b2cdc91b960e6424f807101420ff415d823d097647846ea8dbd06ca01cc08995172416483c1698dc11b86371c2f481f3296254421b2c0a123c237546de8dcb1b9234942e685dd06c9173624f82bb0b9947866e58dc91b7a08f425d82d52a2e349424f82bb23c217742e6c5cd02e605eca178db8a3c301141cc849f00e20aec31e92ab1b86371c04b81f3058a1d7c8e38749082e05cc0bd8db920ce47446e081192329473615d84c51b9a3b1c24e84d4a307130411e82d52a2e007c013888d1ba5459e1708e77822647321f5cdbd0872045c047823d00e654648998dd5011600948b38dc107d64b246e543eb9b7a05cc73b8dd103ea52bc6dc851507d5459e08b8439265944ce16a9182a1cb36f4844c10720a3061c0404fa7a9de12b4163809720a23e9c1b2c5e906c93e9e04b82c7095a01c415d8765101a1d6c3a2840b047a3e9a828c07105761d94406875b0e8a102c11e85dd1f4f220484580091b7202040b9816e8fc70aec038827f1b7a37240fa83ff22cd1f861638282815f17740578365a0ce3702057cfa71a4a177424f82bb00e208f42f48dd509860b5485792ab0e0e371c1b2920f01fa370c04e822d015e36ea1b2c2c900ea36e40fe830b11b236f41c0817b06ca) (q (ReplayFast.packedGroup 6 0x374c18d8dcf215636fc0d28dcb095a3724201839907ca20148b781151b8608ac16883e785d60a643f04365aa5637320d2c1a50966373c18dc2552a39069612a8dd3004e323c6de8073047a044c90795172416370c1698dc1012e08b40b48dc700de20ec6dc81f3085e0c2c6e7825f05761e8c8ca4013893e07c40be84070a22069400994ce834b05f420381a484ab36f4a8c831b04aa375218dc3eb1b9e36f411e918304c6372ca7d8dcc84ab36f4a8c825504fe37241f58dcf1b7a10c46e585cd29f637441b28dcc84ab09fc6e4811304aa36e485a831b0a2214346e5873d1ba10c6e1f58dcf082636f42de84a3057609546dc81f117ee0d8c39e8dcb29f60e646ee8dcd0976323a131c4bd05aa545a12ac003047a53b40b54215837636ea0d2c1f10a2237720b3c49f07fe4a3a099cdc303e65442071c3a529d1032e6e984b7191a045c16a80e3019613a40348dc5022e1ce49468d3c819717e46e083eb1a4a0ff42198dc9008a37146de810701964222071c2d5022e374c25b823d191a42bc4ae8dc11b8a1ce46de82eb0caa438c03483fd087210cc6928dc9020e061c0228081019708544fb406989d215dc2764019822e44ca008cd25002201e46e584a51b9a01dc6e08dc501e6038c24d8c8d04da36fc1758069056a35fc852847709d50046008823d05aa48a2008c0030062007c01980a1004e37346e984a51b9617dc2168ed4800708f4646802f005200dc0018dcb003236ec09a81370022126c25684ab094a127c6ea8dd11b9a373c2b1845f0c721abc38a8bdd05aa1362008c0111ba2032c0d2831b003236ec0018dcb026636e43c48119004200a4017823d246e373c6de81f10b8e3494a8b8113097645246e6817301323e4a065c31b04c637040018dcb026636e43c480cb0b3237542f48ff305a6371a065c0fb0636098c6e080111ba2000c6e581331b72046406582bb1b9e095416a82cf02ce37546e1877b0bd20f9a2ccc31b04c637040998db90f12046417082db1b8e370c0fe830b24410c6e0018dcb026654ba0d2c029005e08f407f82bb01fa12d46e740118022098c6e04011826636e4008830b0636371a008c0031b9616646ea85e90bde04cc6dc81ff0a2a1e2408c81a5002245e218dcdbd0006372c2cc8dd50bd217bc2bf80191b7604cc6dc8789023208f46e2838d1ea60df46e19327012e0c6c0838f5b1a490c6e0ff851506363e4a2f7c0031b9604cc6dc8119059e0b4c6e18dc706161de44b545998bde36f416a8599026636e40ff80031b9614543c481191f2645e40bd942b061634948b38dc68bdf025c04c85ef1b85006600c8dd504c637040998db903ee02540018dcb0f120464014802f047a0b542cc860501fa545c08b8d251b7a373c0bd849f1b8a34a48aa8dd1061633cc6e34605803237540998db903ee02540018dcb00da1e2424d84bd098612dc3b28dcd1ba2373c406839d0a2a101c1f145ef8c7a373200cc0190006372c1318dc10bd204cc6dc82cf1b861444a8f40198006372c1318dc10bd204cc6dc8119005200bc11e801901fe0aec0d280fd1b9e0c2c25a84b11b8e37146e88dcd071a4a6c83c4019826636e41318dc1003237141858dc70006372c25681f70f120254036876310a217a411e838d0c0a0df212dd1f31b9900660018dcb095a04cc6dc81f70f1202540368765101a1d8c39d82631b8217a408c915504be006411483e51b7e0ff403f92671a4906960018dcb026636e408c8029005e08f407f82bb01fa373c25a84b11ba21ec46e64003826636e44de81331b72000c1318dc11b8a0c2c6e385ef1a4a096c0d285dd00da1e2401b8021005200bc11e8c8d05a622241c68dcf06fa0dd415d87070da64da41388dd30be217dc3578dd5026e36ec04a93e48bdf000c0998db9006a1f942f78dc68fcb1f940d28029005e08f41f8811305a603f23f2c0370042540a12dc7e504b6371a3f2c003026636e401a85ef861646646e0425b84b6349424d8037005200bc11e811301fa0b846ea90a32879096e24d81a5000604cc6dc802f006a08f412d80e70bde374c138920b1b8117be2ff85f71b82375418584a326ce371a12dc23d22a237041388dd30bee47946ea4255826636e4014802f047a09520d2c037034a0fea12ad301022e371c905830b1b8106960998db90f12046424d84bf097212cc6e88dcd1b9e07fc04c82bb04aa3e4c0d28db884ab04cc6dc84bf0fc9000e0998db90f120464001849b097e12e42598dd11b9a373c0ff8099057614348bc4003806e437412a8dc1006a08f400182d10bdd09567f58d2504aa43643a5825b019e000a7f5c42f1b9e000c8c1950484b704cc1388dd3085a10a4803825b1b9d09560998db904aa26f60f88dbc84ab04cc6dc811902c206960be8dbc800704cc6dc806d0f12046401b800305aa0b4416982cf1baa37046e38dc303fa025c0d2875f0576373c86e842d1ba6178c4e7873b085e1dec692900704a91de63bc89ce800704cc6dc8789023200dc014802f047a323407e88892a2e03fc6e78d251b7a05ec0f8816122aa436404a80030e9636ec0408135026e0ff421190d71ba517be8f28feb1ba9098e1688262834b1e8c94c89ce8267069409982d51ba904ce2f781a5025e36ec04a813302621e2464682cf05a2370c6e089bd216205a469282711ba643542fd8dcaa1ab) (ReplayFast.packedGroup 6 0x9cc6e981170bfe373c6de8dcb2a5e171a10ac0cb000636e403380ff01d2039c07081691a4a01ac87e8dd31b8a045c1c68dcf1b7a05ec0f882550eb61d7c3a28807082e08546e48009000a455412e88811fba372a12ac097012a53f210ac06701fe05a469284210101032e0018db900ce03fc07481691a4a01ac6e381fd022e373c6de817b02c23704185827104da374c0658dbe82c3371c0b48d25231e36fc021806720ce000c6dc8dbd02f6045c6e781fd01fe01ac139919922ba374c11d8dc30bfa54443a491e0826708c47c640cb81961d6c3af91550e8a1e8c0028015082e020412f8dc9081617747c48dca8197019c08b8dcf000636e407f81691a4a025c0078dc302c23b5c86c8dc90e96105a057c5bb0b2d01e61fe90cc8007000c11e817080d312c42c1406784aa374c09980671b8217fc833406780d2373c0998079047a085403384a3093a37546e682d5014203f2033c2151b8a04cc03c823d00ce375416a922501fa22ac1c694ac80cf019c0578dc3058601a46e782bb02d23494035825b012e1d7c3d189cf0ec647543b287e7045a032c1698665050e0d6c6e3425b9b8a1e1c3f14215815e370c11682c302d234940348dcf057604cc03580fb093612fc2608dd11baa53bc065c0970ec647541f340af82d2349413685cc80d308f412a8dd3026612cc0658dc1015e10b4276806920624ac417481691a4a09b46df82b11b8a4b5c18b40cb85a217fc4ae40af84aa374c09984b3085a32342fc80cb1baa08f403c920f1b860b1c034903108c2019c11682eb05a602bc6e38479090637346e484a90736113440988150f46475442889cf050e0d6c332413380ce09546e98dcb042a096c0658dd50266181427480690e2a118425681691a4a02bc23c84831b9a3724202844d24220f9238ac39d073237342c18dc88c0b10cc6e4839902d234942198dc9008a0ff425683e5101a1d3487245f989d201a427683658cae254a099c71504aa374c12d82151b9605a469283651b9a160c6e484051b9609546e9821504b60d946e685831b920e640658dd5095a019c0b48d2500d60f944038e3d05de371c6de82cf020e04ca2c1c43306c10d966e5825504b6032c6ea84ad00ce0e741b283e5100a45bc17782e9059e0a646e1822d0fc10d960b494f284b708546e58067047a373c12d8dcd06ca370c04f920f241637042c180751b7205a469289bd21da0b2430243659b96019c0b48d251b9e096c6e685f90e763704161836521da53c46dc473b842a08f403b82d111f517e612d8dcd1b96373c2fc8715a33a37022fcc06702d234948f9880522de08b416190ed244a37543f187e105a6477212dcdcb1b9e127c0b48d25057608540358003047a02849058dc104b6160c6e182ef244a0b4c6ea8dc70fc654443d190c90616541a2c1c23d11b2483a12dc215047a02849058dc11b96019c12d8dd505aa03f403a8db906ca18f46e14365893e05a469282bb00d637141c68dc70fc60c2ca8887a3139d096e24f81691a4a102c15d806700d6000c11e82cb04da36fc6e2838d1b7a371c0f985991b86450ca88880707ca0024a7c8080842b372c07d821505de480c24d806704aa05a469285831b8236f408385f91b9e0d946ea84c3097a096c6e88dcd100e026484b8605aa12371a1b2c1691a4a0b2c1368dbf1b8a0a9c1c68dc30fc63e9c87683648bf305a46928dbd020e126c07d80f501de01ac001823d019648a425892131baa37446e681f501321d7c40394bd21cd096e0b48d25019612f412d8dce8b07480c38186ff07eb45748c782be842b03ec175849b01f605a4692806b000608f414c83f50e020bbc15682b51b8636fc04b822b04da37046e2838d1b7a07ac6e3810703e60b143b1919923aa542c140821487eb03ec17780af991a34f46e2406784aa374c03392251baa17e46e085e91b96177431583fd04aa374c03392251baa10b42148dc90bba50746e78e650b7a36f2033c5f91b82177412a8dd302d23494033858305d6375407d82c105a60b3c2f48dcb1f123724022862b04aa374c0b48d2507fa10b46e782bb0946450c87240678bf237042ee82551ba608f417183f51b9e18140578dcb00f2019c6e1809705861c546e884bf1e4203f238ac4291b9205a469294ef2399019e12a8dd3085201e40b48003047a0a9c907806707da4a7c86940af84aa17e46e082e307ea373c14c8dd302d2349424f80af0e2a370c15389f68e2b374415d81691a4a01ac04b82c3045a54246e382012301181612a85dd0c56374a1fac5dd1ba608f40658dd50bd2372c2598889085a00cc1fa45f98bba419a1f5c2d5251109560b48d2504e209cca948dc082d309542ee811302d1095608983eb1b9609546e990671b8217940b4c3eb1b9605a46ea82551ba6009c6de8073047a006416a826305de373c07e8dcd07020aec24f840909860e746e883e503ea16ec40488070f3a209c11184d502e640542f7c05922910fae0b491831ba90c6e02b91c882d309546e981690bba17846e59523034b0454854416984aa374c1f58dc12a420c6c6e781a51b9612b412a8dd321563724201839907ca202c39d83eb1b8217bc08a85991b8605a46e28db90616371c1698e768bdf045412a8dd3139e09bc6e185cd9b7e1666167953087d7419c0d282550cb2182c8c7865904aa0694305915d04aa)))) (q (q (ReplayFast.packedGroup 6 0x51bc0ff8f26a33b1ce407d919c8d07193426893710d0548365ab8a50a4171c9c2e4520989162102901c3e5097a35b28ffc22d05860a0a8f9c7110b61267632a85db051e190a39dc6b7028626721a0c73b068118de04f8636979f02548ff4a9d8a1a39da54bc20506662f3a546ca97151a2a728f7d33918c92ff62c2858117f947961b591e186860ce28eec14d03c1473602c83d2a393410ca028fd296732d1428e8b38a36303bc22d856b0ada4bf43548648a35b0ddc80b50dba1b639da8cec11709d9388e04b80931c45464e8c982789e07142c2868f029933125464c848ea32f307c3288af6a32b13149ed5183869a2b328c0c4bd1c0945e6326888aa2cf115c0334b0d8dd21bac586514386a6048c9f65109a2121542889c97b22260c9a89cc6c322f944d62688682a2671acc93851278cce180a849c6bf2125447e25e845ea1fb0d4c17c92c3060d34be0be8d2ea1db0b841bd4a598c9a308250cca1914b22ae409e8b38918b23143f550e7a8322cd2872c64d174d43565bd917c96af19ac3014afb833a4e1488e4a95952a1e6a545cafb1516050c5ab4aa380ca4a0254bca8d152d2a568ac8e76951b2a545468aa2a19343dca6e4a8d86b62a3285ac1152a012c461ac835515f52c1e5838b10a1630d54373888b223645dc34693c2815b040c056432786a60c9a54ac35506a62a52854cb4b150a086458c5097a4f61e3a845c63f0d5d41e616482c51f813bae0e391b09dc33b84775506b826254b2818c465233540561ad88689dab07bc76a500d8c9e19f26bdc5d71af5298e0f78a6292d701144b550078956422a009c10b00253fde0be94e29feb1b1c9954409881253227f9c453286137b61a28dec9a6312946984fed88c6549a6c2c1171b093bf63978efc9fd7138c1b143658aee0d92331c49f0cc53f76089932c84c702841314a39822e28e27dfc09b24193e9e2eb94709f3f0404a1b4d0983123422764c4b11d913c460bc8f109d07142c74149c7838e271a5fdc03317f53e36049942c8387080c0e14f8982225272270c37109c13dae03993e89ea7046c9044f2d868e4f3a348c6b50d21310e368928a980715c46214bfb803e2fea2a5c5770a952ffe5fa8c030b0e2ffa1f9d0cd07e612522fec5630bf93c86030911e9dab040ca594e7783ee514a732c4a708c616ec757939121bd1d8e2bb85cf0de6123a0fec06d03fa1d8a1b0c4b106c138f61028fc287170e2c1c787049bbb05f48d64403880653926eacdd5081e101c2008d9e9bab375420d84131b4d375682c84211b39374e21c84371ab50b7616e82689ba335d4195490f8b0e243a6e7c65713fd37362c394ba84ef186c12e82769b9711149508442921f0864487467b8c9a19ea6e4c6c706aa46cc8f787c69b8f1cbc2bc8f2d0b9937162bb92649b8706749244dc1a01a1b5a6dfc13926f536f632b8d969b77193c39b4db98c4a43126dbc2370f6d361625b84ec8b4b169407e85a71c0d16962d2866d259935fe053908d054935ee33386030c92195448d4c238d6a2fba528c6470c82291e16d8672948b29145238bed14a214a46114d75812e4602694c06307a13496a53822099e71fac8d945eb8cb64114a0685ea84870a541214c8f8af2173a646cf611dde05ec6be4c7b9f820c847e3430da2320c32624c6c318531acc8cb4c1189a24e925cbcae90a322bb246bc04b077e509c055468b8ba21a2c46b864296eb0aec35493fc8e1f0d5438745c7893e171a598c1f1043d29be0c192c094cf060c7eb4a63830241aa52bc03f0092012c6ba4a3d8442437251bc2dd260d289603192e6942f285c51b813f0286289251bca55027a2cd218dc2a70635033e29f8833106e200c3cd83e301b6033c10f4a27895616e428583e3295214fa4fbd2910e412746856843d137b12c422f496b883625764c3917b2111245e0c192c122723f5a3b5c11d0ed523ee2538fec911f03e4893488183ce016c0f248518132245a41dc6552611205609481bc9027016c98d480b80b6030a3f3cf6b18211f962cf8b9c8fc7194c92143658d360d923d8c65505220d1415f467b89a219ea3d1c64d24e91e2635b909e8f0f1e1c7fb8fbf04da36da3c3cd7b1b0a09cc7cf43258fd652243ea827b06491dee030805703291de69b7867c8e7731ec19c4151806e00940a8453d93a21cec29b853d18451cee4e8873b18911cf626e90be8e7727442988c288e2b193460c46058e060e522fcc5f914de295c28c8a628bfb081c9b945f98bf24e1c52845f98a5e496a2e6c72f06960e522cbc65709d104ce03b81328b073fd45cb4483853e49441824479861e14344344417823e4a92202cb7d0a3a2dd21f3c20d0b610f9632a82910c8d0aee22b829c850f0444060425f8dd21ad4598425b8cae299a12aca27147a0d641ad8a36847b1bd49e24215840a07820b4c10b111d058633984bd0c8d037604d834701b9038608782ab2065037605d93ce81971144033c6530c0500460c88314800700440b48d250006370416482c304da371c6e18dbf1b8a0e34a8a4003802203740b0801101ba000a008c0cb0022372c03380e901ce038411e811723ca373c6ea849d042a37346e083ad21fa4af46e942158022372c2518d871ba900460b4849f095a12ac6e78dd500223742065c0cb042a3704001c0031b72019c07f80e702d2349413491351b7e) (ReplayFast.packedGroup 6 0x3f2301c6691ce212e4301407380e6180a8adc5a30b91073e0e7855297d319345f44edd83523c126a4cd4922b605fc76e515b9a92358a8abc0071d0d444e842944ca10f3a242e750819c6a00fc080821a84430d341105053a77a079280fc20503c9402e35391e4938b3bf431b85a3140903ce2ce80f28c6f15e44e2401d803a18da42dc01d10b53f0e00e92109e4300747904fa5803a46c271ec01d1c79371e00e8dc68b4b00742d240dd803a03727afc01d22b5006600e80189eaf0074a4a41b9803a06e2703c01d1c0d3cb600e9468986700746194f05803a4f9a743c01d27bd3a0600e8f2c990300749dc4369803a0da226cc01d09b125d600e897497eb00749704ba5803a4da25d0c01d20a52e7e00e920e96eb00747e14aa9803a407a552c01d19012a6600e92fc94ff00749804a29803a48da502c01d245103f600e80fc93b70074843403b803a00ea436c01d210100a65f7802913b50cbe10c8386805321b419787250d7200a45928f31140a192c32694351b2e15dc5f44a05984622cc39b910312f62db2436c32f140a1ae4014872527aa308c4598c0517d219343fb886d0d0528161978029068e308c9da864b0af222cc1e78cbf098a184c75049f3899635b24ebd19520fd271639385ce80e743343084029938a00a44eb84570ca6449c03949db980a14645fc404d809a15aa4a1d4331285275e4e28029184622cc5f4864d0fee21b403b86831809272e193907d033609ec5ba49c597e201dc01449c3a9b22fba1dac657261100a65f780290a720ed43678eb89367194ca414781869615ec77b43b59492147c5fc40298a7200a45d186b90e4a308c60083b5213622cc5e28ae316da0d4c78a43b5978a3cc45928aab033a444c5b6423f86a23c52110c657017e0afa014c0290a7201cc36786b928ea175c2b082071f321aba014c23f0d3e1a9435486ad0a721c941da878128ea199c8938d7b0052088425f8c428f0301cc29c46358c0e3e9c8568d7a876b1a9491f925b0f0108fe11f86ff076a18d42eb9127215a26ca31ac073076b08fc37d86f50dfe18d436985d70cce449c38f90ad28f908fe11f85390d9e4dac1da49b38d721b3c333931328f2326a1dac45f076a1ae4514423f847e14e44d08072935719b499349a18bae199c324463597d219343f388b3181a26ac605423f84f608fc29c86b90e4a1b3c64d91570cde18d414b8705069a2fa460089a1155526ae35f8c28847f09ec11f8be9180226863268ba31d0e2c9211fc2d9047e1be432a944b0d9e14e65f7832f97f2147460642418a922fd211fc2d9065e0a5c120823f0e36199c9b186b913410cbe1a8827b184622cc14785390d721c94382832f15322a9453f92d122ee45e229cc5390d3a190438d866713431f9c3138d1b198634842a48c008a730a3c1a8827b13421c9c5f48c23116614e4326888b22ee4b445cf8ba10a5e2e924d0c705065e460c553851d1551266e1a289ca91671b9c4598c0e91b3236419a93fc91b3194c22b82bb0c8a175c95548219b02208435488d893331cac2e448b3916601dc602895997f214645f74945868e468246cc57308ae0aeca23856a91a70074908940b007501de2b88076919b18d439144cb803a132a465c667115d22ee2b9927c8ddb1bfc2e7468f86e24e7233ec6ed0d1e19f49bb48b38dd2300207ac313148903ce9af86a50ae249b2078c66712ad01de2ce920a80eb175c33386430de6255a039c62b197d00b600e865505220f9432286ab15120062014c5d70caa192448d9312803b01d446c80770626232c0798077005a236403a8313005200740ab89d701e2147c0398625133103c6078807513364e3c4ed40f391b201d403b83130e5a00a400e86dd0da2055c039851f13b6275a03bce8100ea236439686e10da203cc8fd80f50ce6499403b88d3119a22cc78240f191b201d439688bb01e21b8245dc07523b2236203ac07513411a5612e86190d2901d645d89c500ea49bc4f948bb80ea22ea475c6550c8501d603a8958919f1ba461448c18522490c45ec6ab07c901d603a8319140a236439788eb003a00a40ac85790b9e1b0c26288d90e5e152c31089ab201501d646792651f4a230428e88bc80e7270c4d9894500ee01d4039815f245a352a6b8cf571ebe35c41368f68a517127c1f152898a8e117a940c547034141361a983829e0f4134783513985ea44e24d5c64d135549ee393936ca27744ec73b527183ea087a932c07500e6065a467ce8100ea01cc0cb88ce9f4b14dc29589b2934326847d285330a4e26ca7d2c99b0a3a2662724ce491f493cae36886e09c9317a47d74dab8fc61aa46c04d51852a0cfa4e5c6550522382c19e86a10d56083438287131ad9216e9ef8d50881310246da89cb20d1102679584091b551a4634883070d261a5c724467d90b619f272bc0550115379e6f38e569c1b38340e581c91d15383600181c71c193a1e0ce8a5a9bcf3a1c0e681c71bcd4186a81802322a203ec86e437f86ea4b341bf5059a9420f02720ce4120c2119c82c4df5812602646fa5161812a458292dc55f097648fa1a0c341210949460ce9382a49312b41f45243868a0ce2910c39922c917e629e85f8a09b1434288904ca2cb01c42569164a427141451343c38a0a013c1e14d678afe16e46b352118a0213fc01d473d8cae1cf2793c15d03e2)) (q (ReplayFast.packedGroup 6 0x25224d0c3cb0c5a4174014407580ea496c4d05475986a1ce23d0c7a123fd01ce2eb8072a8e3193c6e04177a15a26f40bb843f138551be337866d01f94b1e1d09164a4f31ca49f584e309b6455c391866f05d50bc602e82f087e31b4c33380f10e3e0fc493c50038c9a306a7a4c5a10d4603847a48025200535ee3268bc687e3199c2eb83f1097635ec963546985c649b2a29c651182d2b26a46914895832b2455b851915812eee21d844109622eeaa25c4dd13790dd63938667291203c493d828b06e928de51b8fa6a7374e6c6e553e7a7ce3032a23cc4f187214646314e759be239d400143758b460dd2a1ed4110e3950de32186450bb2117aa19d277285e1c822d3c5a71739116622c94318cda19029b2d1ab00b61ec2409c80b102603a49e751b1888236840144ee3a70e027c26591b1007536ae2618a508a9b15349a784f5184928de2eb86670da6246c03a8643146e4d925dac615171d2eae37486eb175614bc5da48cd919a0ce25c6c6531b892d963278ae096b72e345ad8b649ad315fc32c8daa9a9f35a40c3817d1a9d35a66b4817f1dc550b619c837d28570ce4102833ea84f193c57b540d8e061bdca46540b8866173a318c5db0c614d2e4f68fb8a62b4c5424b4631899618c404f9386921324247e18568a61f06c42ba84ff08ba15b2869c51914612f7e07d930e977704542754b8d97762f7c1a98b8c8c77039c07486728c63132c31d863101da434a3a1c6e70e8541769a5940b20be101c82e540b8826100483453f1875a0fb452853e7a7ce30e29f6cae90ca2304a9f4cc4917252de65ca8b78852f194c14e82970c814f9e1de8c1ea17f137432990bea7cb193460f53df8b660d8a9e7c3fb08794f1637486eb176d46f68de8c5ea1a717649c390d30ce544f622a829ca17b1bac5e0502b8c9e19345724fdb9dfe405c1858fce9f6b0f2c89e4ec78b9e172408b8de7896a13a26d1cde71a4d107e6d184250832107c6cf4da1a05642f46d04ebf9d8e539c75f4da39b46106c2098db49b47368c210905e87a300dc1e84e0189824b326f3cde704da38026cdcfb51fb609b46cd53a5a74a35f2795c72d1e5540be9e285e30bca40ba9e2cfcb0bc23f529dcc02507ed4e967e5840b1f9d0b6e0b08642852f0b6c14b5391a70e42bc0b085d921a54e1e32186450142132a89ec1770a71406612e8e009e03040c89e429b9f2e384c14d8fc097ff4064780830b1fa12ff699a839497ef2fdc5ff8bfd18111026020803f000505de0bb84089b4340ac6d05385896a1722436c6a90d4a21b2108c11704214dee6278c5d0b1631b29bbc115011d4dc69719037264d4dbe5e5851d17a93bae9e58eeb223923be36188eea6db15fc1b1536992fe35f29b3cc3b0a3a3142293c527138545162b1820722894d0612e8b1aa5ef356c640825a9327042c8f241b38202264a017c02f0365172e2b885caa2b71c9c8ad515786d6455a057c4a1015d30ce0858c328b8f041c2e344158d4e1052942c72f191d48ce2bc83ce9fe715cc7f94c0f8052303a6fac0951be911e6363847890a301c442851e980da4d027abc09b1ead07e60fc91e889c303dc27049938096264a425c1fb10953d4e0208f528ed706143b5416983ea05a2057c1f5015d46ae32a94929867127c97b4bd381324a1247fc6eb11fd06e68d581b895633e04619485b956214bc5e944158d5a105491943a9875226da338c67110b54d8636b88c9910a1fcc441874111924032554c5cf0bf10dc61b9837115514d562bc93d3025251329a4c35b16154ac607292b0a447083491153398252055a178c2b305e1370e27c858b1b854cd60cb8f172a594cb630a8acaa64b1cbc2e753218e5e152a202c405263b14bc2918b70a5ab14bc98e437f896a12dc1bf51efa64a2dda84ac6c10d862dfa78bc199024e065a389c2050e25380e98691ee974346149918b5c95772aec297933496d3110c22283ef07a506ce1a28037004230cc5d08289036603f2520ca4116d138067018b9b1c023c5a6ced32125a91afe35f8d9c9d7b30ec29b8a7690db42544364d9d8d821b0c5c043ab9116420c69d83590b720eaa20ac59d152e3e1a0bbc1771d7a367420a8da69de74fc444e4c7f86863bca0dacfc3036a31fa293c5270a663092995c5a101f94c6ea6d92e50e394c5e05b8494a62701840f553098dd23c5287fc5790e5e43fa980cfc30acd1bb637986eca5fb0e542e48a7f0b9d30d607380fb09d5172e2cf85ca9857507498b4bb18dd62ec255dcc350a4630aa558cabb15614baea0e8490a1db0814876452b8a56524461252e78ae21c12970cc4d18c24b4628c8c36a3df47bc62b52bd8c3631aa958c34b0aea06ac955c881018a5132952c193032e0154975529f8326065c0a7808aa5371aa42b3509986964262603c0e5180d4a6602f81eaa523159c37d86aea51f0e949aa528d8b62081c2b6527d8fbe065a0e0c129038135fe3288d7ea4df1c9c8ad926d93b6173a932c5710b9e17242cf89da8a5714ac28e8a529fd748c47f54f47a30a3d1c8d9523f8c9a51da91bc39d22c948b639385790c6e456c4ed512d8dce44b2914c345269148460948152a41f19d49a9520b85220cf28f2c17526c147662bb85cea36311743204bf797fe16142c58bf6a32b0d3405f857b03cd21de0ce888b22ee21da6e3ce631b8e3bf2738c6690cd6) (q (ReplayFast.packedGroup 6 0x1b5c37486eb11062d1c5878741082a1c644eb8ad491b322fc32686b30dce222c46c88ef12120bd41ac8478921314745bb48ef8d661b9c3fb87eb27262dfa46cc6b30dce1fdc3f593931609234e45f8a8515260bd455e9095000e193435988d3159e1c9c46c8a9b11de4cb41ba80f107b629e42ce835126122b0a477cc490dae1ba44418ac30e82105438c89d714f1236637583530f11234e35986e706b211e444548bf800e4dba23cd0830f9e11e2458c25d169d21de93a93e890c72294967485f8dce42f231ad275187618d45a9482186a251fa38cc7b12356382c69f80f3004208140de94672406166c22d929a8cfb1964a44467b8a8e42b21bac8cb06e9199637387368c9311bc420843c8c6b050c2f6d1330d121a4c8be45cb8c9a2caa03ac6d300e9090e2ed82428b4f15d448440eb804203aa22cc5d908b1169639785ca8937176489e43ab8dce0eaa21fc6eb10ed0a163748284836b1b1c6e640eb81d606d21eece6313890cc630c867c85f351f446942cb91b22082108c1f722c105de0748fa481e7043c7ab400782ee001c108836b01e60b941b788b128dd03ce0bb800704221ca4079836f12ae1954a5f94731e0903ce0bb87290c4203cc003821106d60be41c6836d06de071436a862905ba22c47d68fd31ef23c1424d904305960a64383865507ba12ec50284bf0c8a40eca0282ab0216199471a886300920cc21eec49b20860b2c0378707207e4cfc0fa90ad0962501481d8a010cca042c72f431183d604a49dd42f982ee08441b680070c4203cc2ba865505ca438c8ef869b0b4909de84a88b88423001c36a81770c4203cc39482e305ca0d2c0e283811452084433686670c520b7c458946f03da1afc1ca831902e610fc27586d7110621ec3d5885f0e821f3c2d38bab11721afc32c90e523de19ec17c827704ba3e741888ff11ed217b402185c707ba4fda2d3c5a70d4a169221fd22d0b46250a108c6550e520b941a58a690e3e1c8c34d86a30da64e1432086430c5242b42fe944509760aac0f084eb072a132421f8fb4800f001c0bb86670cde18d41c682108c6b001c0bb86350cb21884394902b167223ba31ac1770c4203cc00386670daa18a4337866d256245fc00c951727b6372c5f842118daa1922003c6d502ee188407982110e3218d4003836f240a16aa31ac1770c4203cc1088719259a1aec31a4649a256192231ac1770c420dac81593c51851001e1b5800706da0dbc889810d117e4fac916862f0c6a4b8c7da48bf82223a24955802127751c661a587290e3e1c8c8f592050d3616ac80591131e923a42324c629291908460bb862101e60844324836b000e0db431086d5117e425436b887d0f8a4c4409c89a10632340438c85a5021e4262680d02b0c421ca436a80f10c52340461449a18aea0d2c84c81e5021a3db40c846498daa05dc31080f30422481488087290e3e1b4c31486a30e4635ac32484c927364b8c4d046498aea0d2c84c81e501c217f432442118b3a4f6c93c82108cf7318433d8c1c94d322c46e040f382ee03cc5348da9212a1b5c43e87c50d664d9473987a29b831ca439185a10b463c126d4c3490e520dac676c2911bda46ba534c6b3160a2cac3618f1b0c9a21f47398b0f06d652746e040f381e61acc53486890d862dbc5498adb28b235fa59cc6bb1b521afa534c8bf205622d47d1887d0f8a524245fd02b16562d2c89a8b0481e703cc81591ef0d8622fc3d140f382ee0dac07983db8cce49ea079c0f320561b5435f862911de19641ed48efa8e222e43748af087b703cc1b587290e461c7c2d186a723c233b414981bd07b600dc497811325ca46c23d1cbad0a3a2eca0bbc6210f462aec3d18b3911de29640bb8bc10dd60bdc61d92fb0a3a44445678a6917e505de3d188ef292605dc75e47a38f463b8a514c7b105ca026c05c8edd06d2480c35584cb035a382a3d1c8ef0f462fcc34e86550af21cbc51486430cb24f3494154939cc62fcc350869d29611e8e3d18ee2a7c70f94901845e9dc71af43738c29200619342978c128f473b8c3d18c130a6e2932771cb391dc6463443e87c524ea4d963268aad174e4f8c6094ee391de05de36a91ab1dc64d943d882e30046007c012805322a2525431786550692520ca658e8f071a05dc4604b39a9262ce2a58c2e50f62480c7ab8edd8522230490d9229097a3b72514c2e30af20d2415581e7264a28a477e54af8caa0a446b68a891ce20b6aa56c351293b1964914549585c61cbc0cc926513a20e3446054938c421e8c59548ef8c42524c5a98b9311de2be2a49d02b24e952465748ad514f24fe456d548d85ba532a6ebcadb1bae2b7aa41cce319e209b4645547d813a02842b55385869646829acd2311ee14c066409300a04b02e48125299829e4a629aad3850b9d4b9e32c93fe9fd745fc17592651fd54aae2bc834b2555444e2bc93552225402e9738e630af249bc9ee82cf20154b9e2bc872f1d8d3c5e21b81991e2e537289ac6c30dae220c3a091349f471b5c43e87c526b21a4c6144b3b96760674541404d88ae1f8c2b983e514a2130c07c804c9dc746ac02f87b09933081c07e463b88ae1f8c528863b096e326274ece711dc53a3e39792e69b133a7469c826d1d1d26ce6c48fa280eb175c4d98074a253140c894525ba4d242d424840758bae01d43574ac99592) (ReplayFast.packedGroup 6 0x5a43a2929c81b341447e892e301b20ebe0898d7c81b3036496680ff1ec20ebc74d8181039a4b747cf43afa48a3f3406c81171f9e128496680ff19ce3d8497987450e961d34424879d1056135423090ad0a8e1654330941d1faa0ebc2b28987260f072479752f380f64b3407292f31f3d491608b8fcf09424b3407292e7104e20943a48751021e044c7098f611afa119483792451f3d4bce0b9916d19194b9e96681171f9e03fc26a846520a14b8e0069051821e384a006c1171f9e3f4425092cd01fe024c0068eef00da07fc3ad87651046214c26a846108ca3f3485685470a1a164a006cf610126045c7e78fd1094241443fa8169001a4b8c7e6846508994b8e0358d7d219a02141255051a59a045c7e780ff0e8a208c26a846b08ca3f247e690cd085635f401f9050a59b045c7e780e907fa104c2038fc9256a3f2a958ce9b255721e47e643df839a0f7c88740e3883610942078fc91fa6038c7e54879838a0724797812910f149e66be8f6101ca49e294ecd7d1ec24a6e7cf927982e649e2922c173248a323293fcf6d1ddd49e66469275830249168b68e9aa42f1c943679327260e1c7a4e5c6b90e4a4f523e9c3530fa6272a695c1e904f634aa40dc1b10522206a280c1af0a024ff274cce991a8a09b47534d339cfe09b4699481b9336206a5fac6b70dd619348bc86ef22ee2fd233fc3510e3e196433f511d9e8204e4961911ca017193c80546918d6a1a425fac7cd11dd02ee32b8bf501764bda8fcc6551a7e0a4435582da854b193c99782490f921ef415251df8dce4d128dec107255d08960838224a11f240473844698a16100474188091072150a13ec5632821091e3aa8469094e0264081875d0ec2091c13e908ea3633a2499c81eaa35f025c98551ab8f32451c08f81a12353151c2d4517d8a92212a3a1d4270e85338e1268ce322d7516c57b4d779aee363a8b0c72b0dc144f6377933718510a1627c858b050944d62c38bf8932326443874b6b8c3209745b5932ea26724cc9f1512b8d6e39ca039c6552912457403950fba72e4bca775c7f30f9a1f7477550e3868a0a449984dc988120202560c5871b91216e42d8ac09aa714346a94ef18a1a3bc285ed0bd03d5433e58c824915c142f60f38129283d42ce2b893dea1330afc829c2cf1eb540fe21b93d6849705bc0b680e504953c1e37b86f305d246e45cf82be9c072ba41248b329b433c1c7018c5081bf107c06f8da08c770d14394836b1dba33b2026c5730ca6013431d48bd917a382a805c24911fd3fce153824c82cf11ac85981668bdb21f443d883f210617b27f3c5f7206d3ed624e846321bd3eb61998f98920b025c4824fa58ee6200c28a84ab299a0b9a281c503219d3e8e6108b6f06b22f1a783ce032379396623b93989a5f396469781790306351a697ce591a5e34ca51fca7114620d6451f4f039e063c1a7cecfe705a646a27b4c28b057d3d5e15a82e893e314444f84f4981f647e2779d0b5079d0f4601083d093cf279c22f4ee38226023a08ac08f022a173a75ec2d31935349e16e82df1935237612e815f1cb9102e6938df70816237275bc3f907ee03a48b54673896e19ca73dcfcb09563f4250cca190cb6285a73ac13917cd1c762d5871c9c1b39d446e83ff1bef38347928e0d1bee39ea740c573076917ae36285ea9cbf1ae472f49a19342356a72fc72521353916779870c954b066c5524e1d8c9e186432d886e9b9b303c2c28c009b83133c6024dbf959e2d4c0a18c3a9b571ad435b8b329903320424a4d69a77e4e42685c65508ba278c17c4d01a62a13925d8d16d20a524fe3738bb08fc743341f984968c0b1bd430242979b021f8c15d93fd180e081c00e428788ae43ec49f829700460a1a60bce710c11137e07484df279d2eae7388fba96af0a34015473d817a0f2439e4b39a0b63dea4e2c1af138929e63e287d511dd268605f834d0af63d044d081e6817715ec05d8eb694d306b419f4a058616485a4f1cdab0c81275e22a803a893302fc1a686530af608847a081e705160a3c39c812905de244c4f1849885f315d492982f8938b05340f243ef87de4fc24d0c129276d255e4998f209287053c9bf43dd85c60f72499c039253923be88e8dbf27e50a5614a8e8091b3093400348638ca651bc68544519c3a17a4722437193961f8c3ee865910c502de329834505221ec405e80b70936026c5d28ab128560dc4a3784510c89234e1a282910f62126c04d80bd174a2ac45ef80f2917f4b3c6b48d3a852b0a5455840eb8bae194c2b982cb0e32115c7f98b5700ce0aec147803b01d639c45fa93168b3b195c2bb88c312a61a8434e859c8f471fd493f4719817a0f2449f46358cb222ba2f6d24525ce24ca165c45707ca230435482ca8b3b34fc90182e506d114be14888af0cd650b220ac447126503c60788c170a3a304a078c0f1082a14742918c30882b03c4622852f184903c631080f084870bfc12140f1917e234c47788d901e2193428e8b7718921ba461688bf0c9a234c46c88ef01e214745bb863518921bac20a90950dae220c3a0887d0f8a1e8c38c89d7292103c600386b318a21c9c2f68615189a0dd407883db15da16741a89309188117b632685ed1213050c61248ef91b2001c45f90950c9a1acc5828b530e4e23bc67c837501e20f6c56a859d06a24c245a348ef9892)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1f47e482a107fa036400680871afa01ac05784d508c221047098093007e3e7c9038745070211a40b440af8216036441387491f3e515470991711f2d01f67e782a107fa0364006807d1fa216dc2508f61015e3bbc0438d7d293625ac3a681c51056267c86f40af83ea042c25085b701b214340cf80af0b26151c0de8f2f023e2a746ee877d038a20ac4cf84d4837b036409483d9133e06f426a8205104e47a47e3915906be05921ecc1c503a605ac709419f82160364427885310521e7c26a8bf7166101f67b0807d1dde082c977407d9f9e16f408582a107fa067c4cf807d1e5e04a410390910f4606f203ec0d900fa3f3c2de8ed51c26066c0859287033e267c1508c091afa0ff442c8827186613547e584a3093a10c47ea8fcd1fa63b14a0e862107b236e45c54859801a067c06c807d1f9e16f476a8e130136066c0859287181235f4150880722b236c48a58fcb08623f4c1ec8a99075d0f667e3835314420f6419e8bb880fb3f3c0cf899f054230246be85bd02160ff4673879b0f321e7c4038751105636c426a8fcb094612747ea8fcd04c647ac14c807d1c260f84a6f419f83e23f3c2de80d9038a4b043cd8799100e45648a387511b62442c7e58e13097e074c797811f2356452c0cf944f23f6151c2d5820d1f8e35ac1a98858981307c47e785bd02160a841fe80d9001a0114a4d92070e961d341c0879d10562cc40e2899f21be128c9128fd497ef07144cf4beda1b6198a4f6c10b0b763e943cb8b30933f0034230846b1016384a416d1a72995141e7e590cd1fd911a616082ee85432fc42838fc9001a47ec2348a4505423f3c72b85a90a8e03646be949b0e8a1fd47578fcd097627b42d8446988d23f42287ce571af911a68fd86d51ec2141c7e480d9001a16e42348fcb219a3f341cd84a70a1e35f4022841b020e02045fb87450a8e1fd4732844b1f9e118495c450f948a141c7e4818921423bbc7e7850d08262fe2283c00d00c648ac7e585071fa2142c8e2450797e247ec522922b1f960edc09c857f05423f3c2038bf923a6144428785091afa3bbc084820b1ec216c42de84bb09862fb44cf8c091f9a3f54283839d105a420c32d86610f8e07cc8b242a1a3f60a8410592a4a4c3498479752f381b2121423a8e1320a23f328a6d14d13f147165fc840f238948ae031922aa53f018c09492f3253e055a979c06302a653140cb52e78a1a4b647e852cd81b2526c3a6882b1f6a4b32971c00d082610847e48d7d00c6022a8e9c51123a6062477747a58922454c3d251d38a1614447e891d31ddd4b762de8f60a59b43347e652ab885e35f292cc00d248b12c42754541a95215028e2c08b1af946960c490a6a0a3103c64650099cee3cba646d21f1f3d2a5e2888bf881b303647b04957a8723f2a1d7c6791fa905d68b1895681b305cc00680d91afa0ebc7778175238a3a6a46bc46b11ad0ebe1d781831d350ebe06c8d7d001a021a19bc46509a9036603d81811d364964646400da0a20ebc7e88f6103ea045c7e785bb09424b3407f80d909aa209441487510f3a003410f80ab02e6012401f8f9721e235f2006c3371d363d8400680e5038a072492240d9822e3f3c23580d91f910cde08b8fcf075e3f447b085bb09424b3407f8047039a05ac7e480d9234a02aa06cc00d022e3f3c074846108ca38147e6400d8a8e003419b8f2f01b2384c2cac1c91ec1036606c8547066e3cbc00681c51ec2071c74d812b29bd0cde82880d9001a071454b8fc7026a03940dd83371f820ebc7e88201022e3f3c25080ff02263d846be806b20125442006cf61022e3f3c1d78fd10942036407f85bb03ea00347e3906b1dde16542c988530f3e05f410f4595875e14347e8416b88d64694885400d875e3f440fa81171f9e16ec0878e1301b203fc072800d043e05cc0898c8d026205aa006c3af1fa207d408b8fcf0b76024c25092cd01fe1e5c3cf88491056165426a870908ca3f547e6863d20f200343ad929d80e23f2a94dc05502b149e608f8eee875f0ebc7b081171f9e039403d927925563bbc0f885bd253a1d2c3a6879d1056475c96e8fcd20a2073494d52dd822e3f3c24e92e68b8f14442e352b194c63cba955c0d901ca04c40b8529d9afa4b347cf9050a40f16f40c392072111036606c90509fdb3fb47e64167893a3f3206ccf61022635f401f80d9259a045c7e785bd2112061c3a3874b0e9a1d443ce882b1daa3cbc94e8fc9255611842328166a5574b3408b8fcf01fe039483780ab09aa3a6c24e92aaa53b044c6be803f259a42243a6882b0e8e1d4408b8fcf0b7a0364072846b22163ed483792b0a53721e474d47a39f9a151c24e87a31d5d49d60e48547248b2054797484d9e5e059ea248fcc81b3045c7e78fd10b6e3f4406c8fcb021e384c7b0809300e2045c7e784a101fe07d40b3875f20120eba0b3c3af03ea059c32c81171f9e128496680ff01d233946749009104e213426a846108ca11b42358fcd1f92381431e854720f216549c58592a01301ec96680e524e9059e08b8fcf09424b3407f81671f9a0e74232900882cf3f54089807102ce491293ac7492535059e7b081f5022635f408b8fcf09424b3407f80e90cba19840b38fc924ea209c42684d50b2a11842a38e04a4eb4b3407288070e92401c7cf8eef02e649d2922cf610126045c7e792cd01ca) (ReplayFast.packedGroup 6 0x1e6437b87490ea23e7c05583fd08c2323c6f385c8884707dc01f80d90846131c7cf846108ca1d147e6877f289e151c8c083ae800b3d840028fcf0002036c7e485f9001a07142da80d906c6067c7e58407093e11361918417810e3bba191c1f1166214440578796833f10ac96d40058002036c7e485f9001a07142da80d9086a46947778f6116621e6c8ac80051f960e9494f92e72011001606d8fc9234a3bbc0e280d9000216d42fc84351ec22cc43cc87510f3645640f8800d1b8e14440b18005064602ac14c846109d203ec17640db8bf2036a0a9c4b32311036e00680db1dde054c0cf83c19e5e00042da80d908363e7c3a5879d05433b547b0419f810e35f20a9d27f01b7012c0e280010b6a036406d85110a1a3f2c7e881531ec22cc43cc87510156118423389d51f99054e02581c5000216d406c819f08c2054a0cfc001009607142da80d9033e054e05581530ea9067e0ae8dc70096028c0e280d919ce3394674846b08ce3f3c7e6950d0b8642b48668d7d1ec201dca368197128a0ff444d944104aa3c5206dc0011b8e012c0e280d9033e20243aa80db221602ac7e58fcf08c2119c7e690ad0a8e0a8479781f7082d0a8625981c5001a27547e88f6112d64aac274419f838a00042da80d902a71e745988f6081b70e64200804b0b6a03646d883e31f9e036c2568fd51ec20c8c14c8a38800303640068ce705420ff400081531f92067c1e081c5089a118423d8e130096131c6be8439085e021c7e98fcb1dde0e6428887a301561d4c3a7880722b23e947be8e771fa23f5479781d517ba1c4472c47a3800211340cf847b1c2617e60818f60898f3e7c0808eec889b000492c819e8783067c000800d078211ec40543c1878235f40068f61054200042178fcb010e3bbc28884391fa618846278db9218e2f5430c8c4704322afa1e0c2a11c2600040cf84b107820a841fe80d90002067c258800d09d611848cd829910e10f061fe8e1301b20034275846123360a6414d91eb173d067e0a98fc9001a067c0438d7d008a0a841fe83c1098e384c006819f010e35f40a98fc91f9a0e6c3a2874b0fea1e74226820b04063f447b08f2f130e23ec0e28461101511363a284c71c26067c2e3844d1fa6009c0068001033e021c0a982a1088212cc07e82c1098e384c7d08cbb1afa01ac7e68fc919ce07140ee81d31ec21c14797810712d607bc6418fd123e63f522e3c12729bd131e006819f010e054c1508d7d1f923f341cd83fd01b204042339238889b00340cf80871afa054c7e48fcd0736000415083fd01b210b47e584a5089a384c7cf8467191a1d1428587f51fa2112c25a820b098d11367e682a1000210b47e584a502a63f24006819f010e35f4022806b01320ff404d844d038a074c7b08f2f020e42244b581ef0e8a3f443ad84b5041611a616080fc889b016c8f6819f9f9a054c7e4800105420ff4777819f085a10e47e58d7d0a2201144fc880d0e9a0f068448f60833f067c02a80612995067e77780010542067c28685111fa23f2c25a842f0782065c0a885f9218a0fea1e0cd7d1f9a054c7e4800101b207140d98e131976074c0cb85f9112a21ac371419f9dde3f340a98fc900020a841fe80d9033e10bc7e589f9100a20243a890d91cee3cbc1e081c503a63d84709804b020649321e0c0d905420ff4000842f1f9627e440490d902a63f247b081f102c600141e0846108ce11bc70943c185420ff44fc88050ff6054c7e4839b0781067e7778fcd05420ff406c8d7d033e0cdc3a287731cee498219bcd7d01b23e7ca6591711c25067e0a98fc9008a0a841fe80d9038a06cc70981d31ec23cbc89d908882a7000415083fd01b210d42138d7d1f96054c7778511033e3f3464689f91c2620247c490d903a640220cfcd7d1f963bbc28892f324b1054e000800d02a611d492241539f9a0a840008127084e3f2c21a8d7d00c60ff406c819f1f12054c7098c8d0a160cda0cfc2a100023d842138fcb1f9a10d46be83fd038a472c0cf8337a6963f420cfc50b229a261a000cfcf25ba000203ec4651c25000603e8fc91f9e0a841fe80d9001a3d8408580010856021c7e58eef0a22127c00981f1058202bc3cb928707023d6a057c8030ee60f8c00b816280033f3c7b0810b00023f4403e8fc900c60a841fe80d91afa02bc1ec8e13033e3e7c0de81970e9a082c41588791f9a127419b43d982160034405846108fe3f3424e84d5104e20943a4881121120026004844c815f35f47e78f6100023f4403e8fc905420ff406c81c5037a384c0e98f2f03de4b040578eef032e171c8d58fcb26fa0e9497241bd8216036401f8f9f0e8e1d2c3a8879d01563fec76a8461109902be093800110ca3f42000cfcf05420ff406c800d0b6e128405781c500023bbc0438d7d02123d844c3879b0f3e1d244158f9f28aa13547098f9708c20bc2000c0af038a3f3c03e8fc905420ff406c81ff0a1a06f46be80010ee6058c7b0800512b906f605781c51f9e01f47e482a107fa03642158fcb13da3d82057c0af1ec1000628683fd01b200040de8fcb06bf10a47e941bd8b6e06f2000c10903fe00047d29048815f3f3c2db807d1f920a8406c80af1dde143452e8eef0a1a16dc1fe80d9032e10ac21b8fcb1fa63e940dec8330c42150a0cfc0d924224c1c50940af83ea3f3c08584a10b6e)) (q (ReplayFast.packedGroup 6 0x106c287407d82ba001403e8f2f02c64a6c6be41639ec200247e48005000216d406c807b008a065c3a5879d1daa491c70940af800a03647cf8089a9be384a03ec07d02ba004c7e58005000200341b18089032e0552044c055283501f604e815d00da004c7e580091f92001400684bf040e424440a80fd1f9a151c160809902aa3d840cb81f100aa022c2178fcf093a042c9bc4045808a4222009c0050026384c03e85c71ddd01f6044800d000a004c70993510cae00042bb80091f92100406c851117f213747e7848f17da3cbc094909106c5004e04480091f92100400080131f9e137403e8089000200240518577015e194c24b408980123f24200800501b200344058e1301123f3423381631dde3b946be81b31f3e41443a2850b0fea3f446988f61041649d20b1c0891f9a129400680051016384c0048fc908ce012c1cc84010a22416497a4089801a00144058e1307ae00042da80d9015e3bbc28880891cf63d840b194811e5d058e54a8ed4815f00247e48401000a03647728d7d1f3e1d144018e831fa225c41e04089800a00247e48401000216d406c851125ea202486c88391cee150c79780f102523dea009c0091f92100400280010b6a003424f899f020a036c26a8d7d104e021c4038db11ddd002600080130ae200247e580af01123f342d6847d06c502be0048fcb080e103c1f98fce8113001400680132412384c00085710b6a0364252839d011235f40438eef0a223d841f181f102060c8c4048493039243643ce8f2f1fee4a1c40a8357040a3f1a044c4a5000a003400992091c26000406c8f9f20a21d34285882b1fa2058c2e08fce80fb2a5c777401380263f3c0048fcb215635f420780131f9e42ac6be80051f12384c0048fcb00c603647cf87450ee6056409381291dde3cbc2888e76802700247e5800501b2003424f84070026209c411874901123f3403e8e131f3e35f40438eef1ec214440f880ae80fb11fc405401380123f2c03e8407093e018c00085b5002635f408484d508c20f4a009c0091f961314000800d010e3bbc9928f6100260b047ad407d880e127c002800d074e3f34044882702c635f4a6283c71ec2210403e8c3282c700042da8109084601f426a4089880e001400085b501b2201c3a489f923a635f47cf8f6107b2384a004c063001a0e940048d7d085602240c48eef25ce058c7e792e317f1058e0048d7d074a428a004c00928723f3a004c0091c26058c1d28001048211842328fcd014212e485682a11faa19e495f8fd28543131400682d501fa16948dc424181b210847cf874d10561d2c3ce8101000a00042da84d5094212747e88fcd21220a847974009800a0364006880b1f1211fc2308fcf1f9a12741208d7d021210842118827104a1d24408800901010906031800d0856022a0b1c3a5000a00042da80d9001a046409381291dde3cbc036809503ee0904709880b1f123f3c20b92e702c61df44158423298a35f2211c0051f123f3c006880b000216d4084842102cd105e23f8fcd093a0ff421584291afa04240b388230eb60b044164241824e3bbc0948f2f074a09042158429084e35f47e98fcf0b2a108a120c1271dde04a479781f7023200042da80d925ce058c8ac879b054106f67e78fd30966435a06dc005000216d406c899f2936479c86f400580020014709844d01b2036c7e481bd1f9e3d840e98f2f03de16d40e2810b043e1e6c3a4949b1afa1e7c41588070f2e104c1b1841704823f2c8e986628483090485684d508c63f3220bc0d901b63f240de8fcf000a384c7b081d31e5e07bc00085b5038a042c10f879b0e92526c6be8799228e00342a3944f082d0906251849d1faa09047e6444d81b2036c7e481bd1f9e00147098f6103a63cbc0f780010b6a0714085821f0f361d24a4d8d7d0f3e20ac3cb846106c61d8c20984d509463f54120cec50c7a3f1c9828fc0837b036c7e480051c263d840e98f2f03de00040e285b501b206f46be8045020e087c3cd8749083602020dec0051c26074c79781dd00b60714000800d037a12cc217808903123bbc274811f0b6a339c23d84891f9a42947e885490a1a129c42541bd81b63f240028e1303a63cbc0ee80010af2339c7e58401037a11ec26e84891f9a42947e8856b0a1609020dec0db1f920e6403880051c26074c797809503ba016c000800d19ce031412782b3209e42947cb8fc11fa201441158e83100a1ccc043927881b700147098f6103a63cbc0f781c50002036ca1c81bd07e742ac6be41bd9f9616d406c8107043e1e6c3a485f51f2e103ca2a40db800a384c7b081d31e5e07bc0e280010b6a03647e7810b043e1e6c3cf87491056036c1f98d7d274a06f21f9cfcf01b63f2c24f8f61000216d406c81c502160034203844c81b7003406d94ff1af9036e0028e131ec2074c79781ef000216d406c81c51f9e042c10f879f10561e6c3a480db037b51547cb82f102cf118423f816709a9036e2108fce800b00042bc81c50b6a028c06d8fc9000a35f47b084ad1f9e06f41fe8c8f274a1bcc1d283f327c106f608080d91f3e06f43a58fd10f3a49c2256c4ad1e5e3d840028d7d01b63f24000809d020207142da80d928723f2c2078f9f0e961e7410f898703e63f4453f8fc6895b3d840028d7d007e040405180010af207142da80d9001a066c76a81e70f36) (q (ReplayFast.packedGroup 6 0x11bc230847f1f92013c28284130212135441387fd078904260cb8fcf02163d82034cd7d021201a20cbc1891c26111c0068ce708f6065c7e881d9038a11bc6be8069020e3d820ecc1d90aca339c00681891c26065c7e8847b04a62e742378f891ec235f44b58fc884a707642ae8001001a0624709847b09623a6c7af825301863e2c7c4931f00423f2407881bb0a0a2adc1a2865525ae4402129c1d919ce00340c48e13032e3f4423d80a1088e494c7b080cf048235f408380688483014c086803b05aa2672067c5b900023a6c06c8397074e0eb47e48fcb0a0a100428580ce83b3339c00681891c26065c7e8847b0962000474d80d91cb642b422f8fc91f960e5c7b085050802289a0cbc47b0142158c103827d118e00dc01285d903b2421406286551ada4294a3791688313000474d800d0146011c7b08103039a065c00b8fd103123cbc2b182070b5a3d7c7e4850504823bbc8f285b50bf909062b189710482070c1a38601186906267b081971fa2000474d81cd002e04740f781bd04160a843b68a6703123f243cc85ad228e4a020cbc44704a6000474d80d9020607d40e685b9002e087c0b1879b1f92201c741819684a735f40808068811311ec866842d085e3f4c1788d7280d33f3405080011d3635f4020806b01b200340348fcf084216dc25080810e8a1d2c3a688030ee6203c41c882b1e2213547778461048e02247e485051d0614fc7e590ad259a50742a384450bba17dc0ae8fd501fa0b04a09858f000a26fc3ad42479092200c25085b71f9a036425c84bd1f963f5428586792492179c32d928b0a86197436b8591073e2f3c882408980d23f3c2db8d7d0842128406c80011d360104040874d105613542308e050a8e0f2c6be8fcf0842000474d80d9008202043a287731e223bbc0ae8849100616dc25080891f96110c285861325160fa42c98591074208042f5408981120d7a0aec0011d36080c9588f6080d335f400684b100d213ac0008e9b00820364230847b08ea384c7e4841b098e07347b0406980023a6c6be80d900d2137423a8fc90257106c2828199148501a66be800d048e01a41b094cb084e0bc47e58e1302ba04ac79742478b6a000474d804101b23f2420d850501021d143a5880310723a0c2a28fcb075a48bc3108fd281b7000474d804101b212c42598fcd1f96103c28580aba43e020200bc0011d36005c08d8eef023a036a00bc0011d36011c06c8fcf002e091c03c80ab1afa226c14c84c708c2094c082c29901460034819829a8157005c00694ff0156118400b8247074e4732055cfcf1f9604140008e9b008e02ac3ac882b18663d8203cc40700f23f2a123c0171f9e04140008e9b008e03640068fcd08ca02ac3a9876d0292091c6be833707fa531219bc01701b2000474d80471f9e3f3423282471afa041405587591056127400684d50a321ed4a7f8fca848f108426340179f9e3f24885874f0fea005c1fe83ff0a0d005e7e78fc901b2000474d910b0ea61db408285051fae005c46b4241a58a53dc0e1414783e2000474d811b00da07340818047013203640068ce519d2443c1ef877521b216d43a887a720de051c23084671f92016421a83cd13be0e5c7e88247003506260008e9b038e047406c82411fae06246be42a1801a3d7c25880011d361e0c92a8b9f05a631ea120c0011d3607bc5378fcf020e261c3b58fd11f9227742d68fcb0a8e103c53141bd83de000474d811d1dde06f46be81071ea61dac3c18fc90342151c2d641bd8002064c7778e9b023a03648538fc91fae1da43b99461032f54347e5415d8b6a05747b041899f92058e1d384752399057604984ab00e2000474d80d9001a07d408181cd255e087c160879b1ebe45641018eef0a2a4a4a095c0011d3616d40e580af80023a6c08e84ab01b2142c42585470b5a3f2403ece8325523f5a002c00d000a53fc00283a500fa437425f836280fb3f3c6be810900023a6c02080d907fa10a40408fd30e961e7403e8089804e003433c83eb1fa901f62da83630027000474d80d90416081c7778f611e5e071c5984009a936479c7da400580023a6c7e4804f1f9e00342828413000a3bbc08d8f6106c607c425f8917039a071c7098f2f040e13dc2e78727001100167e48fcf0826000474d8505009e0d8c25f820b000a15e42e786f70e4e0794004c5b30a8e158c7948fcc800b0d8c7b08fc91f9e104c0008e9b0a0a00140cc8009154e10c47e986e50c422ada004c20b00023a6c00681cd038e384c7978053018613dc4b887a4800b000474d80d9277a283c0e38f2e800300140048fc900fa3bbc09380011f9e267c7728d7d04820222000c00100fa3bbc09380091f9200147728d7d083602ba000c0131f9612cc00090dd000a430a000c00d000a000426e880b1c261d2c3ce807d1dde16d406c8f611daa036e7b68f2e80fb004c7e58005000216d406c800d19ce01f401b812b025a04a4797815d02c6036c7e78189066e1d143a587730f3a39dc97384dd10163d8476a8e12831312cc21690d681b7058c6be807d00263f2c0048fc919ce036c25183e11fa9058e03e80131f96339c0b18fcf031210c47e983e1075d06260098fcb00020d8c25f92ec82c701f401b801321463f2a0aec12d025600dc0098fcb00123f2467383fd082610640de407d80123f24006807d07fa) (ReplayFast.packedGroup 6 0x3cbc1558fcf038e1dac4fd8fc8801702247ea80791f8e3f440028fcd00023a6c00681630016033c83c801d040e082c7978193023a071c0a490a71f920e6c53383c310021dc20a4c0011d363f440448fd5001a01e47e381630016033c83c801d040e3cbc0e3811d04163bbc0f980d91f9e16f448b83231f92067c7e5400b9fa200147e680011d3601b400580711dde3f2c0b38fcf033e3f2428284630291059e0388fcb00023a6c4ee842f1f9214144cb41639fa2000474d80d90216040c7e78e1301360064105819321563f242828a52819f3f440448fd5098601e47e381f3000a3f3404c80011d3600348e3875b0ea21e5c0628e130136033c0e38f2f040e0b5407e40cf83e600147e680990eb61e5c3af87fd01b24abc96085b51f9e361421a80cf1f9103160f980011d3603640e680170eba087414c83811471022603c8fc703e600147e6809900023a6c16680c51f92058c70980470206005c04483f3020b01ac0c44089818a3f247e883fd020a35f42078088820b058c709801700023a6c08180c51f9201e47e382cd03e63f440028fcd013227747e58071081a471c7e9875122be04143ae4163818a3f247e8800d19ce058c1fe80af1f9e12d44fd8f89090a059a0b1c0791f8e0b340f980051f9a02640008e9b02c635f40358041020e062689b908882c703147e480791f8e0b347e8800d19ce067c7e5807102c63f3c25a89fb1f12121421a8167869a165c85284e682c707cc0028fcd01320364006810b0b7a517c957882b021307140b38840818b01e47e382cd03e600147e6809900023a6c06c8505008a35f4062806d001601c47778fcb026a384c084814908c63f3c2178996829300147e6839b00023a6c02780d9077e1fe43ff87f50ede112c0a48547038a071c9628f2e826b119c92040c5800a3f3404c80791f8e07cc16680451afa000474d80c50212384c0818467294a471a084c3fd12fd03160028fcd013201e47e381f3059a01146be80011d361414062810b02063f3c7098efb1fa6033c3fc880308063f2c2178bee819f00147e6839b00020f0c74d40c5800a3f3404c81f3059a01146be839b00023a6c282804f01b21d7c8e3876d0ffa45bc1df846108ce384c029846f021a071414c8fd7002a413c3f08fc0808b01ac20d8107226e011203ccfd1000a3f340008e9b001a083403c84b516ea3f040628fc9009e14141cd80cf1afa0664035841b020e01143a387490ff60efc2338e1301362a647ea91af03de07c47978eef025e4742067c0011d3603147e485051fa200147e680d9001a033c7ea8ec51532384c04e84672482047479740cf80023a6c0628fc9009e3f44106800d00f212d45ba8fc1000a3f341638a7f013a026c79781e111ca384c453846721dd031603c83f300f203142078956818b041c0008e9b00823f4403c90890e8e1d440628e13039a02a414c82d30999031604d8a7e80f33f440028fcd00023a6c06c800d1f9e005c08585bd1c26026c54c8fd500f235f40208009084242247e487450e9a017c3d7882b02ce031482782f105323f047cb822b0fc101e600b8e131f9e3f440028fcd00023a6c0848fcb00f23f2423180cf026901e67e7800d1fa2005c709809b15323f5433c8fd3086e01e209ac46312c101e600b80788213003404d820d097e0b4c07e40af87fa104c2038fc901134b6c7e5407992fe384a00bc0011d36073400b4069a51a16a2007c2e70a2a1df440692f4800b0624709806900a601e40028fc908fe10ac73c4005800a071403c83ad0972003c79781091fa207ec0008e9b023a062470980d91fae1da43bf81a10a8e117c23d8fcf122e3d82002c0790312384c034805302123f440078f2f00023a6c06c800d018611ec23f8fcf1f92104c2db85050112151436a8005026a216a044c0011d36047406c88350f4e04d47eb40798312384c034805302123f440008e9b001a3f2c28580790186118423d847f1f9e3f2433194a112c101e60848fd11f96142c73d806900023a6c0078f2f023a062470980d9038a01f47e4847f02c63f3c03c85b717f2212c21b85471fa64604817860b06c6311a034c1091fa2003c79781891c26111c0068d7d00d23f3c258847b01120bc47e5840f032e0714a5180ae832f142c0008e9b01b23e240788fc90a0a150474141098212062470980011d3611fc7e48505009e11ec7e7841308c2003c797811d01b2065c7eb877110020f120cbc0011d3604d60e38f608213000474d81091f9212ec0078f2f0312384c09a802500a6117c6be85470836298c7b0413582123f240c48e13001a030c0e28f6100023a6c0078f2f023a03647eb876d03de245c7e782a1041606f2084c1891c26017c1d383d2801f062470980a1001a003c7e884bb0ac6081c07e8109038a42440df8021026a03041698d3e8213065c7e781891c26003c7e884bb0ac6396c7e480011d36141402781091dde3d842de89928213003c7e8812f10c9033e3fe88271865003e0cb8fcf0312384c22380011d3603642db806902123d840fa80cf0216087c3cd879722b220dc7888eef040604bc0078fc908fe01e40ec84b9253a091a0ecc0a1001a090407e400f821616dc06c81f5043e1e6c41b876d0f2e028422380011d3600342098a670016003c123846902d104260c48e13088e065c7e780690b6e12840008e9b038a)))) (q (q (ReplayFast.packedGroup 6 0x473c6a54241833a52e471842358cce5214465828b242d08be89892ce81c70c5c071421f8dd21bbc3ee90b1278638c42c6822f1ae908761ad938283f7464c8c241f1828630c20f7c4511ca90766a3789f2839b0d2475441bf897e38020dec5771b7906e69df923a83432a2c184419f82861a420cbc197094e12bc8324197a0c612a48364189a7923eaa0b3c293069d058e778826d1aa5057681791c8829309b4724414795f209245a9413f86d2478209ac7050d420ce2097ce71115d04ae35a86b71601042e09f813d16010426a1b8bdf2451038e12e800081b73a5c752826d1a8503668f785271b3a137406b936f23b20d8c393857f26ce0d64907889881af149c9908d9c801f481400740cf8af60d3405f8d2b0441031667c8b50815f54b40c940ab8aee4b5a04ed3ef1b29022632a943080fb193c5a1404f8aea206a020c17f1ac9009e214912e802f28741248a22802715dc2bc80f0801f1ca41758e87273900366128a5f0a623112005d4db294e2faa004c4c1096e10ea002c0e705aa3332000cf61001e005c7098013000201ac9b440018016003c7e785bb021600147e684a703ea02640008e9b01b2009c3af91c7255e45648b781c5038e3cbc03e80091f92002c0008e9b074a00347888eee801b003400780171c2600247e4805f01820a6404d812f258a0e8c01d81b9063a0cd411391b71f81009e0048fc90026009c777804f00fa4a3c0208fd480fb003c7e78fcb080e00147e6839d100e003c7e78089251501e611a8302809f003c00b8e1300123f2402f809b00163f3c2dd810b03ea15fc00280011d360364006879b043e07140e380c124123cbc15582b3025e4b1498090e10acd009e160800f00163f3c2dd810b03ea036400680411faa009c8ac879b2a1d009e0008e9b023600247e480130016036401340418582003c00b8e1300123f2402f800d19ce0b341638fc71f82413c155848d09160e2c176402785ce4a3c7e540098026003c00b8e1300163f3c2dd80051f9a036400493688027002c0078fcf0b76042c0028fcd094e000474d83fd00263f24027839b08c6135441387fd1295004e0138fcb07fa003c00b8e1300163f3c2dd81f5000a3f3404c80011d3600342158d7d00d6010420b8012804f0ff400780171c26002c7e785bb021607d40028fcd01b200341ce80271f92142c9458809100e1e7441381092581009e0028fcd073a002c0078fcf0b76042c253846309aa209c04488072515004e0e28840801f004c7e480051f9a000474d800b004e3cbc03c80051f9a02640098fc90016129c0fa800f008a35f40008e9b0a0a0e6c06c83fd085e289c7e540798132129c0fa800f008a35f47b68078804f04740e3854914ce493c4e3400f8016003400780271afa01f40448e851f950226285800a80fb10bc03e4027801e0b040058089013a009c03ec50b1f95009e1fe80011d360034259842d1fa63c440138eef00fa03f204ec01300f602ba03ec0051f9a080ca03815c801f03340008e9b00263f2402780051f9a03640078eef00fa35f404e80c51f9623cc05540c58582003425992c907f22fe4019841d0fbe3f4c7e385f7059a3f52057cd7d1f92000474d80d9025502760008e9b00263f24027800b01b20ff4040874b107216e47d8407d800a3f340098fc90736002c0008e9b01b201f41fe842f24263f2a03ec00f1dde0b040098fc900023a6c03e811d1e5e027410188891f9610045fc407d801e3bbc9338f9701ae03340098fc9001607d40028fcd00023a6c06c800d00fa3f0483c82c704563f1c7ea8bd324c636143ce809d013616d45cd821e80fb003c77782c100263f2400580011d36036404f80af1faa0b347e3820911123f2c03e80011d3607140e68a211c2502be0028fcd0016129c0008e9b0032361410185b51e5e071c8be400f800a3f340098fc900023a6c005910f011235f40a38e1312fe000474d811b000a3f3425380d907fa10bc0078fca811343643a591590f36033416080011d36004c7e4804f001607d406c800d00f6020447983fd096613b42da92f10445004e00581f500023a6c06c8013018a3bbc067910f22b21e6c04482c1019a02ba044c00b018a3bbc06780011d36046c04483fd000a3f3425381f5013203647c98107298e35f2067c51512ad031600990ab1afa0314797809d0406041c03580051f9a002c25381f50132036400685b901b611a48de40c59afa041c0008e9b00d6004c0028fcd0016129c0fa809901b215244e3914f0efe1d843cb82c1015f4bc410e40898026002c0fa80011d3616e41f98041808242248bd91d68027000474d81c5039a3e24709400b800a3f347e8800b094a12747e58fcf002627747e440139fa200147e6800b094a3f2c24e8fcf09523f5400980011d3602246be804121121d1c3fd850507360efc23384491c26298c04d8f2f040e0062044cfd1000a3f3400584a51f9612747e7842f25b63f2403c820b28ba4b2203cc0011d3614140028fcd01b23bbc0c9811b1e7204d4709401387fa4b6c7e484190025002e7e8800b00f202bc7e7407981123f5400580e31afa01e48558fc880f302247ea800b07fa100420c8fcb00273f9c7e9400b81123f5403c8fc703e63f440028fcd0132000474d800d001635f40208107211204143a3874b20f21d443ce801d018a004c1038e130b7a) (ReplayFast.packedGroup 6 0x29409c8f2b23f606d408280a303f904160e881b50d6e048405281390e5a1b8435d8f2b020a07c46188c150b0e028c55a864d002a2ebc63f911a83e304140da8121014a04e479580a30a3207c2082c1d1036a04e439686e10d4e47ec6e3819303323db423782e70e0615c43029359020a0d9c19f831b0f620baa0e8c1b5014a04e43968f2b014607440f88577058d07f65688143187907c60f88ac683a3048428c8f2b014a30da0dac0a51e56285c6e38121036a295428c8a6c836b0504092c525186104860528f2b184e04e479580a51682050c0a08abf01462982082d1fb1e66064a052c0a501973cac12e80afa0ce0002052c0af014a2dda057c1391b8e028c0578b711862149451640af9b8e04e40518b050282434c51740a386961cb437086a723f64ab499a819301460b4c0898f6d041200848ee82eb232a413c74940a78a322d2a052cb0502862a4a051c72d015e0e52038d497187101b616a8ebc80d349cc6c8404180823b7a026ca7314be28cc12e8edf0a223d8a022ca73142a406451940158b0e1b1c38386e70b6a013432684d100d2196c32f866100e20cdc88d8e73111621d40da91170a321494290835d106245dc3c9881f042e383c036801503360c7c0e48211024a11c427884fb088e029422740158b0e013432684d10b6a1b1c034865f0cc21b9c038911b036a445c292835d111645dc43a881f042e383c383865b0a421e4c03680a31ce620c428c8337038a0c7400a847108e60744223804524420e6ca70851703fa113c27883a3014b205c2b789b90ec900562c3804d0c9a13442da86c700d2197c33086e700e2446c0da91170a4a0d74445917710ea207c10b8e0f0e0e196c290879300da028c739883106aa1cdc0e2831d014a029c42e8105002a032c09081250a1207f41d18d6121423d320fecf0d21423562092c517258e1a62090c6e70b0e1484330865b0d8e1a5c17d85172442214443040cb89fa0bf409240a3838a0c7405180a703923d541d18f13002b07f48aa91d5002a0484141832a814711842398e51008a11bc6d9406d88c2071418e913f180e01b42d884bb097e028c0e48473076e01149108e4108de369a051c0a301960e8c7a792371e95032e78792371e15028e28891551e9604640dd406d88c2081c10580a31db601b4a70915503a2005409080a71ba1028e0e281c703920844734880b1bc101c602684610c9a134403486610cbe16d438380a30b5244fc2a380cb0426085c107807107ce16c4682820704160d6c6608211196101c625d84bf1a2a343c04c80712759032e38385b501460134230913f09a23342051c04d08c2193426880690cc2196c2c38d1d19a616d427283fd042e083c88084b30962344468c839d01324592034cff51e3a2282026c069009a4b42034c29b00d20f1431286d10786194c48085d7038a0c74065845701d6459c15d891b050e196413d860d084e3fd436e8389113a1cb405187bb16ca0a8c57040cb80d20f1431286d10786032c2eb85870e0e1b9c2da85a9079a06749fd9005108e441c32c87dd179a3eec621827b05ae0cac343888b0dba19dc33a872d0e7241c21e6c6250da21b743968bd680d316d45f883c3009a148c63481c50b0e1b1c03483cd113a40545c843cd8a4620fc9fd8c5c80d3194c480916701d6196459b8742809b0f0c29185dd0cb6467c44e883f27f6149428c8c39063a30b40e287070b6a15cc22b804d14a61aa43518d8100d23ae42619123172a3e145e543c58a4208721e1c51918250f062928b4a877f134432686b51d96427c3a0867e875f0d3437f933c875b06b424d93d50996194c55887130c850e9e17a91f512f50e86368938c873f0d3475443978d86235209fd3c7027d0e2e037890486ff19547b44371a07e496a178c0f905e10d86098816c86bf08147d640cb8cd2032a1abc39328d10d3e0498f008687015456443398e02233219bc6e91b850cd632782a2864717641f742f181f60dfa176c5d70c610b9e39582c78dca0f3c2e4934b08724b2c952802110c90a86359913c853708644c842938d6e36ec12492b2843b2db44e18c0d043a2f1459282f511662fbc163829317460a6c5558f3125f653aca1a8be9033a3a04600429b8536303c150913518090a8614d857f13864e9c606429397de0a6c2bf89c3181a2c9417a88b305264bec55582a1274e3012163cbef053615fc10e8bc5164a0bd460788b306b62e8c14992fb15560a8477e8c04854344d46074293843a2f141a1829b13863034a1a8be905263a046e68c0485372c9417a8c0f0d9222cc14d8aab17de4fe497d87c3286a420c80a88690e1652b45d1429b92b2301410e8bc50696270c6068b2511662fbc14d83510b9a0c4c524829324290a6e5f78959180a15e410e8bc506962c946078869113a1f1441f8a7917464d1c8ed81e51802066c813421d843a30145b68c0f226a47f210ec9c3181a303c5b68359043a22cc6118f1515c60d1484f82938c9602ac5f4421d974608746028bf91582303a10ecba30a722db410e8293181e0d54a0486d12832302a10ecc0f17d20a84555829b1816175c1b88c01033a08745fc42a197d250d46079423180a47f43e98dcc8537303c1aa94188527303c1aa829315c6355459242938c5e508c55588b3164a0bdc97d8bee84a7184c59e424785ba35940c1817d1a6e)) (q (ReplayFast.packedGroup 6 0xf4c4db805f02fd0a8e08a872d0b9e138c0518313001a01fc35c926906864a549e981cd01eb03d4082429ba0ce1e1a123c0250e5a173c27180a30626452408a89330d7234f412792e9042f1cb4051831300fe05fe69793d302fd003e39685cf09c6172405185a306ae003a0bfc00d01460c4c39686b90332041208ac72d0b9e138c9aa80a3062601fc9c783fd0b6a002435c838102fe04540a9842f006e009465f81571a5e24cc6b8838d1a7a42bc127878727a628640018d891d32040c0f982230f361d246e48d3704de34d20ccc1cd002d05fe9c7872d04220fec26d85c4822b09a407d8f44820b249c4af400981460c4c39681050aee00249349429217e0452004c17f01460c4c0048a230e5a04142bb807f1a5d041600680a306260664004c009014615dc1c88ef681eb005c28f8e0280ff50bc2e440098e5a03d41d0800901460c4c006812500fe0414518407f80fe084e28c8a52801303d40bf800900163a043c080a306261ae410986d90c4a140c499916320b64504128816d1f1e017426f8247087a135c10b8e070b5634bc1038044842f084c31280091d021ae405186d90a06416c7c7825100ba091c189816d02fe1e0410b4247885a4baa10bc00d0b52028c1898217124e39aa109c17f107600240058e810f02028c189872d0dba24cc35386d12282253c8b1905b09160f24240816d0076372c119838d01f20d0469780448017028c18990f0801320ec740865706921e040bf80a306261cb4005926904963b8c15f838d022617bc1098009048e10c4493800d0b52368473542478dba1a8c368864108ee30aa004c63d06e21b743688008842732fc64d863d06e1002e0518313148a3a040bf87811076091c2d48cbf0c4a1ae405190cb062643a4143942f1a5e0e349c08c9b26ea081c6f6800b008a48241094287a2524662123c0a3048e0e3497f424781460c4c3968927048e1b746d080db148a3824312899d04cd091e36886cf20ce368406d4217949e049628f8124842312fc9728625112d05fe05183130f0205520a8d269217904f686692c9092104162928a3280ff29b45b58a1a801b003439686d10dba028c1898a5f0c4a2fe429a8c24801b3134051831300fe2dfc12e90f122820034082818504210416051831314bd003662680a30626003403f8b7f04ba43c482d816d2282224469b8e5d02fe297a060d07302fa352a03fc0a3001a0c4c0aa8c4d167e028c189800d00fe297c0608105027a2af2082d06716fe097473f817d1cb903061898f6d24ba05b4125803504ce368c55e407f81460c4c934807f001a0544060800d01460c4c0aa81048183028c18992690e5a1ae40b6816f004200dc07280f901820fec32b83b50776084e243843c82a300340518313041e00340a8805f28c50546051831324d201fc00681510209083e0b6802128c505460a888128217040c3ab80a902161d3c037943a82f334d473e8e6d0812510a085cd37030e39fa052c26b21e60b74921408f86de276a046ca0d02162a3c0a08a7a80ff028c1898a5f17f2083c00680a3062601fc04680a504ba084c047824b01ce09a40c181791dbd084e09c80a306260844133803502da34ba108c1831ac90296581813d152102365fc820f001a028c189808d014a055403f861d0d72351429d86d916fa097469b83b11a5d02965fc93d7011e25249bb80e704d2084412e80a484233a8c2098e9e811b2fe400680a306260844541808d041e028c1088b0304ba2fe403f8247042634dc69c8d2704d643cc5a291e12691084e051800d06260552108cbf9001a084429a8aae84232fe40518313042202369eb8f39011e25240468eb726ee417407280211c1a519c779421197f201fc107800d01460c4c0aa853516e21b2c12e8247074e34dc693826b21e6292c8f0835b1751083e051831314c22fe429a8c2683fb175c2fb90ad0c810036006872d03fa083c1d08b40841f07f4006820f04261894051831314c2508c1084213801a1cb436e86d1189908466138531188d083e006872d041e1b7465f86d118a62e0457786e700f9083e0fe800d0c4a31320fec7810e5a07f407ac0f5014507f62bc8ec683e3219c897841e801b2cfc0068aed16d62dfa0e8c6e71c3900260048a46836b3e04455400d96fe003434a835106b6276476e8bb2801b0d2c05183130d7219546288e91001904864999219129d04166978a5e814f14c459740a38146029c58240cba0b6468a052c53b16f9028e8fd80a71726029c39680a516fe196c35b80a32176184c370810506121f243a0900d01962b6a082c72d014e2dfc35b86e128b2032e08280a50cb61cb485d8613019504163268b6f06ca2ddc28c8b8881971b9c43740a7819602960528f2b25c10296795872d0dc20294326864f020a3074795872d0dc20d9457780a70a3e287a082cc1506ca2baa052cf2b23f6029463540a78aee0b9a052c6e7014a028c7958b4d171d02960528f2b166902967958b41014e1cb40528105058e47ec79589390e5a1b8435186a70ae218149ac82d3244652bc17541058e5a3cac85d85c906c61c0c5fe84390c55029628f8a22814704e40908105014a371c05181998782288a052c0a50e5a04e47958105166a048485d8a17150e06d459385190a0a2d2c9908193033211bc78b8f6d1be106d60528f2b020a2cd428d8120820b) (q (ReplayFast.packedGroup 6 0xec147899d277e423c16d410d8caa06bc17681ab00723a7468540d5835e15d400e834d03d6468c1bf82ee80b71b44790401d869a1ae402d872501b6007404a809912fa27a449b87670fb62114069ccbd13810346705829106020cf41b981d881931d9c49d405b817e0a6406480d101a6035404a8099012e016c086801d029226344d489e517721934718821f0fb61a146ae4149812a0264049809702c62064238816d130504364fe815f136100761a6801d016602e44fa8091012a025c7058655117a0a441808ec9270e3cf419e8a991e3216ec79f405b803a02fc2ba805b029202fc04a8097009e04340b78095012e13444d889691c621f74452870f134905be1558f3c82933b2444793c0821b025404b898312ca193452d892280b7007405c80bf1352193402789fd0dce263404a8097177238c43ee88a500b6169c2bf901512a9016e04a8097051e32e4377401d821a1bcc392805b029206ac0d780b301720bb43208647051e007417c416d92d2269c8848e3082c7025404b917702c6262c4f78e3112ed058e8bb9107012a026404b85510aa636bc4c0415f812a026404989ef13c211c442191be829327d40868725131e282c04a895b13822ca44f4405b821a1c94379809100b6049605980b9017e013c0d481ad052204bc04782ed1ad1016e02d803708ba46e4842405b821a1c945ee86f3017202fc02d82f91e92117a02dc0b3017e016c4ce81ab08b6423c857410d83b61ae41cf4021a8460082085ce1b1ca617a47214021822a18cc092810b271e15e439593b5068e48cc26d85c9004207541038f65029210e436e8cbf0b661a8c2b18a50804315e439585c9068e4e3c0af81dd021a3a2401088650293064469781491445057e50080950126025c6f58df5123618f46f48dfd0bd2178c6f9842d1bf50496395854b021724dc0858347274e15fc0af812512da259c28d8972824b024c04b812482bf025404c809712162434488890712061d9c36687db0652211448e8cbd00ee24520a9c093012e0cd4327908c8293024c04b88ad116e04963b387d90f7a0cd208ac009140d042e31993b4820b32f441e8d8e81eb1f5c3b340ef812a026465e907b136903b65008093012e03b40778e111c2a18f42f08e1e81db28040768093012e38a431e81ee81df024c2f185e51c8e18f471140ed8132024c7268e1681b718cc8d040c7813e028407680ef0821030604782508147045c27286571a01023e01c805a80ff1bbc61487cd176a4c8c67c405b8caa176c02d405f8caa094411b805b851e0102026c03b174a51ea022c0a113ad0106321911f0c8d00f60a4809c802f09b47db400d994a1c12004c009001a04940518313001200341098c310a3e29aa007cde30a22390a005c21125b100260518313001a0024005821d0a520032005c21d0a36294a004c009001a028c189938f001e1bfc381857902aa00f4934824b0016010465f8d27086242d481f8045124e013402d8017149a0afc75f838d0c7a326a02dc8dd0a3e2dda026ca730a3e30da022c15502090106007800d01460c4c01e92690af215c400480410b8248c42f79149004a50440aa8045149a249c75f404582aa249c75f851f182501060518313007a010485a836280831cb400786ff01460c4c01e8571271e002436e86a3008203dc072914906c6009433989bd0c81010639686dd0d46003c37f80a3062600f42b8800906c6136c2719149003e00944ed89bd2419002e005803d801e4e3c004872d007a1b3c020804d1266458c90c92ff24d64c6c047843c80831cb401e80a306261b3ca19938f1a4e003c2bc81550ae21c0c35c8d2f00824c6c0df8033006e34949af84e10b4603f4a33810f008901060518313007a1cb400686cf2866003c2bc81550e060e340da92ff26ea168c78280f4807b028c00783130af205542b886ff271e002435c803d285e17049188d2f27361b6414380410c9210f44978045040e519a020c32325c900f6020800f0ae215e49c785b501460d8c26d84e3071a028c189815500120e0483390af007a054c1fd8d71053600dc0128a1902da030c6c480db1a5e000c38482cd03e612bc468834e807b42bc051906706260554004800d00be0a6c01e84411432016c497816c80bf42bc0519067062605541fe86d90866249c004800d01460c4c35c83811b12036c100805b1eda0d840b7820f1b46279c8f5800302f237d414c8a571a66042c255819680b7257c285816280831cb4004800f008201362e089332432084421e40418ae24d6437f938f06c6136c2cc90af286d00f60aa8fe5142e350c7698ea4801f1cb435c800f039a0932007c2a3048e045439685c90b9e4d54051831300fe4e3c1fe85b500be184c36c940b009a419c1c8838d036a003c10b803d1e0a081ca268154807b028c1c6839100120c4c1c091eb240205540e281e7036246c413e803d0082016c6a48a23147608940fd405b801a028c189801728b2051c0608d4f04ba0d6c28f8bae80830034051831300b6005ca2c804102be09b46a3405b838a35246ff8f591ac606cc7ae404da71e419c04d80a300be1b6430982a3022a1cb42e485cf062601fc9c783fd0b6a002435c83811a7a003c12782b9007a016c8f580c71a5e48040e28a230332476c51d81fb044a013202fc2a3048e04549c7894f0e5a028c189807f0012) (ReplayFast.packedGroup 6 0x5400780950132024c00e89ef11fa272465e88470f2a042a00ec01d005a008400a8c3113ca025404c8093197a211c3ca8d8f169500b60108015022a025404c8093005a262c02d8cbd108e1e546c7892280b704544c2402d8042005492b80d5015626d406a80ab012a026404b86b5197a13d4423910704821e54016917900b5035650386550e56005404a8093137603542bb89a70c9a24d449840d5802a281c35c8d9712ee24c40a180f48157025404c8555108a228c2c584f9012e090469d9383200a0d4432c92291279016e32a8a07012a024c055805b1b1e249202dc655140e02ac4d1402d868a25ca010c021108a00b2010c015001e008447a402d801e237c32a801d11ee04544738015140e1f6c451805b259e0d14148865901560422010c09501321554478401d802a003c08a802111ce23f447a801d11bd008608a8015012a0264049802113de265410c81cf09f22782010c015012a02640108ceb0f16441c2a889311376050c95b89508043005408a80950132024c491898b0aa2211c3ca80ec802b0054010893b004201dc06a8b4a8043045404a8093025204dc01089851b1e050c84b40218252036c3198a07005a1c9409b80210d72025404c8ceb04321e3c3c991030fe24fe41c2835125fe25b46cb85590aae3c8a06dc02d00ee04dc0948095012605243e5879301b5052603b93f9186100b609b8129002a04544ca8149005a27f20a4cceb0f1e440c9fc89c8826f005409b802d13fa272428c89e0805b008400a8981068a00b4503413780ee25544a38519129904a6007801511fa01dc064c8f7019223b2010c015001e008447e807711ee23b400780c98a3223c2010c021012a024c0648077169604dc61840c9802a025404989c901921f6c3c9810b9b1e24ea064c015019100860108ceb0f1645dc3b380d5925214644964021801e045404a80930216239a00ac00f022a035409488e700420b2c4b2801513110086094811501aa1b9c4c18e0f0c9a207401041379aee1d9a094c095012e03540868ceb0f1645dc71890830f22207404c809308e226b416588bf1279043600788f881ab195450386b9001e045404a809301aa239c4c6872b0ae2365c4b2810b92461d9c3ed879301db363c4c240d58caa281c06a834513ea15c496b40d581aa25f206dcd8f1861035604a80971c6202ee3ea8cf280b7003c08a8095012e238c71888e6805b15c431992d680430f54491400f940e0454010800e803b0d6404a80990aa2462c9ec400f85d21ae404c8093012e007402d802d0176003c7128df501aa4bfc99393bb06be04dc9b140d581aa00740078df50126026404b8e25005a036c71c8b211c79036e04c800f012600740768e4f00b600b405d80db1c9503b600e80930132003c0168df521da38e402d81c31bbe02ec725850d0219035602d802d003a003c05d89ab0126026407d8df50386377c72592f91c720354260816d1c7d035604c80931c96036c727400f817600b402d801d0d72024c00780fb01f24dac25e84b906f603b406a81c31f3238bc31f86af0da20524500826b02c6042a007c02d00b600740078f8d237204a20b6c515021904a6842803702523d0422f40ed817600b499383770126007404b8e2b01764c9c713802d00b6036c710400f817600b402d801d012618f4993800f0da20ddc500941d04d6035408581c301d9003e05d802d00b618f499386b9001e36b406a8f991c5e422a06ac0bb264e00b402d801d012a024c6fc8dfd01b637ba007c0bb005a18f4993801d069a0254049800f0af64f440b68df91bfa07a46f78709027203520b6c34d179a267400e8091034e22a401d8061093103b60b18148801f02ec993802d00b6007404990ad08be00dc07681c327760524086800f02c7043404980db1c8e14546f24149812638ec71b8ddb0a2a274c4f08585139903b605d9327005a016c00e8095012637e46fe80db06ee37ba06dc709021a27f42c089ee8177016c00e80950126025c05d8207041a37d46f5863d193616a205dc05b005a00749b990cb0d7237d48428f990ac200d435785ab0126026407d84c3097e175c0768a00805b007401680950126025c0d48ee6805b007404a8093012e3b9c06d89cb272a2d5c01680a385aa48a2016c1ad003a036c35c93d5005a356c97b8063047900b604881ad017600b42bd8475014500b63298091005a244a06dc05b003a1ae40a480db0d9e4dac4f3829102c60ccc7c640db81b600740b68215272905b600e805b0292058e3d892290c7244ca0a4c01d0126026404b82911c4903b62c482651c2d036e02d801d0f62023c3db405b809e016a06ac98101ea24ea02dc34d0d72016c39280da80b715d400e834d03ce19540d78575003a024406a80e9180e03b435493b100b618fc0af40ed81aa301c07480e70d7215d432a81af003a0d3404881492762117402d815f051e18f401d816d00aa018c08b81630caa5074a6a80ec82db15d45f340ed81da10f431541638da23764621415f869a0afc8d181ea80b74ec422e86550aea0d3435c81eb029e0be4147899d215e016c15f4149869a00740d591bb0aea024404c8093012e15947128e391c960a3c7e1810d02be05245d8415f8132024c2868dde821b26244f0835512e50356048801d0aea04341a680d50293053c0f5410d8caa06bc0d582ed021a))))) (q (q (q (ReplayFast.packedGroup 6 0x1ba4620413b8d664c8c3e6851d29321bba062c0f1048a006c310816c803701fc36a837523de515c35f80770daa1acc36b887f00362d1c91f80c51655006e03b86bf05ea2cf408582450dd203c406c8c2880271a6c3678b37037e01dc3938013003604ec09f807f028a070c0ea85cb161a222c8bb851d16062c545858b3b064d051609f81bf00ee006c09d86d30d7633e48158c290dd22d1a09fc6cf00362d4209dc01b039e1b3c5a840c5966e031406c86d7168e21fca3b401b837e04ec0e6801a8277006c00981bf00ee1b3c59b86d30d761c1c299851d01de313437484f5027e147429b8aed16fe514c1dc82f518922d3444585d30baa177c0a2813b0f9e058a09fc01b0026147403f81bf0e4e1a6c0e181d5157a4dbc5bf8bb3028643f200dc1db003600a428d801280371b3c5c8819d002606fc03b870707fa03bc0ed86cf09e61b4c63487270d761a8c34d801b0aee230c5c684dd22b65034647813f02cd006e17a86e9166e4f945018be307720054888887525f6174c2ea87f3028a04ec4228acd003615e48a785c90afe0e1c82692550a9d06760df80770e0e0ff407786cf0da6004c34d932103d2515c3148c690e4e01dc504825d16d62bdc047863b03aa099c5df8acd033a050c79b81c11d4d07a63678b9083b71b3c627416d967a05b43278ad680271b3c0098c3883ab15e41cf4013839e06fc39380770d362ddc5998c2d0dd2075459e8c49048a4fb4009839f01e1075636986cf00e1073e0df81cd8e4e152c2934167a8de03f47dd828b02cd070e35186a71a7e1c5c6b641bf8d9e06be6ce9446811319b422c943d011104fe07c88628223079c4b781ea81af1ca4a3788630e3902d608880b480ff01fc6ce40b586960c44a26407f80fe0f7403f8e63035e23648f580d706da0dac26c911327d602d499540d78daa01fc46c91eb037e15e41a581af0e521c7c391927b0d4e4a5c2d08629264200a41fc80d701ce0b3c09f91130912123482e41bf85aa035e73184d9250901fe06b80f1048a1ca40d78527037e070c1f8870707fa03bc37486d50d661afca2b807f0b962cf40d541c38a56149c0d7932101e2093432a808f1266094490c808313a2449c0a08120837f36a406b88d8836b3c1417285a31c0d06cea2c8bc927f2380a0d7c0771b3906ae3268b6e834f47f458041a38f42273a0ccc3590fe60e0a0cbc347052905fe82b85b91f0505e69a08afc82df4a64812416d85421a243499174801f003c8de4169801e05a20b1c00f2575006e007801a82a7003c39a414989861c6c1f34075a90a1be403a4141801218a209bcbdf07cd04a60778c410a3630b208ac3750c55042e6168ac302864352077c10b01dd043607380e912e9042e616851d188103be62f80ef18b904260918b22820b0d1467640ef968e00a407780ec81eb316c9c78c5681df1c941d08cbf0c26349c35b86b9185a27ac62d8b8516d609748a186cb15e22edc1a28ea901de15e46e78c5718321344608825d066233bc32c8f2c81df0d146768ac306a2050c1d340ed80122f5a06dc347276903560d1815481a7100410e4055a1e219541a4926905ca452402a8009057e034c06a80ed1e76050406d40ed83063de206dc6211871035675a8e8d04de457400040d3801229d40038f41124e188475a40c985b2027c93e40b78d4623aa055d15d05be23aa04cc6d30041025e630825d1711025614880b7075e15f2049c4b51931016e636807718c500865b58c68803b175c15d40158d6a1bba007c015001e008443e86211e3646344b14015801e008443e909314020074049809711963c6c45a891f12061a3400a401d804221f4007801d1e3624f200ec01d012e3c7c010887d001e025402d86d6812b18840074091816e234a016cba51aa200ea010c9c1005a024441f8095013232f405589e905961f5401040ab8132025441f8cbd0faa1e3400e83810126269c49287671b1e25a402788e881231eec0498097012100b63dd8093012e00b4048c335123100b604c8095107e270465e84610faa0244122802c812300741c0800f01e227a40278020805b1f14016401d801e007445a800f0d86016e360894c805b256c9918936804324dc3b3897c803b21f43ea898f003a008404889370ece18ec4be402190fa0074007887b21061f54048895b14161b0c02d897d052200b401083511db9008638690450041016e04a8097065900b647c887d0f1a025404989371b1e2702010c6592912280200ec9190c9e21f43dd8da4801f007408a89231282003c48580930549007600e800f1231007600e8249126d007600e810d0126025c14f87bf0f2633ac3de87ef0f72441c04a80991696247c9c9893b00ee24c465e8928803b1adc049809709061a4c0a940158492120a007c01d002a003c08a80950132024c01089311246236c5a5892909ea08640e740218042007400a8115005a26ec618898501de20f4675402d812a024c6c7802d0f1e254488193f8805b025404c80930209008600e800f0191007604a8099003a1e3c3c59103220e034c00a800f11ea24c44dd814312f6254200ec015001e02540498021003a23d44988d8f137500860078115012a024c47380ed1245007600788f9012a026406989c1108e1f7488386e9003a18cc50386b9012a024c04b86b51b1e247c83e8921068a37148bc8924803b) (ReplayFast.packedGroup 6 0x33ea007ccd509422d2c618800f1922466c23681c2801f01ac0fa8089001e226c64a82c3192d02260e281431ef632846518dc907161d1202ac00d003a0ba4177948f180e48ec7ad82990e7205cc1fe819d198a31cc6708cdf192616ec8cd889b169630c4235846d033d007616a869b0d3a46e400680050d7218a43088431062e3ee2006c6fb0dfa00340a886b906321ae400e852b14e9007600e80f8801b055437d86fd0de21ae437c89270632003200ecc7719921bec37e86f10df2059c0c08203001a049c06a4005800a05a400e80fa800b007406b91b90d7229d404486fd0de2001407d8055072a08240b340fb8d720c6207cccc902f631da06bc01d0112062407e86b914ea1bec37893550a79022635c86fb0de2045c554401d822204d434e86f9277e0bac044869d0df24efc0b7814502221a6c35086fd0d721a7ca2b86030c0e183478294af07ea463c8ae91990c8e008c01c949f01ae007407c859f1775035e35c8f3b187213cc22f80d7044207640a181ee81f32e746c0946281af1bec6d0944b264902260b78145022205cc1fe86fb0d3a1a6c37886f902da073407c81c101f634840df93251b42035c04441cd82da0a64689869d0df24efc34d86a11e0a0734a5781cf0bba18348ae919919ea089c0ed81e71a0e0b14190828319861ecc1038f6d100e34848038cb283cf0e3467f41db8d722efa0e7c6b918d209a48578cf10bd2348a0e6c1ed07021a6c37887071d0e181c3908d0704d2081c10581ce82df1a7437c816e828b051434e86f91b3a01040b7d3bf05dd010637d869d0dfa1bc437c932125fa172446c800706ae167c4998ff3008105a63108cfe828b044409ac113022e110a088c1730d3a1be49df81e723723d24444951701fa043c09a801b064604440a2921908890516174829907fa118431081cc8223006c37c810f06460fec174948f180e46e437d869b0dfa0afc08880f1092a0fd47b941118df21bf415f828f0f621bec088816f05f104d634e86f9277e079c8dc8f4901fa523ca8b888902e60ff4087869d0df205140f9941d048a416c7f98643290a361c603813519ae322c64f8d1f19ea33c4690806b1f3e0b0c0b48744826b04d437381da826b1ae479d82e923721a7437c93bf0df61bf437886b10d3e2f8c0fd8bbf026a0d4484f838327ca1fac14b87c521c639d418441fb8d723d1c63641f385d21bf437c82bf29a618f40f98d030cf233ea0a2c6fb0d721be40a2849527c907ce35c831683cf1a7437c93bf0df61a8437e86f10d7207a4a479325264249bc7f58889085e17249328323295e15fc049820b008206440708ff322ba04e40f380f109e6520c0f7c6b91e762efc0ec8afb18b9075637d86fd0de21a7c1ca820d040a075467e41e99b3a1ae4a2341db8d72315461f851918cd076635c8acc83ab15a46d041cf9966330c67887770592522a002c69d0d361ae48f5920505d605b40029456839b322c8cd8c9e828b1bec37c84950d720ba414c81451e7630e40e681cf190e345c64e8467033e226a0e7c6b909a2318a0e6c6b9183d070e44d919b08d6067a0a2cc8b1a3e346c8188c9e81f703e407480fb0d3a1be400c814483831a7437c8cac837f1a7434d86a10d3e116c948416782ce32aa0bdc6fb0dfa1bc437c818102f600348b68caa835b2cf45a9419d8d720c5c0ce8f490df21bf48e191b90d3a4efca8b923b29ae0fd41368000833b46e435c8317049a336c8b590cf28b2006c9ca814706b233da0c4c69d0df24efa0b6c6b919c5059e63b817b1991058e32d8b92828b3d7c320413f8aea195c05f8453078e125a09dd3a70afe47f208ac35905ea0c1c23c87c2821306247d740d186aa23ba04ac6b723bd00a604a801b18722ccc0848ae901a200a49c78c3716d62dda084cb77012a006c61c8b33002604245e5811500524e3c61b80d922860d445d694231bda3e1a08ac095003630e4009810928120ff408a41098036002461c4095803630e439286b9166600245e580d100520e8461b8b7716d6450c5748bad0caa0d141488d9701b20d4497f88c119da0cf42ab93d5012a24cc13e40d98d960e0c88c910c81a3006c61c800917961c94599801307fa1b743158b7705ea199c64d835117862ba4062c6550469028604f80a1053902e617f8d5080bf0d1c0e2807f0daa0a6432a804f0522232c03882bf228218a4310831729a6470c499905b200238d400082c3045a4b4c6c9805700be0eb40264071868e026c05980b901a206b40d481d88037367403f801b00e20d348c380d90e4e15e41cf83750daa031431394d281b301fc1ba86d50fce031632a85790e4e01dc937854b01f619bc145943680e301dc38380c501de14cc03840c5821201fc06c86e9018a2f2c45c864f15ae2b741cb87ed2099031608480d90dd2147409d80c5185104ee03f86130c2a28dc626410981b201fc35986c10d862d8435f8ad916b20f6c327882081b301c439380130d1e006c28e89d9245a149a062c0d9205501c6393807f00262f2c61286c116ee2ba459993610daa184c0388fa707b6095c1a8810880370314393854b212a03144e1861f01b2233c03b870716f603bc30f86d70a6601dc38380ef0c3e006c393807f00262f2c4648ae6818b006c03b80c501e209143598b4715aa2a1459586e91afd031606280f1048a47bc03b813b0a3a)) (q (ReplayFast.packedGroup 6 0xd2c3978129017206d409980b4817306d41a58575141206745df81b1261e02e409a89c5110200ea0dac07f288d04d6631813514e90606a1382cb27c904ce5a88b3700fe4f9457b8b91265e440c332802118d902d65df8af720162d4202dcc6d187216d402d8013063a06045f1807f02664f74325801f0e4e02d42bf85a10b46097c55281b4816b15e42da93eb282a0bc405a9156836b0d2c2bc825f033651344409086830331b459b838103022d443938579038a06d48c180ed17ea307a0dacbe30dd63c5457b419da32e2d448b588fe8313440c9978b5083032f8c1a98b9082ef47045df41358b6a14f2027c1b10aea0a44027921b05ca05dc1b440e381c62cdc1c082e9026a05ee1ac8b90826b1b9c1c187f327520b2c60f40e387022efc4bc80e3070225e41c140e38dd61fa43f99083275631a42eb813508ae4f940714135989e1b1c386865927ea038e00a8c38817702ec9e540218042007c04cc077035d008604c8af700421c9ca2340999412232c31d8c6920ce038c5c840218dd22cdc0108be3047e313c0938c1f0ca22d443748347166e45e488381af026a15e404c857f0a9e066c9c481e481333e1c353833880432e445a880990e522e441b58b510e3e199c010407180e21ec2066c6570aee03320bac6b710dd0046004801105d105be0c78948821f375421e821c802305ec087811702260b9407480e50d9e1cac8fd863723b205d41d08011263605ba008d1fb006e430c00841758dda1cac8ec818126e24ad40ba4181843a0f3c39591d91baa43dc864946702e2102c0c88d2f142105ee036800905dd05d69c7821d197e01dc0fe8dd4802305c4008416f801210f4497817129ba00420a8c34502a105b69c78c4c800b00146924169800a0e7a0b3c00502e905460028ea8829300147474145800a0ea20a0c0050bf504ee00291a0826b00147484133800a43fa094c0051175049e00293d4822300146e7410b800a28f207dc005144903e6002813281eb0014a2840ef800a51e2076c0052135035e0028f6a81ab00149d940cf800a27fa066c00512a5027e00282bc813700143824093800a1aba044c00f080901fe0028bf280eb14b410e40558a6a087200fc01f01da015200fc01f18ae04a49868b8523fa04a200fcb850252015409d801e80e7185c10e406b85ea0d6439f405f8a76087202ac05505d22e1462e8f1b110a1fcc02a8bd700be41345db405f803e2e1402a8bd718ba017c0cc8c5e80ab01545c28af118ba01fc62f86bd116a21f43e2932f168d015602a8bb7170a2d1c62e807f18be1af445a887d0f8a007c4178a2880ab2d1c62e807f18be015457882490c4224aa02acc5d00fe317c3108c5d003e4634892892b10fa04e412287d5019e1c548954041899e087200fcb85008204a45a3801f01290106094805516c62c5c17a8a9f003e1b9c97d8bca803f007c3278af0803f010400f806b0e563172035c01f00d6016438a406b80aa2f5c0208c5d003e16d402a8b4715862e145db835318821b3403580f518b61b441ba8c5f1dd64c0c039406b970a0d4c06c8b46803f315c02a801f179614645e8401f803e2b0c5c28219168e01ac3e293f9185901ae3f58855070a0d441ac8c5f01de4bfc26985be803f007c5c18b73170d007e00f805515862f645a48c59112630ba02cc00503790156020800918b901065c2801f8c422d1c17a810a803b110c2228dcb07da0f4a00cc6e72745003e9b7801b001e00642ee86c3003e21f400e401f801e2d4c3e28dbf12f5007695e86d68033188400c801b2272003c6df40198d861b5c44287f3001e2d4c5a78383070e0d441ed90a8801f188436186d703322212006c4130439001600e80050d7218bc002800d00823f74645400d8082001434e869b001a007c9ab8c8b004a42da006c05500820034002869b0d7240dc3168d13191625fc0078019096e36148dc91eb036a42ba02ac041000a087435c80550c5a1f9c6458113298e022c686802507ee10046894055803e0104002869d0d361ae4304933300aa3c2464540558226022c0129060808301540028041022e12cc2748055000a433437d86f90fc603840f14041800a015486686fb0df2016402087e280b3007c002807b043a0f2c20f4055800a0874a55801d081e344a020d4d1091d007e00294aa803b001435c8f08801f087437d86f91a3e322c1ff8d0d07960f44a61805919010016002800d803e027c018809b22e645fa002c005001a1a7437c915d1c12190a006c00d001e0504002400d801e001437d869d0d361bf400e800d022610c421c8611264a19c437e86f1072a052434e869b0d421a7c0ea8cfd04c64a446d0400d801a007437e800f0de22ff200ec0050bba06240078381001a05cc1fe86fb0de20e340f485b5291e4c9499085c905d601049369265087210b4049820b03da064404787b7003a015463a8c7d18f231bc63882c900d5015602a80cd020e331c6678ccb194e32d4035c22913e10156a2a874b0f3a20e41118543199e1444653401d996e31cc6548cd9198a337408f81071409003e00782d10dfa1be4174923b07e9003e007801d000a01547ad86b9062e535c000826d19b5015635c86a11fe601d4314400f803a1ce4006817307fa0ba414c8f5b05de48ec07f948f180e01547f994d720b61ae4035800f062e33f2035c6b9062e) (q (ReplayFast.packedGroup 6 0x1dc07180dd017a011206ec0c3004a4a2203bd229118212f403b90ae81630a449218301068a0cf446080e5016250fc06e8ba4833338cc7a181cb1d61062601a82ff21ea08cca15943e83032b3c54991fd154105ee0998d8c82ef1fcc3e08f5120ed02ce05980dd01e103f605f808f01f90026004800682d718645c7408187fa02020b3c40704390526207821c8283106c10e413f881a087209dc4d3043904d620c821c8267108410e412f884a0872094c5470b6504862a385ae821b151c842401f8ad2007a07ec56b003d03c62b6801e81d7115c00f40e3836e007a06fc565003d037622e801e819b156c00f40c18b36007a05fc1b1003d02ce27f801e811f15d400f407f8ae2007a03bd4bf025d00a60148c3a80370d1c00d406b95260974565402b8876417410e402183e2087200ec94f01bd006e1808a6880332da400e4007800e0082007c06b0b724452003c01b000e217c007802b00321acc310934d10fa22143e287d50fe601fc0c08077011e007c0598a590fed02ce003801901662ef487293288167003c2ba802b069a00640688be11af64ca2047c01b003218849a6887b210621fc00386b3031248fc6108c1d27562f1a03bc34d0af602fc24c80772626094203fc00f00fe00aa03bc6550bb6267414793bf02c100ae00d800710be00ac32782768057006c003801915f2375c57a40078036003c00c86d500ee18a401582e922fe4814857824d001e0d1c0038243024e15ec5e68393071e0374a658197128642f2015d15d04ce0b740154077801e071400c86d528ae18a49a688830f5601dc514824505220a6417182b304ea09e48fc838d2102400203bc6d50032515c9a688850c52419c18b812911c2058ca0b9042801f01dc00c800f189a2dfc30d80b32271003e293808f001e0d2400c80770caa3674066814901e2030412280570a3a04841298b76801f003c8f7407781c603c41228019169e01dc58240e3811e2c140078b33019a4b52059c9091579028699191850341023e00d8019011e028456a935b169d0286047862100324d3443e87c50366188400c8b3d171e4d6c56d408f8c4200649a6887d0f8a2d4c6df8147061101de30d825d236a424a00cc077003205ea03bc0771b39022626e836280ef149c00c932105d1013e5c48b4b00fa2bca00cc6d500ee0064027859d035d013e2eb94bf003601dc00c83e508aa0d1429380910a5e416c35686a7174a059c39e8f410111006603b85d7068a0a440479095003652fc49993e3009e02840078b9300322dba050d4bf0bae24cc9f1829124060d141728f0506d206dc19e408f800e04fa03bc08f00ee03346ce40778036023c1a48655000e02840a480b30c42091403b86550692052412280e30b0e2e2459e8b4a81c709145bf8b3d167d02ce55d80b301d6038c1ad931c81c7148c5d940b38c42503c44c40a18036217c050862114b221da050d095003e19542eb80a10166038c2c586210dae4a0c43e8659107e04d2075c6211131038e3598bb3157a526421f40b3811e01fe03f8d9c8143425404786550bae1acc5ae8b6f16fe193445a84f9066e17b4549807f1711023e00d80a10166023c0758ee101fa425400f86550bae23ac320827b088e42b430586130dae21f43ea883f0a9a04342c580e316fd043644287f317822f948268b9281d7175c8ae91510cd623aa050c0b300361b5407580ed0e620284a5f810d05dd03ae00f8ee1001e2d745c98a9324a22dfa059d4bf0a4e175c05982bb0e3204cc07540b380363b8405980fd8cb203f4310837881fb2f943108a590ef1038e5ea907d176502ce00d81410d4a0ddc77086b30166003c0718b5d17262dbc32694c08167175c32a864108b6117447581770516006ca5f852707fa1b540e2857502761cc42da87e513b603f407f80b317ce26dc18b9011202e406c71684a302d505062eb86550c8223ac8ae8177133a006c77085270c121844309842d212a1b5c44287f31b3a15c40cc83630abe0504868830283330e0c07141898d664394a3b418196a62c648d98b0e82f723641744177855e0d3407840a18bae028407380f705162eaa06fc0df043904fe32a81b9057d04d69ff934e821b03940864133827e0a3c280803a82532e3c5f0819918d5038e0078b6681730d4469f8ee0816b188c10e4099877a087203bc1ad1725016e28d821c8043511c04c857900b62f8c03b8bbf004231b45c8835b16a20d2c53c889d202a016c04c8be3016a00849bd4099959a2d4461c8143013201dc0bb409996a22b3403b8bbf004230e40a18099003e13d49bd8afa8133511c325805b17c605241a4942680ef2e4403b8af716a2509c0108c6d0dce2d0a03bcb51166e313c02d8be3004231b43738b9105ea01dc04c80cd00fe038a04cc01f0caa0a440108c6d0d8e318c04c86590c8a111c6b685d10509026627c8ff5200a22740cd883f082a22f203bc0210131016e0108c6d02f600846368c4f0d8e02e49bd91f10f8d0086a23812900422b345a88077003e30e40a186e927ca2d345c8402180421c1c02d8bbe8253511c3938c4f0a96087428d8c3881c72b349f292fb18710266a238a09030202e45f1872f01322b340718af7019a04a41719264825330e49f3819f16a1038e5c88b3718da1b9c0c48dba8173038c63640998172026463640b9816a038c5f140b5a88e) (ReplayFast.packedGroup 6 0x1e609f8ec280d304d4760400f800e003c618923300b9003e004800b17961adc3738b77001e0d641d582451e2a19345748c13093201760d98ab2801701a402e800700d2002c03c8a23163e021431280bb0a322cfa042c0090b6a1c1c82a80af010a3dfc06382ee805b0024058400b8012002c38382092729002e00580090e0e03da005c06900160144016851900121c1c1bb831d02e60d440498a8304320e147928ee90fe2037442b90c0805b002c0348a230a620142005c0690016288c29280a71445002e00481c5001601a42da870702e60ddc5ef831d005a161405e8ecd1e263d5408d8f911fd214640718782805b00243838377068e16d4047901f1db21ab4078400b801201a42da8707001601e45118377023a03bc08f814d029e0d1c5fd808f024203f400f83b3005904860048136823f0024077811d00161c1c025807906ee0c748e7806900a21464090820d023e16e46b380dd1e4904860048707272903760fb80dc81df002408e800b0e0e012c03c8377063a2f7c8e780690b6a161407780510a3202f408fc0091e263e547aa8f9104322f52077c00900161c1c5ef939701de04bc5ba40ef8012002c383804b06ee0d1c0e280690b0a047418e8bdf239e16d419f86ad0d4e03bc097837d02420b047898f271eaa3fbc807811f045a1e12097c009237104760048707001603de102939481bb39dc08f8cae80f3002403c40bb8012439c5e5409380122f52005c009001601e60b983150095002e03c800a810f0024854407980d2017602e851900124e7a005c0071446002c025818f00d2366405790550db601e403a8149028201448259047029e049c8f14079810e0184126893304a2458c0df400b8012012c034805f1efe15fc0c780af20aa00140438075034e2f2a002c0070db61b646db80d500f2001c06a806102b2024c05d810f000a002a05dc145213a0932057cd99025e09c4043918f1fb1021e0438d98814b012c0458ff104e613246c1408b809609bc13684c91b69021e0038fb304da09cc7ec905501071894833406f830e0614745406996962c1400380692466014435a86c900de172c9b6911a80df001c39591d880d32c1402f8359000e0024034923300a2016c5ea4069800e002402583150e560e840bc923300a229f435a8bd500d2020c77a806f0a1a3fba041c009163602940e88ad280df001c77a85111fc612fc00592a121863f7c2828ea280d3012c0c580f71eda3d9c75181c71e69017e0048b11161101760048bcb06b22c02028c1b31501012e003808b00ba18940288fa923f6012c0a3805f207a31ac32a85f3000201a42f484312051012e02f8007001240f4045805d0c4a01447d4804b0336196c5a78be104922bd405d8f49177a1ec46b692290d5603ca02fc0070012022c8fd805d0c4a505a02ed03b001201447d4827304de3644a10800080a3001c0458db9000e47ec0258f6d01ba4504126804b0ef60944119823700a240e48a2865513c501467fe80011dfe0a640be81ff0a1a23ac32a91ff02c21ecc17091591fb60592025c0070012022c6dc804b00a2450400086e30d4e40ec8fd82e9282e0a9c8dc903d21d646ec2f18a41202d0146003808b009640ec6dc8fa904de02ba025c00905d2001c025808b1b7201447fe826b00020024829806880a3002414c804b1f52022c02f8f4304560174000806f00d2021421b84311eb6021c810902905a601441cc901702a61ecc140405d800e022c6dc90668097458c499905b049a0174026803b044e08cc7fe80830012001c045916320b624cc02e803b0462000403782331ffa089c126804d0532017c8fd8f43010a10dc218902120520e64043804b02a61ecc14091ac8097012c1598e32810f047c08e8eff010e3ac2041c00700120a6404591fb1e8605f46c891b9056646ec7199017020200fc14091f701010176045805f1e86020c032805d00c236448108e3303323ac4080876a80bf052c02f80dd801205f453b8a730cb6505c81e405f800e002406e814b01161b449c786250dbe06f402f86f503061ab44cd801e830706f470580dc81e3007c07884bb07cd037606e814ba3f6001a06ec00902fa09548d6408b800e002404586d10dc21bcc37b80dd12fe499c84c81bc81bb001c04590c51b22052481485ff000205048108aa300d1022e0a5808b01ba3642045c11302964ee4045414ba05204fc315903a81bb0504897902080bf05f40a580dc80ab015402f8c3082fb05cc0c18eb123223bfc0be8f748307060c7ba41c1807206fe5d2828d248506f600482e8836730940d9802900122f2c618890f16ed06e60038009068a1c9436782910caa1a3c91e41b7984a06cc0dac3c5186106ce0148c2516ee00240038bcb23fa162c03f857f1331010605a864d0081023650b825d011906c605f9400824b0d1c7c0865500e20a443d88a29024a0cf207bc26904ce03dc91341af84ba28d4a0c8a2a835b31345be86951895052e0a58a6514e1052e2c5814a83432ffc7ff9041034502766a68d8d013a06762888c4c8297161452e404180823a8207cc3fb021d039600386dd0da20082071c76d029503768d49038818f03dc89040678ca603ac2eb80670c8e196413d8e44817b083409040b18a322f5203bd1c301f208e4130923c808b0a4492182ff060248a446084bd068a0cf432a80c70162)))) (q (q (ReplayFast.packedGroup 6 0x3632002c0bd02c63c0c0d64003801e012c002800302de004c072810f006a00640b0804b02de043c07785f70bfe046c02480f5002e050464480c5009d00d6001804b000a05bc087801301ca00d42ff803b0336005a01dc00f000a012c001816f0c962d2c0a08b8919122d32007c03b001d012625f86ad021500ee0028074806b0014025800302de1bcc31580e4803300640258003000a05bc01a80bd0076411c096807502c500ee05e81450282366201ac003009600140b7801301ca03bc00c810f0c5617c406a85ff0bee00d486194df1ef6005c09e803b0092003e0078028809302646108c1b16de2cac95b8aac807700ec07440179b3e005c7ef403b8132037201ac013019e0d1c04d808f0cf6190200cc04b000a000c0b7801301ca03bc69483cb29860f4407d8303019e430a009c0050006012c07b80b5009605bc6da8149028241a4915905e800b000c02584c9000a03f400180350096004c00c80f7037a05f40dc834500c224cc82d82b51ef601340eb809a803303f400180350026029c04090af037a04bc00281bf2451004e0098d82800b00d401d8005017a05146cc4013811635e482d824d00323dea002c0350076012c00180fd014a062c6ab81731b0603cc05781c70c2603cc0098d6f190a3224025806d025e06f40c780b10346053414c8d9901fe34b4002830b1af2012404b846101da02b40ad8d5f039207e204bc007012e30445b740a58096032c0aa92e91af2029407b81bd01da26dc053808101f100ee01d800281fb000c833808101d60b44a35915d01fa1bcc37b81bd03460afa004c009035d00460048180800f0044003406d80da001a05cc0090171036e06d8006838f0e8400341c3a812001a062c007001203120e0c683000d06fe00493948377002478341a7a2c2001a0d1c0092475066e0048f568333397c003418f80123e720c6c009147d061e0048fa2830b00248ce4091801202420c1c009093105f600491c282f30024a3a416d801235ea0b2c00917bd058e0048b5a82c34dc40034153a466001a0a7c0091519053600489f6828b0024770413f8012290209bc00904a904d60048f5a825b00245bc41218012505a08fd423000d0476004939682374c9c0034119a74e001a08acc9b000d04363728006820f43140034101a176001a07ec6dd000d03de36d800681e71c9400340f18e56001a077c6d9000d03ae368800681d300245e540e380122c4a06ec009178d03360048aa0817b00241bb40bb80122f6a058c00905dd02a60048b18810b002458e408380122f82040c625000d01ee0048b6680f31b8c00340778dc2001a037c00915c101a60048be480c700245aa403f80122e6201dc4c9009500d6001807b007e00d40de803b00322ce202bc009062900ee0528f9b04e23ef200cc0070012110c22283a500c632fc8dc91c30032096c4d08009029a4e548ca803b038204340754043801243ea01ac03f000e002403d906723321b4401a823b0dba1bcc37b82e900ee111201fc00300ae001c004862500961b6c36c831502e6062c0378ef51ece3d241748107007e03d4034804301021d143a387730ea201e401b8119110e14441fd8fe280f3001c083804b0db601ec03c94df03ba077c15c809a80f3001c14c86251c3202a40e290c329ba03e201fc00905d20a64083812d00f20acc70c803f1ef602040e28fe080f3002435682e9020e3d248dc8069008602043a287470f5e1d4404180791f3a03cc3d8408385320aac15682a91c32026c05481c503923cd4a1f80cc80f33f6414c8fc504560b14141406f8106001a034d0671f35015e02b80070c4a22c4582405784da183c00380090c4a015c5f0825d16cd015e00386130d021964312907f06121f143f5838306a2326c02b8c6b15ea3d1c9148bbc80af09740b14003800e002404281bd053201a403c862523720a9c15991411d56000c751822d0586015c036905b1d163d6c0818d41081201bc04087450e8e1ebc3a891b701520c740e281bb1bed015e0038009010a01a403c862522823a8c0de82b1054e505c7688933016235042188f5b00ae3b0c1698ab10bd2290475d40b1810a06f4159800300d2102408080b100de0202058c00700d201e4042862522823a8c0de82a71d560a643a287af23fd0216004800700d201e474a8625010a01b47ad8d4104da419c75140858012001c03480790c4a505c7688085037a31ac32a85f31d4609b42f48d4108623b0a042c007001201a403c8f49237206f414c86250e0e505c76886550be63a8c1368d410862044c7ad8ec3173e0b4c2f48eab1d762f841ac81a280f3001c65f8009000e01a4042938f014e01e474591b90b623b342dc8c64810b02bc0048085009502be65f8006814f00247a44079800e00243838069009601e49c78085862a00247678069009646e47a4906702d64e546e58ea31d7606341858e6880f3002c03c80851d9a161c0048bdb022a2e22042c0090e0e031c60382ee80f3002400380850e0e3b3c03c8ecd00d246e47a48bd50b624e3c8fe816a810b001c65f8c5080f33b3c0349235188a18640b6800680d301a476780851d8605246a0827f00f1021603c912f00d23b3c2ff8ea300f202146a083a52676492a042c25901d24ad203cc0091d8201a476781411a82034c761888d004a3d2486e406980d201e40048f492569) (q (ReplayFast.packedGroup 6 0xac30c80828057006402380e900560d4437380af01d6070c0a2807b017601f40378005024a0332023c01906b2004c05a8047038e05aa023c01906b200ee078803797122ddc28c8b7e805700640548359160900560e180eb007a0062009c015015e051400a83510026070c35380f1015e06f40be80592172490c144803700563dc4058402b840e00ec06084b5097e50fc497802a807703c4057812900fe49b4763403782a604640d881a90075005600981c30d4603ac05781bd02fa00540558d9b014e04bc0909517059e23aa00ac0af0085004e00a804705ea1adc0de80190d92004c05786e70092025433287f711161f4444e91770caa014c88d912d061e196401b80350d321a2c13d9465007d01260de8015002600640c1816d200647f42c39498808f06f400980470306172a023c0471b562d2c0de8019002a1b24057911b225a15fc32c8035017a05fa023c1bd002602bc1a881250045006e6d586e706b23c5456a4015837a006400a812b00261b9c0c181ab10dd00260048b4a8027004c00c8b89158a30c45a593f90f8a1fac9c980ba8027017400980190036011c010ca9300424d0a023c0190026033400dc02d0286146495b8b7e8027004c00c86e71822011c00d81bc808f02bc00c86e701c6172c023909e803702bc0488023017a021c7c14019815e2d4c057804f00d202bc00c81bd02fa1bac3748049009631945e08893068a0a4400d8ace80971ba449f804b068a0a4400dc0bf011e006c05988810099006600c802880ab003449980af1286010c0cb401980aa02bc027804900fa31940348af9243a399c4498351028a296456780191e821edc0c14055815e013c0248245028e31940348893159e060c52c878900a70d44092814480a3097430c8e6f0f5209d2027c1bd023e070c02480af00522b3c9fc87c50fd61a9c03480b90705012e0d98ab8809302bc5c94047a75e2cb201ecb4f283202a201dc4b5025100e62c58c4c802b005432d87070cb22e3c03d8b05028a2d746aa838305ee0c9456d40158cb61b9c32c8b8f00f62c14457945915b62ddc327873b15260d1c00a87cd05e605da01bc513012500d69148d6d052206fc3558a8880031324000403381ee0002018c0ef000100be0478168804f03ac2eb8c16804b13440714021819a2a4c17a8359004201ac09190f8804303345498bc900422ab432b93530cb2521c457827b1e3e2a6a010ca93019a193404a401f80262ab43738040802f001c567400f9c1634fc148905b040a300a006c057000100262688afe800b14644498092800306f4053800f00120014018800d0296005c097812102e200dc1fd801f000226cc01e813e803f0024097905b02e1005e00780091eda0d1419d8131025e05c2007c0091eda00140a58165023a41ac93b80bd019243aa004c14b008600340a58121000a003c00680310296009c05383fb006600dc012800901e2043403b842d0d4e24cc01081571cc226cc09b9243003e038400b4021832a054c8614009804e003405383fb004a00dc950800500620004010814b025e16c48118fb90042052c0ab85831d6614140748a55145a0d640044027806200340078039068a3e040008027000a00840a5812f014e007c5cf92430d4e01dc07885b1013a09b408482b3002d007e053812f0296039c08b8fb90b06012c00f80f1216649b200fc14b0b6200d40c64017814e04bc0188001001a00840a58b9f005e490c35686a705fe01dc37986f501e206ec2d8825101ea3acc3bd815f011900160068031029604bc0538121022606fc5cf8005003e005c01c92430d4e0bfc03b94250375005e0028113001e029c00692a1086206940808017037500e6000814b028a009e77c9403033a404a00fc0050226029c0978b9f029606fc0188001053234247b6817103c22394017814f1ff23dbc7568e2d0206011c10d40058226003c053812f173e052c0df8135001a0484018802100a60adc15c80390076001468489af1eda05c4759833d006e0fec00f8439086e408c2828c31025a3dfa00fc021029604040ae86f5189a04fc951801e800b003c089926900a604bc0538135056e0ae401c803b029606fc0068121173e00c40008299009201e421880270872374c025819302b200bc0024027801e012403c84310296044c9348053025e029c09a82b7057200e401d81bf001a04845cf803100020a6488094630096009c19e8005800a16dc0d04049801a052c090812f014e044c5cf80b68077046404480c28073052c063812901e2069c03f9296806b16f42db8f76804f3db40e98192802f01e435181010de600340159425283a08cc323400f801a003c013862b0201003e006862b021a005a006c0eb020e020403b80f1014e0614013804b001a4ad40074031806204bc0538fbe8063419c07580770de61bdc1fa4027814e00d2010c031029600848338001004e31aa018c039006218ac0864031829600c201cc14b01d601dc078803198ca061409d804a804f09745c940218102041a00bc0170096009c0104017a5be13940188475090a005c02a8c4d00e618ac81a8e35205a41446c940358226499c4bf81ba804f00340b3802702f5003600681331b1500c60188d8d02824072018c0d30292362a011c05f160e021200cc0390062008c0cb401780b606d2009c6b50d6e0142007c13302ce) (ReplayFast.packedGroup 5 0x7140d9800f028606f400e802300360094365825d27f20e9c3e2835106a61fac082832f177100960d981431712086419792a70fd62d743e28309048a06e2011c1bd0bba1c1ca0c802b16bd007600a80010c2606f4007800700361b9c32d925f283205d45af80590355006e0e2800f037a2e4c02880d9048a0d440a280450f61006602d8092802b00cc00040138c560002007c0a9001e03cc00380af1696184c00a8b4f00262e5c5829143161e06e412290750f5a1eac43987ef03822cac0cc8087070d00560e38b1e80270a640de400f801e0004309803316a62c1436480a906b22ccc01e81c700ea2d2c0098b0f1e3e4d7413d867c802702a402c86350b9608ba007c0a916a6006c582400d81020002005c0a323f10026374802e8003002c00980af049a00ac0058013049a18d400080090026091400c800d268602ec0048013048a0064006934326461f0c8418ff50125003600080368017002435b801900260914373801500161bbc47f87f30f9a4c8c1c180628017005400080090032004c122864d1742002c3e1800d0d920bd49a1908301ba02ec01f93d900cd002e0058015001e00240d5807b223a2d7200ac0af0289003e05781450026093400982450012028400680190f8a1fac3e19083001e1c3432c8ff32911003e364838300f500363e19083003241143e287eb0706020a000c0090032004c12280af038603ac35d80010af201fc006814501421f0c84187c7208a00e2006c0010016070c353800f0025000600580f1001200640098245015e00040a881c30d7605140064001838603c404f80eb01da0d3449981eb2432000400e400d81e202843e19083279a1f1a005c24d0025002600980af00122d2c00583510046070c35380eb049a24cc92182331dae509400e400b801200545a540098b6a003400c800902f2002a004cdab00321b9c2da800d0b961fdc3f5802527260022006c019015e003405e8023006a009c2de8f82804f0064057800d0046004c8b1800b025e463c08b8027007900d60548dab0dce427c33a9353160900362da8019001a04ec0c2800a801b004c1268345126602bc0068ed700ca010c558400d802609341a2916300aa0034009824d015e00ae0908034801b0034009905b1ef609341a2893322c600ac01d81911eda54b4905403b81d6035c217886c8057071c37a80eb049a0d14499905b22c6454c222942501ae43d40c480de802700ec02380190056004c01e816b0d920bd49618305070609bc186403b808e006401580130dce36ac05a909f038e19d49a9803a808f011c07581c301d200b601680ba808f00ac00c807b0d2a020a015c013008e))) (q (ReplayFast.packedGroup 4 0x306a005caf915ca002c56f88c52365004e00980c50379004600a802e801700540934009802a03b2001c05d00120004007800b0006004404c864d033d00465b7818725864fe2001c1430796001c2728003002204ec60d401180ea3702005c05d003e005c03a8ac480130054004805d00ea2b1400385770b9215fc0084009802a0004009805d001e01d402d8009000e15dc2e4857f18a247f45bf400997124fe43e287eb07060d441ac8c650cce0452000c005010603a40008081003100160de8009000a03a408f802c800b006c007800901d203340058069000e001405d400b8012003c00d80e9019a050c0de86cb04ba0e9c1a885dd0e0e002c0a2401b80f6002600d81bd001e002400e80210cb61b142ee834d0232054c2bc857f098a1c2c8fe889d0f8a1f540688b5d01b6192c0b584ee803b0024003801b003a2b3a004c0150036003c0de85dd001201ac54982f500462b3c06c914306a2041454d40238cb6227a004c00f037a002400a865b0e0e1b9c000861324be50640ba8145022206aa004c1bd001e00245c48c65015e184c8a180231771002600a8029001e06f40008031003a06640128b6f00120efa012c0150332000430986b7005e1ba40118c1122862e9a011c071048a4e84991401d801e06f45c9805101b20914029401b802a) (q (ReplayFast.packedGroup 2 0x1b9c6308b8f23fa0d642bf838301121fcc9d48c1c8013000400280090006003498c80288013000c0068c4d0a32161c8fe8b768007000c00486e9002206f2004c0090026000c00786b7008206f400081391e8230845b7811f002247f42c28c1a8013004c0db8003001e000435b80410526002c004811f00ea) (ReplayFast.packedGroup 0 0xc006800500120004635800718c100060018009000236ac002800d0006)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35366 : (runProg 6 (evenMask 217) (s35366,get4 s35366 0) p35366).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H4_R1_H1_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z3 := (m.upC 0 0 [1, 2] (by decide))
  have Z4 := (m.upC 0 0 [1, 4] (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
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
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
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
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z307 := (m.upC 6 0 [4, 2] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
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
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z463 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z559 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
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
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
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
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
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
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1024 := (m.upC 20 0 [21, 22, 16] (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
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
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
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
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1680 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1713 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1766 := (m.upC 34 0 [35, 32, 38] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1777 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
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
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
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
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2422 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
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
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2617 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2676 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2685 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2746 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2749 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2755 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2786 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2787 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2879 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2881 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2903 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
  have Z2937 := (m.upC 56 0 [57, 24] (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
  have Z2944 := (m.upC 56 0 [60, 24] (by decide))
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
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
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
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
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
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3627 := (m.bitC 32 3 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3898 := (m.poolC true [13] [2, 4] 0 1 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z3995 := (m.poolC true [11, 28] [4] 0 0 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4016 := (m.poolC true [11, 42] [4] 0 1 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4045 := (m.poolC true [11, 62] [2] 0 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4048 := (m.poolC true [11, 62] [4] 0 1 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4219 := (m.poolC true [21, 42] [4] 0 0 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4280 := (m.poolC true [25, 42] [4] 0 1 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4335 := (m.poolC true [26, 42] [4] 0 0 (by decide))
  have Z4336 := (m.poolC true [26, 42] [4] 0 1 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4375 := (m.poolC true [28, 35] [4] 0 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [2] 1 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [4] 0 1 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4394 := (m.poolC true [28, 47] [2] 1 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4473 := (m.poolC true [35, 41] [2] 0 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4487 := (m.poolC true [35, 47] [4] 0 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4519 := (m.poolC true [37, 42] [4] 0 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4557 := (m.poolC true [41, 44] [2] 0 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [4] 0 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4591 := (m.poolC true [42, 44] [4] 0 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [4] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [4] 0 1 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [4] 0 1 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4685 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6005 := (m.poolC false [3, 36] [57] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 36] [60] 0 0 (by decide))
  have Z6009 := (m.poolC false [3, 39] [57] 0 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6011 := (m.poolC false [3, 39] [60] 0 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 36] [60] 0 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 20] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6213 := (m.poolC false [10, 39] [57] 0 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [57] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [57] 1 0 (by decide))
  have Z6245 := (m.poolC false [12, 20] [57] 0 0 (by decide))
  have Z6247 := (m.poolC false [12, 20] [60] 0 0 (by decide))
  have Z6269 := (m.poolC false [12, 36] [57] 0 0 (by decide))
  have Z6271 := (m.poolC false [12, 36] [60] 0 0 (by decide))
  have Z6273 := (m.poolC false [12, 39] [57] 0 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [57] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [57] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6329 := (m.poolC false [15, 39] [57] 0 0 (by decide))
  have Z6337 := (m.poolC false [15, 46] [57] 0 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6409 := (m.poolC false [18, 27] [57] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6411 := (m.poolC false [18, 27] [60] 0 0 (by decide))
  have Z6425 := (m.poolC false [18, 36] [57] 0 0 (by decide))
  have Z6427 := (m.poolC false [18, 36] [60] 0 0 (by decide))
  have Z6431 := (m.poolC false [18, 39] [60] 0 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6471 := (m.poolC false [20, 36] [60] 0 0 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6563 := (m.poolC false [27, 51] [60] 0 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6581 := (m.poolC false [30, 39] [57] 0 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6633 := (m.poolC false [34, 39] [57] 0 0 (by decide))
  have Z6641 := (m.poolC false [34, 46] [57] 0 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6653 := (m.poolC false [36, 39] [57] 0 0 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6661 := (m.poolC false [36, 46] [57] 0 0 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6677 := (m.poolC false [39, 46] [57] 0 0 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [12, 18, 39] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 36, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 36, 54] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 20, 39] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 36, 46] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [20, 39, 46] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 36, 54] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 36] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 36, 46] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h20 h28 h30 h44 h46 h50 h56 h64 h80 h84 h88 h90 h91 h106 h107 h114 h117 h120
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u24 := (R u88 Z1182 88)
  have u108 := (R u44 Z2242 44)
  have u53 := (R u117 Z2719 117)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u125 := (R u126 (R u121 (R u117 Z3155 117) 121) 126)
  have good : Claims4 f s35366 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3641,(R Z7650 u28 28),(R u1 Z3 1)⟩,⟨(R u7 Z725 7),(R (R Z4675 u50 50) u114 114),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u44 Z1820 44),(R (R Z5681 u50 50) u114 114),(R u44 Z1820 44),(R u44 Z1820 44)⟩,⟨Z2651,(R Z6933 u80 80),Z2651,Z2651⟩⟩,⟨⟨Z163,Z3861,Z163,Z163⟩,⟨Z1044,(R (R Z4942 u90 90) u106 106),Z1044,Z1044⟩,⟨Z1961,Z6006,Z1961,Z1961⟩,⟨(R (R u56 (R Z2903 u24 24) 56) u64 64),(R (R Z7072 u28 28) u80 80),(R (R u56 (R Z2903 u24 24) 56) u64 64),(R (R u56 (R Z2903 u24 24) 56) u64 64)⟩⟩,⟨⟨(R u7 Z335 7),(R Z4192 u90 90),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u121 Z1280 121),(R (R (R Z5317 u90 90) u91 91) u106 106),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u121 Z2128 121),(R Z6563 u28 28),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u126 Z3208 126),(R Z7254 u28 28),(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨Z557,Z4419,Z557,Z557⟩,⟨Z1606,(R (R Z5476 u91 91) u107 107),Z1606,Z1606⟩,⟨Z2402,Z6812,Z2402,Z2402⟩,⟨Z3443,(R Z7458 u80 80),Z3443,Z3443⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),Z3679,(R Z7743 u28 28),(R u65 Z21 65)⟩,⟨Z781,(R (R Z4784 u90 90) u91 91),Z781,Z781⟩,⟨(R u44 Z1836 44),(R (R Z5742 u50 50) u114 114),(R u44 Z1836 44),(R u44 Z1836 44)⟩,⟨(R u56 (R u20 Z2684 20) 56),Z6973,(R u56 (R u20 Z2684 20) 56),(R u56 (R u20 Z2684 20) 56)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z3884,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R (R Z1098 u24 24) u30 30),(R (R Z4985 u50 50) u114 114),(R (R Z1098 u24 24) u30 30),(R (R Z1098 u24 24) u30 30)⟩,⟨(R u7 Z1986 7),Z6118,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u121 Z2953 121),Z7101,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u1 Z401 1),(R Z4259 u90 90),(R u1 Z401 1),(R u1 Z401 1)⟩,⟨Z1461,(R (R Z5354 u90 90) u107 107),Z1461,Z1461⟩,⟨(R u44 Z2247 44),Z6702,(R u44 Z2247 44),(R u44 Z2247 44)⟩,⟨(R Z3260 u125 125),(R Z7300 u80 80),(R Z3260 u125 125),(R Z3260 u125 125)⟩⟩,⟨⟨Z621,Z4506,Z621,Z621⟩,⟨(R u1 Z1675 1),Z5525,(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨Z2435,Z6860,Z2435,Z2435⟩,⟨Z3500,Z7506,Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3737,(R Z7767 u28 28),(R u1 Z37 1)⟩,⟨(R u65 Z856 65),Z4837,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R Z1868 u108 108),(R (R (R Z5790 u50 50) u107 107) u114 114),(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨(R (R u117 Z2766 117) u125 125),Z7017,(R (R u117 Z2766 117) u125 125),(R (R u117 Z2766 117) u125 125)⟩⟩,⟨⟨Z294,(R Z4014 u107 107),Z294,Z294⟩,⟨Z1129,(R Z5027 u107 107),Z1129,Z1129⟩,⟨(R u71 Z2022 71),Z6273,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u57 Z3021 57),Z7147,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨Z456,(R Z4319 u91 91),Z456,Z456⟩,⟨(R Z1499 u125 125),(R (R Z5385 u90 90) u107 107),(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨(R u44 Z2266 44),Z6743,(R u44 Z2266 44),(R u44 Z2266 44)⟩,⟨Z3335,(R Z7356 u28 28),Z3335,Z3335⟩⟩,⟨⟨Z650,(R (R (R Z4567 u50 50) u106 106) u114 114),Z650,Z650⟩,⟨(R Z1735 u50 50),(R (R Z5576 u50 50) u114 114),(R Z1735 u50 50),(R Z1735 u50 50)⟩,⟨Z2482,Z6888,Z2482,Z2482⟩,⟨Z3534,(R Z7568 u28 28),Z3534,Z3534⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3818,Z7818,(R u65 Z69 65)⟩,⟨Z956,(R Z4871 u107 107),Z956,Z956⟩,⟨Z1924,(R (R Z5838 u50 50) u114 114),Z1924,Z1924⟩,⟨(R u56 Z2834 56),(R Z7043 u28 28),(R u56 Z2834 56),(R u56 Z2834 56)⟩⟩,⟨⟨(R u71 Z318 71),(R Z4064 u91 91),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u71 Z1175 71),(R (R Z5241 u50 50) u114 114),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2071,Z6390,Z2071,Z2071⟩,⟨(R Z3120 u108 108),(R (R Z7192 u28 28) u80 80),(R Z3120 u108 108),(R Z3120 u108 108)⟩⟩,⟨⟨Z514,(R Z4366 u91 91),Z514,Z514⟩,⟨Z1574,(R (R Z5434 u91 91) u107 107),Z1574,Z1574⟩,⟨Z2334,Z6776,Z2334,Z2334⟩,⟨Z3386,(R (R Z7413 u28 28) u80 80),Z3386,Z3386⟩⟩,⟨⟨(R Z699 u80 80),(R Z4619 u107 107),(R Z699 u80 80),(R Z699 u80 80)⟩,⟨Z1782,(R (R Z5638 u50 50) u114 114),Z1782,Z1782⟩,⟨Z2619,Z6912,Z2619,Z2619⟩,⟨Z3609,Z7612,Z3609,Z3609⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3647,Z7673,(R u1 Z7 1)⟩,⟨(R u71 Z748 71),(R (R Z4688 u50 50) u114 114),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1824,Z5692,Z1824,Z1824⟩,⟨Z2661,(R Z6939 u80 80),Z2661,Z2661⟩⟩,⟨⟨Z189,Z3868,Z189,Z189⟩,⟨Z1051,(R Z4951 u90 90),Z1051,Z1051⟩,⟨Z1966,Z6011,Z1966,Z1966⟩,⟨(R u57 Z2938 57),(R Z7076 u80 80),(R u57 Z2938 57),(R u57 Z2938 57)⟩⟩,⟨⟨(R u7 Z341 7),Z4200,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R (R Z1314 u28 28) u30 30),(R Z5327 u90 90),(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,⟨(R u44 Z2191 44),Z6602,(R u44 Z2191 44),(R u44 Z2191 44)⟩,⟨Z3231,Z7265,Z3231,Z3231⟩⟩,⟨⟨Z574,(R Z4435 u107 107),Z574,Z574⟩,⟨Z1633,(R (R (R Z5488 u50 50) u91 91) u114 114),Z1633,Z1633⟩,⟨Z2412,(R Z6839 u28 28),Z2412,Z2412⟩,⟨Z3449,(R Z7468 u80 80),Z3449,Z3449⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3692,(R Z7749 u28 28),(R u65 Z25 65)⟩,⟨(R u1 Z814 1),(R Z4799 u91 91),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1847,(R (R Z5759 u106 106) u107 107),Z1847,Z1847⟩,⟨(R (R (R Z2714 u84 84) u114 114) u120 120),Z6980,(R (R (R Z2714 u84 84) u114 114) u120 120),(R (R (R Z2714 u84 84) u114 114) u120 120)⟩⟩,⟨⟨Z268,Z3974,Z268,Z268⟩,⟨(R u88 Z1104 88),(R Z4993 u107 107),(R u88 Z1104 88),(R u88 Z1104 88)⟩,⟨(R u7 Z1993 7),Z6178,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u121 Z2961 121),Z7112,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u65 Z418 65),(R (R Z4275 u90 90) u106 106),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R Z1471 u30 30),(R Z5361 u90 90),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨(R u44 Z2251 44),(R Z6716 u80 80),(R u44 Z2251 44),(R u44 Z2251 44)⟩,⟨(R u126 Z3294 126),(R Z7310 u28 28),(R u126 Z3294 126),(R u126 Z3294 126)⟩⟩,⟨⟨Z628,Z4527,Z628,Z628⟩,⟨(R u65 Z1694 65),(R (R Z5542 u106 106) u107 107),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R Z2448 u107 107),Z6866,(R Z2448 u107 107),(R Z2448 u107 107)⟩,⟨Z3509,(R Z7526 u28 28),Z3509,Z3509⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3750,Z7776,(R u1 Z41 1)⟩,⟨(R u20 Z875 20),(R (R Z4843 u50 50) u114 114),(R u20 Z875 20),(R u20 Z875 20)⟩,⟨Z1873,(R Z5800 u107 107),Z1873,Z1873⟩,⟨(R (R u117 Z2771 117) u125 125),Z7022,(R (R u117 Z2771 117) u125 125),(R (R u117 Z2771 117) u125 125)⟩⟩,⟨⟨(R u7 Z302 7),Z4024,(R u7 Z302 7),(R u7 Z302 7)⟩,⟨(R u7 Z1146 7),Z5040,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2032,(R (R Z6310 u28 28) u80 80),Z2032,Z2032⟩,⟨(R u57 Z3031 57),Z7160,(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨Z462,(R (R Z4332 u91 91) u106 106),Z462,Z462⟩,⟨(R u126 Z1541 126),(R Z5395 u90 90),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨Z2310,Z6750,Z2310,Z2310⟩,⟨Z3353,Z7377,Z3353,Z3353⟩⟩,⟨⟨Z654,(R Z4587 u106 106),Z654,Z654⟩,⟨Z1751,(R Z5610 u106 106),Z1751,Z1751⟩,⟨(R (R Z2503 u80 80) u108 108),Z6893,(R (R Z2503 u80 80) u108 108),(R (R Z2503 u80 80) u108 108)⟩,⟨Z3568,(R Z7589 u28 28),Z3568,Z3568⟩⟩⟩,⟨⟨⟨Z88,Z3825,Z7825,Z88⟩,⟨(R (R Z968 u84 84) u91 91),Z4882,(R (R Z968 u84 84) u91 91),(R (R Z968 u84 84) u91 91)⟩,⟨Z1934,(R (R Z5855 u50 50) u114 114),Z1934,Z1934⟩,⟨(R u117 Z2863 117),Z7048,(R u117 Z2863 117),(R u117 Z2863 117)⟩⟩,⟨⟨(R u71 Z322 71),Z4079,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R (R u88 (R Z1230 u84 84) 88) u120 120),(R (R (R Z5271 u50 50) u106 106) u114 114),(R (R u88 (R Z1230 u84 84) 88) u120 120),(R (R u88 (R Z1230 u84 84) 88) u120 120)⟩,⟨(R Z2079 u120 120),(R Z6411 u28 28),(R Z2079 u120 120),(R Z2079 u120 120)⟩,⟨(R u62 (R u57 Z3130 57) 62),(R Z7197 u80 80),(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨(R Z540 u91 91),Z4379,(R Z540 u91 91),(R Z540 u91 91)⟩,⟨Z1582,(R Z5438 u91 91),Z1582,Z1582⟩,⟨(R Z2344 u125 125),(R Z6784 u80 80),(R Z2344 u125 125),(R Z2344 u125 125)⟩,⟨Z3412,(R Z7421 u80 80),Z3412,Z3412⟩⟩,⟨⟨Z703,(R (R Z4627 u50 50) u114 114),Z703,Z703⟩,⟨Z1790,(R (R Z5657 u50 50) u114 114),Z1790,Z1790⟩,⟨Z2632,Z6919,Z2632,Z2632⟩,⟨Z3614,Z7620,Z3614,Z3614⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3663,(R Z7733 u28 28),(R u1 Z13 1)⟩,⟨Z770,(R Z4742 u107 107),Z770,Z770⟩,⟨Z1828,Z5700,Z1828,Z1828⟩,⟨Z2665,Z6959,Z2665,Z2665⟩⟩,⟨⟨Z194,Z3876,Z194,Z194⟩,⟨(R u117 Z1058 117),(R (R Z4957 u91 91) u107 107),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z1972,(R Z6042 u80 80),Z1972,Z1972⟩,⟨(R u57 Z2943 57),Z7088,(R u57 Z2943 57),(R u57 Z2943 57)⟩⟩,⟨⟨(R u71 Z364 71),(R Z4219 u107 107),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R Z1365 u28 28),(R Z5339 u90 90),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R u44 Z2198 44),Z6641,(R u44 Z2198 44),(R u44 Z2198 44)⟩,⟨Z3245,Z7282,Z3245,Z3245⟩⟩,⟨⟨(R (R Z594 u80 80) u108 108),Z4462,(R (R Z594 u80 80) u108 108),(R (R Z594 u80 80) u108 108)⟩,⟨(R u88 Z1643 88),(R (R (R Z5497 u50 50) u91 91) u114 114),(R u88 Z1643 88),(R u88 Z1643 88)⟩,⟨Z2422,(R Z6843 u28 28),Z2422,Z2422⟩,⟨Z3455,(R Z7477 u80 80),Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3718,(R Z7754 u28 28),(R u65 Z29 65)⟩,⟨(R u65 Z840 65),(R Z4806 u91 91),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1854,(R (R (R Z5768 u50 50) u106 106) u114 114),Z1854,Z1854⟩,⟨(R u117 Z2746 117),(R Z6995 u28 28),(R u117 Z2746 117),(R u117 Z2746 117)⟩⟩,⟨⟨Z285,(R Z3988 u90 90),Z285,Z285⟩,⟨(R u88 Z1113 88),(R Z5014 u106 106),(R u88 Z1113 88),(R u88 Z1113 88)⟩,⟨(R u71 Z2007 71),Z6213,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨Z2965,(R Z7132 u28 28),Z2965,Z2965⟩⟩,⟨⟨(R u65 Z427 65),(R Z4283 u90 90),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1476,(R (R Z5375 u90 90) u106 106),Z1476,Z1476⟩,⟨(R u44 Z2255 44),Z6732,(R u44 Z2255 44),(R u44 Z2255 44)⟩,⟨(R Z3315 u120 120),Z7325,(R Z3315 u120 120),(R Z3315 u120 120)⟩⟩,⟨⟨Z635,Z4551,Z635,Z635⟩,⟨(R u65 Z1701 65),(R Z5550 u106 106),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R Z2452 u107 107),Z6873,(R Z2452 u107 107),(R Z2452 u107 107)⟩,⟨Z3519,Z7533,Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3756,Z7784,(R u1 Z45 1)⟩,⟨(R (R (R Z914 u84 84) u90 90) u114 114),(R Z4861 u106 106),(R (R (R Z914 u84 84) u90 90) u114 114),(R (R (R Z914 u84 84) u90 90) u114 114)⟩,⟨(R u117 Z1900 117),(R (R (R Z5806 u50 50) u107 107) u114 114),(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u62 Z2792 62),Z7028,(R u62 Z2792 62),(R u62 Z2792 62)⟩⟩,⟨⟨(R u7 Z307 7),Z4045,(R u7 Z307 7),(R u7 Z307 7)⟩,⟨(R u88 (R u71 Z1161 71) 88),Z5050,(R u88 (R u71 Z1161 71) 88),(R u88 (R u71 Z1161 71) 88)⟩,⟨(R u56 Z2044 56),(R Z6329 u80 80),(R u56 Z2044 56),(R u56 Z2044 56)⟩,⟨(R u121 Z3046 121),Z7166,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R Z487 u90 90),(R Z4339 u91 91),(R Z487 u90 90),(R Z487 u90 90)⟩,⟨Z1553,(R (R (R Z5406 u50 50) u90 90) u114 114),Z1553,Z1553⟩,⟨(R Z2319 u46 46),Z6756,(R Z2319 u46 46),(R Z2319 u46 46)⟩,⟨Z3373,Z7386,Z3373,Z3373⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R Z4594 u107 107),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨(R (R Z1762 u106 106) u114 114),(R Z5617 u107 107),(R (R Z1762 u106 106) u114 114),(R (R Z1762 u106 106) u114 114)⟩,⟨Z2507,Z6898,Z2507,Z2507⟩,⟨Z3575,(R Z7594 u28 28),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3830,Z7846,(R u7 (R u1 Z101 1) 7)⟩,⟨(R u20 Z980 20),Z4888,(R u20 Z980 20),(R u20 Z980 20)⟩,⟨(R Z1948 u46 46),Z5966,(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨Z2868,(R Z7058 u28 28),Z2868,Z2868⟩⟩,⟨⟨(R u71 Z327 71),(R Z4087 u107 107),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R (R u88 (R Z1234 u84 84) 88) u120 120),(R (R Z5286 u50 50) u114 114),(R (R u88 (R Z1234 u84 84) 88) u120 120),(R (R u88 (R Z1234 u84 84) 88) u120 120)⟩,⟨Z2083,Z6442,Z2083,Z2083⟩,⟨(R u126 Z3200 126),Z7220,(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨(R (R Z545 u91 91) u107 107),(R Z4386 u107 107),(R (R Z545 u91 91) u107 107),(R (R Z545 u91 91) u107 107)⟩,⟨Z1594,(R (R (R Z5464 u91 91) u106 106) u107 107),Z1594,Z1594⟩,⟨(R u126 Z2377 126),(R Z6791 u80 80),(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3420,(R (R Z7446 u28 28) u80 80),Z3420,Z3420⟩⟩,⟨⟨(R u7 Z710 7),Z4648,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1797,(R Z5670 u106 106),Z1797,Z1797⟩,⟨Z2642,Z6924,Z2642,Z2642⟩,⟨Z3618,Z7625,Z3618,Z3618⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3671,(R Z7738 u28 28),(R u1 Z17 1)⟩,⟨Z774,Z4750,Z774,Z774⟩,⟨(R u44 Z1832 44),(R (R Z5726 u50 50) u114 114),(R u44 Z1832 44),(R u44 Z1832 44)⟩,⟨(R u56 (R u20 Z2673 20) 56),Z6966,(R u56 (R u20 Z2673 20) 56),(R u56 (R u20 Z2673 20) 56)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z3880,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1076,Z4967,Z1076,Z1076⟩,⟨Z1976,Z6074,Z1976,Z1976⟩,⟨(R u57 Z2948 57),Z7093,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z387,(R (R Z4231 u50 50) u114 114),Z387,Z387⟩,⟨(R (R (R Z1444 u84 84) u90 90) u91 91),(R (R (R Z5346 u50 50) u90 90) u114 114),(R (R (R Z1444 u84 84) u90 90) u91 91),(R (R (R Z1444 u84 84) u90 90) u91 91)⟩,⟨(R u44 Z2243 44),Z6661,(R u44 Z2243 44),(R u44 Z2243 44)⟩,⟨Z3256,(R Z7295 u80 80),Z3256,Z3256⟩⟩,⟨⟨(R (R Z598 u80 80) u108 108),(R Z4474 u106 106),(R (R Z598 u80 80) u108 108),(R (R Z598 u80 80) u108 108)⟩,⟨(R u1 Z1663 1),(R (R Z5515 u50 50) u114 114),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2427,Z6851,Z2427,Z2427⟩,⟨Z3470,Z7495,Z3470,Z3470⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3729,(R Z7760 u28 28),(R u65 Z33 65)⟩,⟨(R u65 Z849 65),Z4819,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1863,(R (R (R Z5777 u50 50) u106 106) u114 114),Z1863,Z1863⟩,⟨(R u117 Z2757 117),Z7003,(R u117 Z2757 117),(R u117 Z2757 117)⟩⟩,⟨⟨Z290,Z3996,Z290,Z290⟩,⟨(R u88 Z1118 88),(R Z5020 u106 106),(R u88 Z1118 88),(R u88 Z1118 88)⟩,⟨(R u71 Z2016 71),Z6245,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u126 (R u121 Z2992 121) 126),Z7139,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨Z440,(R Z4296 u90 90),Z440,Z440⟩,⟨(R Z1495 u125 125),(R (R Z5381 u90 90) u106 106),(R Z1495 u125 125),(R Z1495 u125 125)⟩,⟨(R u44 Z2259 44),Z6739,(R u44 Z2259 44),(R u44 Z2259 44)⟩,⟨Z3325,(R Z7333 u28 28),Z3325,Z3325⟩⟩,⟨⟨Z644,(R Z4557 u106 106),Z644,Z644⟩,⟨Z1713,(R (R Z5566 u50 50) u114 114),Z1713,Z1713⟩,⟨(R u44 Z2461 44),Z6884,(R u44 Z2461 44),(R u44 Z2461 44)⟩,⟨Z3527,Z7547,Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3763,Z7798,(R u65 Z65 65)⟩,⟨(R u20 Z922 20),(R Z4867 u106 106),(R u20 Z922 20),(R u20 Z922 20)⟩,⟨(R u117 Z1909 117),Z5821,(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨Z2825,(R Z7038 u80 80),Z2825,Z2825⟩⟩,⟨⟨(R u7 Z314 7),(R Z4058 u90 90),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u71 Z1169 71),(R (R Z5213 u91 91) u107 107),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2058,Z6350,Z2058,Z2058⟩,⟨Z3106,Z7182,Z3106,Z3106⟩⟩,⟨⟨(R (R Z491 u90 90) u106 106),(R (R (R Z4346 u50 50) u91 91) u114 114),(R (R Z491 u90 90) u106 106),(R (R Z491 u90 90) u106 106)⟩,⟨Z1560,(R (R Z5422 u91 91) u107 107),Z1560,Z1560⟩,⟨Z2325,Z6761,Z2325,Z2325⟩,⟨Z3380,(R Z7403 u80 80),Z3380,Z3380⟩⟩,⟨⟨Z686,(R (R (R Z4600 u50 50) u107 107) u114 114),Z686,Z686⟩,⟨Z1766,Z5630,Z1766,Z1766⟩,⟨(R u121 (R u117 Z2550 117) 121),(R Z6902 u80 80),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3594,Z7600,Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3854,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R (R (R u20 Z996 20) u24 24) u28 28),(R (R Z4931 u50 50) u114 114),(R (R (R u20 Z996 20) u24 24) u28 28),(R (R (R u20 Z996 20) u24 24) u28 28)⟩,⟨Z1953,Z5994,Z1953,Z1953⟩,⟨(R u56 Z2884 56),Z7062,(R u56 Z2884 56),(R u56 Z2884 56)⟩⟩,⟨⟨(R u71 Z331 71),(R (R Z4099 u50 50) u114 114),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u57 Z1248 57),(R (R Z5302 u50 50) u114 114),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u57 Z2095 57),(R Z6538 u28 28),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u126 Z3204 126),(R Z7248 u28 28),(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R u44 Z550 44),Z4394,(R u44 Z550 44),(R u44 Z550 44)⟩,⟨(R Z1602 u91 91),(R (R Z5472 u91 91) u106 106),(R Z1602 u91 91),(R Z1602 u91 91)⟩,⟨(R u126 Z2390 126),Z6801,(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3427,(R (R Z7451 u28 28) u80 80),Z3427,Z3427⟩⟩,⟨⟨(R u7 Z719 7),Z4666,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R Z1816 u107 107),(R (R (R Z5674 u50 50) u107 107) u114 114),(R Z1816 u107 107),(R Z1816 u107 107)⟩,⟨Z2646,Z6929,Z2646,Z2646⟩,⟨Z3632,(R Z7643 u28 28),Z3632,Z3632⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3642,Z7654,(R u1 Z4 1)⟩,⟨(R u71 Z742 71),(R (R Z4685 u50 50) u114 114),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1821,Z5686,Z1821,Z1821⟩,⟨Z2656,(R (R Z6936 u28 28) u80 80),Z2656,Z2656⟩⟩,⟨⟨Z182,Z3862,Z182,Z182⟩,⟨(R Z1046 u53 53),(R (R Z4943 u90 90) u107 107),(R Z1046 u53 53),(R Z1046 u53 53)⟩,⟨Z1962,Z6007,Z1962,Z1962⟩,⟨(R (R u56 (R Z2904 u24 24) 56) u64 64),(R Z7073 u80 80),(R (R u56 (R Z2904 u24 24) 56) u64 64),(R (R u56 (R Z2904 u24 24) 56) u64 64)⟩⟩,⟨⟨(R u7 Z336 7),(R Z4195 u91 91),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R (R Z1282 u90 90) u91 91),(R (R (R Z5318 u90 90) u91 91) u107 107),(R (R Z1282 u90 90) u91 91),(R (R Z1282 u90 90) u91 91)⟩,⟨(R (R Z2131 u106 106) u107 107),(R Z6566 u28 28),(R (R Z2131 u106 106) u107 107),(R (R Z2131 u106 106) u107 107)⟩,⟨(R u126 Z3209 126),Z7258,(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨(R u44 Z559 44),Z4427,(R u44 Z559 44),(R u44 Z559 44)⟩,⟨(R (R (R (R Z1628 u24 24) u28 28) u30 30) u64 64),(R Z5481 u91 91),(R (R (R (R Z1628 u24 24) u28 28) u30 30) u64 64),(R (R (R (R Z1628 u24 24) u28 28) u30 30) u64 64)⟩,⟨Z2403,Z6813,Z2403,Z2403⟩,⟨Z3445,(R Z7459 u80 80),Z3445,Z3445⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),Z3689,(R Z7745 u28 28),(R u65 Z22 65)⟩,⟨Z783,(R (R (R Z4793 u50 50) u90 90) u114 114),Z783,Z783⟩,⟨Z1837,(R (R Z5754 u106 106) u107 107),Z1837,Z1837⟩,⟨(R u56 (R u20 Z2685 20) 56),Z6975,(R u56 (R u20 Z2685 20) 56),(R u56 (R u20 Z2685 20) 56)⟩⟩,⟨⟨Z247,Z3885,Z247,Z247⟩,⟨(R (R Z1100 u24 24) u30 30),Z4990,(R (R Z1100 u24 24) u30 30),(R (R Z1100 u24 24) u30 30)⟩,⟨(R u7 Z1987 7),Z6122,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u121 Z2955 121),Z7102,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u1 Z405 1),(R Z4263 u90 90),(R u1 Z405 1),(R u1 Z405 1)⟩,⟨Z1464,(R Z5356 u90 90),Z1464,Z1464⟩,⟨(R u44 Z2248 44),Z6710,(R u44 Z2248 44),(R u44 Z2248 44)⟩,⟨(R Z3261 u125 125),(R Z7301 u80 80),(R Z3261 u125 125),(R Z3261 u125 125)⟩⟩,⟨⟨Z623,(R Z4515 u106 106),Z623,Z623⟩,⟨Z1680,(R (R Z5526 u50 50) u114 114),Z1680,Z1680⟩,⟨Z2437,Z6861,Z2437,Z2437⟩,⟨Z3501,(R Z7522 u28 28),Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3738,(R Z7768 u28 28),(R u1 Z38 1)⟩,⟨Z859,(R Z4839 u106 106),Z859,Z859⟩,⟨(R Z1869 u108 108),(R Z5794 u107 107),(R Z1869 u108 108),(R Z1869 u108 108)⟩,⟨(R (R u117 Z2767 117) u125 125),Z7019,(R (R u117 Z2767 117) u125 125),(R (R u117 Z2767 117) u125 125)⟩⟩,⟨⟨Z295,(R Z4016 u107 107),Z295,Z295⟩,⟨(R u7 Z1141 7),(R (R Z5030 u50 50) u114 114),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u71 Z2023 71),Z6286,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u57 Z3022 57),Z7153,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z459,(R Z4328 u91 91),Z459,Z459⟩,⟨(R u126 Z1530 126),(R (R Z5388 u90 90) u107 107),(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨(R u44 Z2267 44),Z6745,(R u44 Z2267 44),(R u44 Z2267 44)⟩,⟨Z3341,(R Z7357 u28 28),Z3341,Z3341⟩⟩,⟨⟨Z651,(R Z4570 u106 106),Z651,Z651⟩,⟨(R Z1736 u50 50),Z5580,(R Z1736 u50 50),(R Z1736 u50 50)⟩,⟨Z2488,Z6889,Z2488,Z2488⟩,⟨Z3563,Z7572,Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3820,Z7820,(R u65 Z70 65)⟩,⟨(R (R Z964 u84 84) u91 91),(R Z4874 u107 107),(R (R Z964 u84 84) u91 91),(R (R Z964 u84 84) u91 91)⟩,⟨Z1925,(R (R Z5841 u50 50) u114 114),Z1925,Z1925⟩,⟨Z2842,Z7044,Z2842,Z2842⟩⟩,⟨⟨(R u71 Z319 71),Z4067,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u88 Z1210 88),(R (R Z5252 u50 50) u114 114),(R u88 Z1210 88),(R u88 Z1210 88)⟩,⟨Z2074,Z6394,Z2074,Z2074⟩,⟨(R Z3121 u108 108),(R Z7193 u80 80),(R Z3121 u108 108),(R Z3121 u108 108)⟩⟩,⟨⟨Z515,(R Z4367 u91 91),Z515,Z515⟩,⟨Z1577,(R Z5435 u91 91),Z1577,Z1577⟩,⟨Z2336,(R Z6779 u80 80),Z2336,Z2336⟩,⟨Z3388,(R Z7416 u80 80),Z3388,Z3388⟩⟩,⟨⟨(R Z700 u80 80),(R Z4620 u107 107),(R Z700 u80 80),(R Z700 u80 80)⟩,⟨Z1787,(R (R Z5641 u50 50) u114 114),Z1787,Z1787⟩,⟨Z2620,Z6914,Z2620,Z2620⟩,⟨Z3610,Z7613,Z3610,Z3610⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3649,Z7675,(R u1 Z9 1)⟩,⟨(R u71 Z749 71),(R (R Z4691 u50 50) u114 114),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1825,(R (R Z5693 u50 50) u114 114),Z1825,Z1825⟩,⟨Z2662,(R Z6940 u80 80),Z2662,Z2662⟩⟩,⟨⟨(R Z190 u84 84),Z3873,(R Z190 u84 84),(R Z190 u84 84)⟩,⟨(R u117 Z1053 117),(R Z4952 u91 91),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨Z1968,Z6022,Z1968,Z1968⟩,⟨(R u57 Z2939 57),(R Z7077 u80 80),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u7 Z343 7),Z4203,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1358,(R (R Z5331 u90 90) u107 107),Z1358,Z1358⟩,⟨(R u44 Z2194 44),Z6610,(R u44 Z2194 44),(R u44 Z2194 44)⟩,⟨(R Z3232 u64 64),Z7273,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨Z575,Z4439,Z575,Z575⟩,⟨(R u88 Z1634 88),(R Z5492 u91 91),(R u88 Z1634 88),(R u88 Z1634 88)⟩,⟨Z2413,(R Z6840 u28 28),Z2413,Z2413⟩,⟨Z3451,(R Z7469 u80 80),Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3696,(R Z7751 u28 28),(R u65 Z26 65)⟩,⟨(R u1 Z817 1),(R Z4800 u91 91),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1848,(R (R Z5760 u106 106) u107 107),Z1848,Z1848⟩,⟨(R (R (R Z2715 u84 84) u114 114) u120 120),Z6981,(R (R (R Z2715 u84 84) u114 114) u120 120),(R (R (R Z2715 u84 84) u114 114) u120 120)⟩⟩,⟨⟨Z269,Z3976,Z269,Z269⟩,⟨(R u88 Z1105 88),(R (R Z4996 u50 50) u114 114),(R u88 Z1105 88),(R u88 Z1105 88)⟩,⟨(R u7 Z1995 7),(R Z6194 u28 28),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u121 Z2962 121),Z7113,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u65 Z421 65),(R (R Z4276 u90 90) u106 106),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R Z1472 u30 30),(R (R (R Z5367 u50 50) u90 90) u114 114),(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨(R u44 Z2252 44),Z6725,(R u44 Z2252 44),(R u44 Z2252 44)⟩,⟨(R u126 Z3302 126),Z7313,(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨Z629,(R (R Z4530 u50 50) u114 114),Z629,Z629⟩,⟨(R u65 Z1695 65),(R Z5543 u106 106),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R Z2449 u107 107),Z6867,(R Z2449 u107 107),(R Z2449 u107 107)⟩,⟨Z3512,(R Z7528 u28 28),Z3512,Z3512⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3752,Z7777,(R u1 Z42 1)⟩,⟨(R (R Z911 u84 84) u90 90),Z4848,(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z1893,(R Z5801 u107 107),Z1893,Z1893⟩,⟨Z2772,Z7024,Z2772,Z2772⟩⟩,⟨⟨(R u7 Z304 7),(R (R Z4026 u50 50) u114 114),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u7 Z1148 7),(R (R Z5042 u50 50) u114 114),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2035,(R Z6314 u80 80),Z2035,Z2035⟩,⟨(R u57 Z3033 57),Z7162,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z463,(R (R Z4334 u91 91) u107 107),Z463,Z463⟩,⟨(R u126 Z1542 126),(R (R (R Z5397 u50 50) u90 90) u114 114),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨Z2313,Z6751,Z2313,Z2313⟩,⟨Z3355,Z7378,Z3355,Z3355⟩⟩,⟨⟨Z657,(R Z4590 u107 107),Z657,Z657⟩,⟨(R (R Z1759 u106 106) u114 114),(R (R (R Z5611 u50 50) u106 106) u114 114),(R (R Z1759 u106 106) u114 114),(R (R Z1759 u106 106) u114 114)⟩,⟨(R Z2504 u80 80),Z6894,(R Z2504 u80 80),(R Z2504 u80 80)⟩,⟨Z3569,(R Z7590 u28 28),Z3569,Z3569⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3826,Z7830,(R u7 (R u1 Z89 1) 7)⟩,⟨(R Z969 u91 91),(R (R Z4883 u50 50) u114 114),(R Z969 u91 91),(R Z969 u91 91)⟩,⟨Z1937,(R (R Z5856 u50 50) u114 114),Z1937,Z1937⟩,⟨(R u117 Z2864 117),Z7050,(R u117 Z2864 117),(R u117 Z2864 117)⟩⟩,⟨⟨(R u71 Z324 71),(R Z4082 u106 106),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R (R u88 (R Z1231 u84 84) 88) u120 120),(R Z5272 u106 106),(R (R u88 (R Z1231 u84 84) 88) u120 120),(R (R u88 (R Z1231 u84 84) 88) u120 120)⟩,⟨(R Z2080 u120 120),Z6425,(R Z2080 u120 120),(R Z2080 u120 120)⟩,⟨(R u62 (R u57 Z3131 57) 62),(R Z7199 u80 80),(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨(R Z541 u107 107),(R Z4382 u106 106),(R Z541 u107 107),(R Z541 u107 107)⟩,⟨Z1583,(R Z5441 u91 91),Z1583,Z1583⟩,⟨(R Z2345 u125 125),(R Z6786 u80 80),(R Z2345 u125 125),(R Z2345 u125 125)⟩,⟨Z3413,(R Z7427 u80 80),Z3413,Z3413⟩⟩,⟨⟨(R Z704 u80 80),(R (R Z4628 u50 50) u114 114),(R Z704 u80 80),(R Z704 u80 80)⟩,⟨Z1791,(R (R Z5663 u106 106) u107 107),Z1791,Z1791⟩,⟨Z2635,Z6920,Z2635,Z2635⟩,⟨Z3615,Z7621,Z3615,Z3615⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3665,(R Z7734 u28 28),(R u1 Z14 1)⟩,⟨Z771,Z4744,Z771,Z771⟩,⟨(R u44 Z1829 44),(R (R (R Z5711 u50 50) u106 106) u114 114),(R u44 Z1829 44),(R u44 Z1829 44)⟩,⟨Z2666,(R Z6961 u28 28),Z2666,Z2666⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z3877,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u117 Z1064 117),(R (R (R Z4960 u50 50) u91 91) u114 114),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z1973,Z6046,Z1973,Z1973⟩,⟨(R u57 Z2944 57),Z7089,(R u57 Z2944 57),(R u57 Z2944 57)⟩⟩,⟨⟨(R u88 (R u71 Z366 71) 88),(R Z4220 u107 107),(R u88 (R u71 Z366 71) 88),(R u88 (R u71 Z366 71) 88)⟩,⟨Z1439,(R Z5341 u90 90),Z1439,Z1439⟩,⟨Z2202,Z6646,Z2202,Z2202⟩,⟨Z3246,Z7284,Z3246,Z3246⟩⟩,⟨⟨(R (R Z595 u80 80) u108 108),Z4466,(R (R Z595 u80 80) u108 108),(R (R Z595 u80 80) u108 108)⟩,⟨(R u88 Z1650 88),(R (R (R Z5498 u50 50) u91 91) u114 114),(R u88 Z1650 88),(R u88 Z1650 88)⟩,⟨Z2423,(R Z6846 u28 28),Z2423,Z2423⟩,⟨Z3456,(R Z7478 u80 80),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3725,(R Z7756 u28 28),(R u65 Z30 65)⟩,⟨(R u65 Z843 65),(R (R (R Z4807 u50 50) u91 91) u114 114),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1856,(R Z5772 u106 106),Z1856,Z1856⟩,⟨(R u117 Z2748 117),(R Z6996 u28 28),(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨Z287,(R Z3990 u91 91),Z287,Z287⟩,⟨(R u88 Z1114 88),(R (R (R Z5015 u50 50) u106 106) u114 114),(R u88 Z1114 88),(R u88 Z1114 88)⟩,⟨(R u71 Z2010 71),Z6226,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u62 (R u57 Z2966 57) 62),(R Z7134 u28 28),(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4284 u90 90),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1485,(R (R (R (R Z5376 u50 50) u90 90) u106 106) u114 114),Z1485,Z1485⟩,⟨(R u44 Z2256 44),(R Z6733 u80 80),(R u44 Z2256 44),(R u44 Z2256 44)⟩,⟨Z3319,Z7326,Z3319,Z3319⟩⟩,⟨⟨Z637,(R (R Z4554 u106 106) u107 107),Z637,Z637⟩,⟨(R u65 Z1703 65),(R (R (R Z5553 u50 50) u107 107) u114 114),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R Z2453 u107 107),Z6875,(R Z2453 u107 107),(R Z2453 u107 107)⟩,⟨Z3521,Z7534,Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3757,Z7788,(R u65 Z62 65)⟩,⟨(R (R Z915 u90 90) u114 114),(R (R (R Z4862 u50 50) u106 106) u114 114),(R (R Z915 u90 90) u114 114),(R (R Z915 u90 90) u114 114)⟩,⟨Z1902,(R Z5810 u107 107),Z1902,Z1902⟩,⟨(R u126 (R u117 Z2806 117) 126),Z7035,(R u126 (R u117 Z2806 117) 126),(R u126 (R u117 Z2806 117) 126)⟩⟩,⟨⟨(R u7 Z308 7),Z4046,(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R u88 (R u71 Z1163 71) 88),(R Z5195 u90 90),(R u88 (R u71 Z1163 71) 88),(R u88 (R u71 Z1163 71) 88)⟩,⟨(R u56 Z2047 56),(R Z6337 u80 80),(R u56 Z2047 56),(R u56 Z2047 56)⟩,⟨(R u121 Z3055 121),Z7170,(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨(R Z488 u106 106),(R Z4340 u91 91),(R Z488 u106 106),(R Z488 u106 106)⟩,⟨Z1554,(R (R (R Z5407 u50 50) u90 90) u114 114),Z1554,Z1554⟩,⟨(R Z2320 u46 46),Z6757,(R Z2320 u46 46),(R Z2320 u46 46)⟩,⟨Z3375,Z7387,Z3375,Z3375⟩⟩,⟨⟨Z683,(R Z4595 u107 107),Z683,Z683⟩,⟨(R (R Z1763 u106 106) u114 114),(R Z5618 u107 107),(R (R Z1763 u106 106) u114 114),(R (R Z1763 u106 106) u114 114)⟩,⟨(R u57 Z2521 57),Z6899,(R u57 Z2521 57),(R u57 Z2521 57)⟩,⟨Z3589,(R Z7595 u28 28),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3832,Z7852,(R u71 (R u65 Z115 65) 71)⟩,⟨(R u20 Z986 20),(R (R Z4889 u50 50) u114 114),(R u20 Z986 20),(R u20 Z986 20)⟩,⟨(R Z1950 u46 46),Z5974,(R Z1950 u46 46),(R Z1950 u46 46)⟩,⟨(R Z2876 u120 120),Z7059,(R Z2876 u120 120),(R Z2876 u120 120)⟩⟩,⟨⟨(R u71 Z328 71),(R Z4088 u107 107),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1235,(R (R Z5292 u50 50) u114 114),Z1235,Z1235⟩,⟨(R u57 Z2086 57),Z6471,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u126 Z3201 126),Z7221,(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨Z546,(R Z4387 u107 107),Z546,Z546⟩,⟨Z1595,(R (R Z5465 u91 91) u106 106),Z1595,Z1595⟩,⟨(R u126 Z2382 126),(R Z6796 u28 28),(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3422,(R (R Z7447 u28 28) u80 80),Z3422,Z3422⟩⟩,⟨⟨(R u7 Z713 7),(R (R Z4650 u50 50) u114 114),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R Z1813 u107 107),(R Z5671 u106 106),(R Z1813 u107 107),(R Z1813 u107 107)⟩,⟨Z2643,Z6925,Z2643,Z2643⟩,⟨Z3619,Z7630,Z3619,Z3619⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3674,(R Z7740 u28 28),(R u1 Z18 1)⟩,⟨Z775,Z4777,Z775,Z775⟩,⟨(R u44 Z1833 44),(R (R Z5732 u50 50) u114 114),(R u44 Z1833 44),(R u44 Z1833 44)⟩,⟨(R u20 Z2675 20),Z6968,(R u20 Z2675 20),(R u20 Z2675 20)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z3881,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1082,(R (R Z4973 u50 50) u114 114),Z1082,Z1082⟩,⟨Z1977,Z6079,Z1977,Z1977⟩,⟨(R u121 Z2949 121),(R Z7097 u28 28),(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u1 Z389 1),Z4247,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R (R Z1445 u84 84) u91 91),(R Z5347 u90 90),(R (R Z1445 u84 84) u91 91),(R (R Z1445 u84 84) u91 91)⟩,⟨(R u44 Z2244 44),Z6666,(R u44 Z2244 44),(R u44 Z2244 44)⟩,⟨Z3257,(R (R Z7297 u28 28) u80 80),Z3257,Z3257⟩⟩,⟨⟨Z599,(R Z4478 u107 107),Z599,Z599⟩,⟨(R u1 Z1666 1),Z5516,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2429,Z6854,Z2429,Z2429⟩,⟨Z3471,Z7496,Z3471,Z3471⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3732,(R Z7761 u28 28),(R u65 Z34 65)⟩,⟨(R u65 Z851 65),(R (R Z4820 u50 50) u114 114),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R Z1865 u108 108),(R (R (R Z5778 u50 50) u106 106) u114 114),(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨(R u117 Z2758 117),Z7006,(R u117 Z2758 117),(R u117 Z2758 117)⟩⟩,⟨⟨Z291,Z4002,Z291,Z291⟩,⟨Z1119,(R Z5022 u107 107),Z1119,Z1119⟩,⟨(R u71 Z2018 71),Z6247,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z3018,Z7140,Z3018,Z3018⟩⟩,⟨⟨Z450,(R Z4311 u90 90),Z450,Z450⟩,⟨(R Z1496 u125 125),(R (R Z5382 u90 90) u107 107),(R Z1496 u125 125),(R Z1496 u125 125)⟩,⟨(R u44 Z2260 44),Z6740,(R u44 Z2260 44),(R u44 Z2260 44)⟩,⟨Z3326,Z7337,Z3326,Z3326⟩⟩,⟨⟨Z646,(R Z4559 u106 106),Z646,Z646⟩,⟨Z1717,Z5571,Z1717,Z1717⟩,⟨Z2463,Z6885,Z2463,Z2463⟩,⟨Z3528,Z7552,Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3784,Z7800,(R u65 Z66 65)⟩,⟨(R u20 Z924 20),(R Z4868 u107 107),(R u20 Z924 20),(R u20 Z924 20)⟩,⟨(R u117 Z1911 117),(R (R Z5823 u50 50) u114 114),(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨(R u56 Z2830 56),Z7039,(R u56 Z2830 56),(R u56 Z2830 56)⟩⟩,⟨⟨(R u7 Z315 7),(R Z4059 u90 90),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u71 Z1171 71),(R (R (R Z5216 u50 50) u91 91) u114 114),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2061,(R Z6362 u28 28),Z2061,Z2061⟩,⟨Z3115,Z7183,Z3115,Z3115⟩⟩,⟨⟨(R (R Z492 u90 90) u106 106),(R (R (R Z4347 u50 50) u91 91) u114 114),(R (R Z492 u90 90) u106 106),(R (R Z492 u90 90) u106 106)⟩,⟨Z1566,(R Z5424 u91 91),Z1566,Z1566⟩,⟨Z2328,(R Z6764 u80 80),Z2328,Z2328⟩,⟨Z3382,(R Z7404 u80 80),Z3382,Z3382⟩⟩,⟨⟨Z687,(R Z4602 u107 107),Z687,Z687⟩,⟨Z1770,(R (R Z5632 u50 50) u114 114),Z1770,Z1770⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6908,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3595,Z7603,Z3595,Z3595⟩⟩⟩,⟨⟨⟨Z141,Z3858,Z141,Z141⟩,⟨Z1023,(R (R Z4937 u90 90) u91 91),Z1023,Z1023⟩,⟨Z1954,Z5998,Z1954,Z1954⟩,⟨(R (R u56 Z2899 56) u64 64),Z7063,(R (R u56 Z2899 56) u64 64),(R (R u56 Z2899 56) u64 64)⟩⟩,⟨⟨(R u71 Z332 71),(R (R Z4100 u50 50) u114 114),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u57 Z1253 57),(R (R Z5313 u90 90) u91 91),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨(R u57 Z2097 57),(R Z6550 u28 28),(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R u126 Z3205 126),(R Z7250 u28 28),(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨Z551,Z4396,Z551,Z551⟩,⟨Z1603,(R (R Z5473 u91 91) u107 107),Z1603,Z1603⟩,⟨(R u126 Z2394 126),Z6805,(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3428,(R Z7454 u80 80),Z3428,Z3428⟩⟩,⟨⟨(R u7 Z720 7),Z4670,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R Z1817 u107 107),(R Z5678 u107 107),(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨Z2647,Z6930,Z2647,Z2647⟩,⟨Z3633,(R Z7646 u28 28),Z3633,Z3633⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3644,Z7661,(R u1 Z5 1)⟩,⟨(R u71 Z745 71),(R (R Z4686 u50 50) u114 114),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1822,(R (R Z5687 u50 50) u114 114),Z1822,Z1822⟩,⟨Z2658,(R Z6937 u80 80),Z2658,Z2658⟩⟩,⟨⟨Z185,Z3864,Z185,Z185⟩,⟨(R Z1047 u53 53),(R (R (R Z4946 u50 50) u90 90) u114 114),(R Z1047 u53 53),(R Z1047 u53 53)⟩,⟨Z1963,Z6009,Z1963,Z1963⟩,⟨(R u57 Z2936 57),(R Z7074 u80 80),(R u57 Z2936 57),(R u57 Z2936 57)⟩⟩,⟨⟨(R u7 Z338 7),(R Z4196 u91 91),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R (R Z1310 u28 28) u30 30),(R (R (R (R Z5321 u50 50) u90 90) u91 91) u114 114),(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨(R u44 Z2151 44),Z6581,(R u44 Z2151 44),(R u44 Z2151 44)⟩,⟨(R u126 (R Z3210 u125 125) 126),Z7259,(R u126 (R Z3210 u125 125) 126),(R u126 (R Z3210 u125 125) 126)⟩⟩,⟨⟨(R u44 Z561 44),(R Z4431 u106 106),(R u44 Z561 44),(R u44 Z561 44)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z5482 u50 50) u91 91) u114 114),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨Z2404,Z6817,Z2404,Z2404⟩,⟨Z3446,(R Z7460 u80 80),Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3690,(R Z7747 u28 28),(R u65 Z23 65)⟩,⟨Z784,(R Z4794 u90 90),Z784,Z784⟩,⟨(R u44 Z1838 44),(R (R (R (R Z5755 u50 50) u106 106) u107 107) u114 114),(R u44 Z1838 44),(R u44 Z1838 44)⟩,⟨Z2700,Z6976,Z2700,Z2700⟩⟩,⟨⟨Z265,Z3886,Z265,Z265⟩,⟨(R (R Z1102 u24 24) u30 30),Z4991,(R (R Z1102 u24 24) u30 30),(R (R Z1102 u24 24) u30 30)⟩,⟨(R u7 Z1990 7),(R Z6130 u28 28),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u121 Z2956 121),Z7104,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z410,(R Z4271 u90 90),Z410,Z410⟩,⟨(R Z1469 u30 30),(R (R (R Z5357 u50 50) u90 90) u114 114),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨(R u44 Z2249 44),Z6713,(R u44 Z2249 44),(R u44 Z2249 44)⟩,⟨(R u126 Z3291 126),(R Z7302 u80 80),(R u126 Z3291 126),(R u126 Z3291 126)⟩⟩,⟨⟨Z625,(R Z4519 u107 107),Z625,Z625⟩,⟨(R u65 Z1689 65),Z5530,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2441,Z6863,Z2441,Z2441⟩,⟨Z3503,(R Z7524 u28 28),Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3739,Z7770,(R u1 Z39 1)⟩,⟨Z864,(R Z4840 u107 107),Z864,Z864⟩,⟨(R Z1870 u108 108),(R (R (R Z5796 u50 50) u107 107) u114 114),(R Z1870 u108 108),(R Z1870 u108 108)⟩,⟨(R (R u117 Z2769 117) u125 125),Z7020,(R (R u117 Z2769 117) u125 125),(R (R u117 Z2769 117) u125 125)⟩⟩,⟨⟨Z296,Z4020,Z296,Z296⟩,⟨(R u7 Z1143 7),(R (R Z5036 u50 50) u114 114),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2030,(R Z6294 u80 80),Z2030,Z2030⟩,⟨(R u57 Z3029 57),Z7155,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨Z460,(R (R Z4330 u91 91) u106 106),Z460,Z460⟩,⟨(R u126 Z1535 126),(R (R Z5389 u90 90) u107 107),(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨(R u44 Z2268 44),Z6746,(R u44 Z2268 44),(R u44 Z2268 44)⟩,⟨Z3351,(R Z7359 u28 28),Z3351,Z3351⟩⟩,⟨⟨Z652,(R Z4582 u106 106),Z652,Z652⟩,⟨(R Z1738 u50 50),(R (R Z5592 u50 50) u114 114),(R Z1738 u50 50),(R Z1738 u50 50)⟩,⟨(R Z2501 u108 108),(R Z6891 u28 28),(R Z2501 u108 108),(R Z2501 u108 108)⟩,⟨Z3564,Z7573,Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3823,Z7822,(R u65 Z71 65)⟩,⟨(R Z966 u84 84),(R Z4875 u107 107),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1928,(R (R Z5842 u50 50) u114 114),Z1928,Z1928⟩,⟨(R Z2851 u53 53),Z7046,(R Z2851 u53 53),(R Z2851 u53 53)⟩⟩,⟨⟨(R u71 Z320 71),Z4068,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u88 Z1222 88),(R (R Z5262 u50 50) u114 114),(R u88 Z1222 88),(R u88 Z1222 88)⟩,⟨(R Z2077 u120 120),(R Z6409 u28 28),(R Z2077 u120 120),(R Z2077 u120 120)⟩,⟨(R Z3123 u108 108),(R Z7195 u80 80),(R Z3123 u108 108),(R Z3123 u108 108)⟩⟩,⟨⟨Z518,Z4371,Z518,Z518⟩,⟨Z1578,(R Z5436 u91 91),Z1578,Z1578⟩,⟨Z2339,(R Z6780 u80 80),Z2339,Z2339⟩,⟨Z3390,(R Z7417 u80 80),Z3390,Z3390⟩⟩,⟨⟨(R Z701 u80 80),Z4623,(R Z701 u80 80),(R Z701 u80 80)⟩,⟨Z1788,(R (R Z5642 u50 50) u114 114),Z1788,Z1788⟩,⟨Z2623,Z6916,Z2623,Z2623⟩,⟨Z3611,Z7615,Z3611,Z3611⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3651,Z7677,(R u1 Z11 1)⟩,⟨(R u71 Z751 71),(R Z4736 u91 91),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u44 Z1826 44),(R (R Z5696 u50 50) u114 114),(R u44 Z1826 44),(R u44 Z1826 44)⟩,⟨Z2663,(R Z6941 u80 80),Z2663,Z2663⟩⟩,⟨⟨(R Z191 u84 84),Z3874,(R Z191 u84 84),(R Z191 u84 84)⟩,⟨Z1054,(R Z4953 u91 91),Z1054,Z1054⟩,⟨Z1969,Z6030,Z1969,Z1969⟩,⟨(R u57 Z2941 57),(R Z7085 u28 28),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u71 Z361 71),(R Z4215 u106 106),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R Z1363 u28 28),(R Z5332 u90 90),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u44 Z2196 44),Z6622,(R u44 Z2196 44),(R u44 Z2196 44)⟩,⟨(R Z3233 u64 64),Z7275,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨Z580,Z4443,Z580,Z580⟩,⟨(R u88 Z1637 88),(R Z5493 u91 91),(R u88 Z1637 88),(R u88 Z1637 88)⟩,⟨Z2415,(R Z6841 u28 28),Z2415,Z2415⟩,⟨Z3452,(R Z7474 u80 80),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3707,(R Z7752 u28 28),(R u65 Z27 65)⟩,⟨(R u1 Z823 1),(R (R Z4803 u91 91) u106 106),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1850,(R (R (R Z5762 u50 50) u106 106) u114 114),Z1850,Z1850⟩,⟨(R (R Z2716 u84 84) u114 114),(R Z6992 u28 28),(R (R Z2716 u84 84) u114 114),(R (R Z2716 u84 84) u114 114)⟩⟩,⟨⟨Z270,Z3983,Z270,Z270⟩,⟨(R u88 Z1106 88),(R (R Z5006 u50 50) u114 114),(R u88 Z1106 88),(R u88 Z1106 88)⟩,⟨(R u7 Z1996 7),Z6202,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u121 Z2963 121),(R Z7128 u28 28),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u65 Z422 65),(R (R Z4279 u90 90) u107 107),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1473,(R Z5372 u90 90),Z1473,Z1473⟩,⟨(R u44 Z2253 44),Z6726,(R u44 Z2253 44),(R u44 Z2253 44)⟩,⟨(R u126 Z3303 126),Z7314,(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨Z631,(R (R Z4531 u50 50) u114 114),Z631,Z631⟩,⟨(R u65 Z1698 65),(R (R (R Z5545 u50 50) u106 106) u114 114),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R Z2450 u107 107),Z6869,(R Z2450 u107 107),(R Z2450 u107 107)⟩,⟨Z3515,(R Z7529 u28 28),Z3515,Z3515⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3753,Z7779,(R u1 Z43 1)⟩,⟨(R (R (R Z912 u84 84) u90 90) u114 114),(R (R Z4853 u50 50) u114 114),(R (R (R Z912 u84 84) u90 90) u114 114),(R (R (R Z912 u84 84) u90 90) u114 114)⟩,⟨(R Z1894 u53 53),(R (R (R Z5802 u50 50) u107 107) u114 114),(R Z1894 u53 53),(R Z1894 u53 53)⟩,⟨(R u62 (R u56 Z2786 56) 62),Z7025,(R u62 (R u56 Z2786 56) 62),(R u62 (R u56 Z2786 56) 62)⟩⟩,⟨⟨(R u7 Z305 7),Z4030,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u7 Z1149 7),(R (R Z5045 u50 50) u114 114),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2041,(R Z6318 u80 80),Z2041,Z2041⟩,⟨(R u57 Z3034 57),Z7164,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨Z467,(R (R Z4335 u91 91) u107 107),Z467,Z467⟩,⟨(R u126 Z1546 126),(R Z5401 u90 90),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R Z2316 u46 46),(R Z6754 u28 28),(R Z2316 u46 46),(R Z2316 u46 46)⟩,⟨Z3359,Z7380,Z3359,Z3359⟩⟩,⟨⟨Z663,(R Z4591 u107 107),Z663,Z663⟩,⟨(R Z1760 u106 106),(R Z5615 u106 106),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R (R Z2505 u80 80) u108 108),Z6895,(R (R Z2505 u80 80) u108 108),(R (R Z2505 u80 80) u108 108)⟩,⟨Z3570,(R Z7591 u28 28),Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3827,Z7831,(R u7 (R u1 Z99 1) 7)⟩,⟨(R u20 Z973 20),Z4884,(R u20 Z973 20),(R u20 Z973 20)⟩,⟨Z1940,(R (R Z5862 u50 50) u114 114),Z1940,Z1940⟩,⟨(R u117 Z2865 117),Z7054,(R u117 Z2865 117),(R u117 Z2865 117)⟩⟩,⟨⟨(R u71 Z325 71),(R Z4083 u106 106),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R (R u88 Z1232 88) u120 120),(R (R (R Z5279 u50 50) u107 107) u114 114),(R (R u88 Z1232 88) u120 120),(R (R u88 Z1232 88) u120 120)⟩,⟨(R Z2081 u120 120),Z6427,(R Z2081 u120 120),(R Z2081 u120 120)⟩,⟨(R u62 Z3181 62),Z7209,(R u62 Z3181 62),(R u62 Z3181 62)⟩⟩,⟨⟨(R (R Z543 u91 91) u107 107),(R Z4383 u106 106),(R (R Z543 u91 91) u107 107),(R (R Z543 u91 91) u107 107)⟩,⟨Z1588,(R (R (R Z5448 u50 50) u91 91) u114 114),Z1588,Z1588⟩,⟨(R Z2346 u125 125),(R Z6787 u80 80),(R Z2346 u125 125),(R Z2346 u125 125)⟩,⟨Z3415,(R Z7428 u80 80),Z3415,Z3415⟩⟩,⟨⟨Z705,Z4646,Z705,Z705⟩,⟨Z1792,(R Z5665 u106 106),Z1792,Z1792⟩,⟨Z2638,(R Z6922 u28 28),Z2638,Z2638⟩,⟨Z3616,Z7622,Z3616,Z3616⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3668,(R Z7735 u28 28),(R u1 Z15 1)⟩,⟨Z772,(R (R Z4745 u50 50) u114 114),Z772,Z772⟩,⟨Z1830,(R Z5712 u106 106),Z1830,Z1830⟩,⟨(R u56 Z2671 56),Z6964,(R u56 Z2671 56),(R u56 Z2671 56)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z3878,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u117 Z1067 117),(R Z4965 u91 91),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z1974,Z6050,Z1974,Z1974⟩,⟨(R u57 Z2946 57),Z7090,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u71 Z367 71),Z4223,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R (R (R Z1441 u84 84) u90 90) u91 91),(R (R Z5343 u90 90) u107 107),(R (R (R Z1441 u84 84) u90 90) u91 91),(R (R (R Z1441 u84 84) u90 90) u91 91)⟩,⟨Z2207,Z6653,Z2207,Z2207⟩,⟨Z3254,(R Z7293 u80 80),Z3254,Z3254⟩⟩,⟨⟨(R Z596 u108 108),Z4467,(R Z596 u108 108),(R Z596 u108 108)⟩,⟨(R Z1655 u80 80),(R Z5502 u91 91),(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨Z2425,(R Z6847 u28 28),Z2425,Z2425⟩,⟨Z3458,(R Z7480 u80 80),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3726,(R Z7757 u28 28),(R u65 Z31 65)⟩,⟨(R u65 Z845 65),(R Z4812 u91 91),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1857,(R Z5773 u106 106),Z1857,Z1857⟩,⟨(R u117 Z2749 117),(R Z6999 u28 28),(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨Z288,(R Z3992 u91 91),Z288,Z288⟩,⟨(R u88 Z1115 88),(R Z5016 u106 106),(R u88 Z1115 88),(R u88 Z1115 88)⟩,⟨(R u71 Z2012 71),(R Z6234 u80 80),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u62 (R u57 Z2971 57) 62),(R Z7135 u28 28),(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4288 u90 90),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1487,(R (R Z5377 u90 90) u106 106),Z1487,Z1487⟩,⟨(R u44 Z2257 44),Z6734,(R u44 Z2257 44),(R u44 Z2257 44)⟩,⟨Z3321,Z7327,Z3321,Z3321⟩⟩,⟨⟨Z638,(R (R Z4555 u106 106) u107 107),Z638,Z638⟩,⟨(R u65 Z1704 65),Z5559,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2454,Z6876,Z2454,Z2454⟩,⟨Z3522,Z7537,Z3522,Z3522⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3759,Z7789,(R u65 Z63 65)⟩,⟨(R (R (R Z916 u84 84) u90 90) u114 114),(R Z4863 u106 106),(R (R (R Z916 u84 84) u90 90) u114 114),(R (R (R Z916 u84 84) u90 90) u114 114)⟩,⟨(R u117 Z1903 117),(R Z5816 u107 107),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u126 (R u117 Z2807 117) 126),Z7036,(R u126 (R u117 Z2807 117) 126),(R u126 (R u117 Z2807 117) 126)⟩⟩,⟨⟨(R u7 Z309 7),Z4048,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R u88 (R u71 Z1165 71) 88),(R (R (R Z5202 u50 50) u90 90) u114 114),(R u88 (R u71 Z1165 71) 88),(R u88 (R u71 Z1165 71) 88)⟩,⟨Z2052,(R Z6338 u80 80),Z2052,Z2052⟩,⟨Z3071,(R Z7173 u80 80),Z3071,Z3071⟩⟩,⟨⟨(R (R Z489 u90 90) u106 106),(R Z4343 u91 91),(R (R Z489 u90 90) u106 106),(R (R Z489 u90 90) u106 106)⟩,⟨Z1557,(R Z5418 u91 91),Z1557,Z1557⟩,⟨Z2321,Z6758,Z2321,Z2321⟩,⟨Z3376,Z7389,Z3376,Z3376⟩⟩,⟨⟨Z684,(R Z4596 u107 107),Z684,Z684⟩,⟨(R (R Z1764 u106 106) u114 114),(R (R (R Z5619 u50 50) u107 107) u114 114),(R (R Z1764 u106 106) u114 114),(R (R Z1764 u106 106) u114 114)⟩,⟨(R u57 Z2522 57),Z6900,(R u57 Z2522 57),(R u57 Z2522 57)⟩,⟨Z3591,(R Z7596 u28 28),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3833,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R (R (R u20 Z992 20) u24 24) u28 28),(R (R Z4892 u50 50) u114 114),(R (R (R u20 Z992 20) u24 24) u28 28),(R (R (R u20 Z992 20) u24 24) u28 28)⟩,⟨Z1951,Z5978,Z1951,Z1951⟩,⟨(R u56 Z2879 56),Z7060,(R u56 Z2879 56),(R u56 Z2879 56)⟩⟩,⟨⟨(R u71 Z329 71),Z4091,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u57 Z1239 57),(R (R Z5298 u50 50) u114 114),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u57 Z2089 57),Z6486,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u126 Z3202 126),Z7222,(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨Z547,(R Z4388 u107 107),Z547,Z547⟩,⟨(R Z1600 u91 91),(R (R Z5466 u91 91) u106 106),(R Z1600 u91 91),(R Z1600 u91 91)⟩,⟨(R u126 Z2384 126),Z6798,(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3424,(R (R Z7448 u28 28) u80 80),Z3424,Z3424⟩⟩,⟨⟨(R u7 Z714 7),(R (R Z4651 u50 50) u114 114),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1814,(R Z5672 u107 107),Z1814,Z1814⟩,⟨Z2644,Z6926,Z2644,Z2644⟩,⟨Z3620,Z7631,Z3620,Z3620⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3675,(R Z7741 u28 28),(R u65 Z19 65)⟩,⟨Z779,(R (R Z4778 u50 50) u114 114),Z779,Z779⟩,⟨Z1834,(R (R Z5738 u50 50) u114 114),Z1834,Z1834⟩,⟨(R u20 Z2676 20),Z6969,(R u20 Z2676 20),(R u20 Z2676 20)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z3882,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1086,Z4978,Z1086,Z1086⟩,⟨(R u7 Z1981 7),Z6082,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u121 Z2951 121),Z7098,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u1 Z392 1),Z4251,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1447,(R Z5351 u90 90),Z1447,Z1447⟩,⟨(R u44 Z2245 44),Z6677,(R u44 Z2245 44),(R u44 Z2245 44)⟩,⟨(R Z3258 u125 125),(R Z7298 u80 80),(R Z3258 u125 125),(R Z3258 u125 125)⟩⟩,⟨⟨Z609,Z4486,Z609,Z609⟩,⟨(R u1 Z1672 1),Z5519,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2430,Z6856,Z2430,Z2430⟩,⟨Z3472,Z7499,Z3472,Z3472⟩⟩⟩,⟨⟨⟨Z35,Z3733,(R Z7762 u28 28),Z35⟩,⟨(R u65 Z853 65),Z4825,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R Z1866 u108 108),(R Z5782 u106 106),(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨(R u117 Z2761 117),Z7009,(R u117 Z2761 117),(R u117 Z2761 117)⟩⟩,⟨⟨Z292,(R Z4010 u106 106),Z292,Z292⟩,⟨Z1121,(R (R (R Z5023 u50 50) u107 107) u114 114),Z1121,Z1121⟩,⟨(R u71 Z2019 71),Z6269,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u57 Z3019 57),Z7145,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨Z452,(R Z4315 u91 91),Z452,Z452⟩,⟨(R Z1497 u125 125),(R (R Z5383 u90 90) u107 107),(R Z1497 u125 125),(R Z1497 u125 125)⟩,⟨(R u44 Z2261 44),Z6741,(R u44 Z2261 44),(R u44 Z2261 44)⟩,⟨Z3328,Z7338,Z3328,Z3328⟩⟩,⟨⟨Z647,(R Z4562 u106 106),Z647,Z647⟩,⟨Z1723,(R (R Z5572 u50 50) u114 114),Z1723,Z1723⟩,⟨(R u44 Z2472 44),(R Z6886 u80 80),(R u44 Z2472 44),(R u44 Z2472 44)⟩,⟨Z3531,Z7559,Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3787,Z7801,(R u65 Z67 65)⟩,⟨(R u20 Z926 20),(R Z4869 u107 107),(R u20 Z926 20),(R u20 Z926 20)⟩,⟨(R u117 Z1914 117),(R (R Z5826 u50 50) u114 114),(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u56 Z2832 56),Z7040,(R u56 Z2832 56),(R u56 Z2832 56)⟩⟩,⟨⟨(R u7 Z316 7),(R Z4060 u90 90),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u71 Z1172 71),(R Z5225 u106 106),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2067,Z6366,Z2067,Z2067⟩,⟨(R Z3118 u108 108),(R Z7188 u80 80),(R Z3118 u108 108),(R Z3118 u108 108)⟩⟩,⟨⟨Z493,(R (R (R Z4348 u50 50) u91 91) u114 114),Z493,Z493⟩,⟨Z1569,(R (R (R Z5425 u50 50) u91 91) u114 114),Z1569,Z1569⟩,⟨Z2330,Z6773,Z2330,Z2330⟩,⟨Z3384,(R Z7405 u80 80),Z3384,Z3384⟩⟩,⟨⟨Z695,(R Z4614 u107 107),Z695,Z695⟩,⟨Z1773,Z5636,Z1773,Z1773⟩,⟨Z2613,Z6910,Z2613,Z2613⟩,⟨Z3596,Z7606,Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u20 Z158 20),Z3859,(R u20 Z158 20),(R u20 Z158 20)⟩,⟨Z1024,(R Z4939 u90 90),Z1024,Z1024⟩,⟨Z1955,Z6002,Z1955,Z1955⟩,⟨(R (R u56 (R Z2900 u24 24) 56) u64 64),(R Z7068 u80 80),(R (R u56 (R Z2900 u24 24) 56) u64 64),(R (R u56 (R Z2900 u24 24) 56) u64 64)⟩⟩,⟨⟨(R u71 Z333 71),Z4119,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u57 Z1254 57),(R (R Z5314 u90 90) u91 91),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨(R u57 Z2099 57),(R Z6558 u28 28),(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R u126 Z3206 126),(R Z7251 u28 28),(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨(R u44 Z553 44),(R (R Z4399 u50 50) u114 114),(R u44 Z553 44),(R u44 Z553 44)⟩,⟨(R Z1604 u91 91),(R (R Z5474 u91 91) u107 107),(R Z1604 u91 91),(R Z1604 u91 91)⟩,⟨(R Z2396 u106 106),(R Z6808 u28 28),(R Z2396 u106 106),(R Z2396 u106 106)⟩,⟨Z3430,(R Z7455 u80 80),Z3430,Z3430⟩⟩,⟨⟨(R u7 Z722 7),Z4671,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1818,(R Z5679 u107 107),Z1818,Z1818⟩,⟨Z2648,Z6931,Z2648,Z2648⟩,⟨Z3635,(R Z7647 u28 28),Z3635,Z3635⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3645,Z7667,(R u1 Z6 1)⟩,⟨(R u71 Z746 71),(R (R Z4687 u50 50) u114 114),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u44 Z1823 44),Z5691,(R u44 Z1823 44),(R u44 Z1823 44)⟩,⟨Z2660,(R Z6938 u80 80),Z2660,Z2660⟩⟩,⟨⟨(R Z188 u84 84),Z3866,(R Z188 u84 84),(R Z188 u84 84)⟩,⟨(R Z1049 u53 53),(R Z4947 u90 90),(R Z1049 u53 53),(R Z1049 u53 53)⟩,⟨Z1965,Z6010,Z1965,Z1965⟩,⟨(R u57 Z2937 57),(R Z7075 u80 80),(R u57 Z2937 57),(R u57 Z2937 57)⟩⟩,⟨⟨(R u7 Z339 7),Z4199,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R (R Z1311 u28 28) u30 30),(R (R Z5326 u90 90) u91 91),(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨(R Z2161 u46 46),Z6594,(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨Z3211,Z7262,Z3211,Z3211⟩⟩,⟨⟨(R u44 Z564 44),(R Z4434 u107 107),(R u44 Z564 44),(R u44 Z564 44)⟩,⟨(R (R (R (R Z1632 u24 24) u28 28) u30 30) u64 64),(R Z5486 u91 91),(R (R (R (R Z1632 u24 24) u28 28) u30 30) u64 64),(R (R (R (R Z1632 u24 24) u28 28) u30 30) u64 64)⟩,⟨Z2407,Z6823,Z2407,Z2407⟩,⟨Z3447,(R Z7461 u80 80),Z3447,Z3447⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3691,(R Z7748 u28 28),(R u65 Z24 65)⟩,⟨Z811,(R Z4798 u90 90),Z811,Z811⟩,⟨Z1845,(R (R Z5756 u106 106) u107 107),Z1845,Z1845⟩,⟨(R (R Z2713 u114 114) u120 120),Z6979,(R (R Z2713 u114 114) u120 120),(R (R Z2713 u114 114) u120 120)⟩⟩,⟨⟨Z267,Z3898,Z267,Z267⟩,⟨(R u88 Z1103 88),(R Z4992 u106 106),(R u88 Z1103 88),(R u88 Z1103 88)⟩,⟨(R u7 Z1992 7),(R Z6174 u80 80),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u121 Z2957 121),Z7105,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u65 Z415 65),(R (R Z4274 u90 90) u106 106),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R Z1470 u30 30),(R Z5358 u90 90),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R u44 Z2250 44),Z6715,(R u44 Z2250 44),(R u44 Z2250 44)⟩,⟨(R u126 Z3293 126),(R Z7304 u80 80),(R u126 Z3293 126),(R u126 Z3293 126)⟩⟩,⟨⟨Z626,Z4523,Z626,Z626⟩,⟨(R u65 Z1692 65),(R (R Z5536 u50 50) u114 114),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2443,Z6864,Z2443,Z2443⟩,⟨Z3505,(R Z7525 u28 28),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3741,Z7771,(R u1 Z40 1)⟩,⟨Z869,Z4842,Z869,Z869⟩,⟨Z1871,(R Z5797 u107 107),Z1871,Z1871⟩,⟨(R (R u117 Z2770 117) u125 125),Z7021,(R (R u117 Z2770 117) u125 125),(R (R u117 Z2770 117) u125 125)⟩⟩,⟨⟨Z297,Z4022,Z297,Z297⟩,⟨(R u7 Z1145 7),Z5037,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2031,(R Z6298 u80 80),Z2031,Z2031⟩,⟨(R u57 Z3030 57),Z7158,(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨Z461,(R (R Z4331 u91 91) u106 106),Z461,Z461⟩,⟨(R u126 Z1536 126),(R (R (R Z5391 u50 50) u90 90) u114 114),(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨Z2295,(R Z6749 u80 80),Z2295,Z2295⟩,⟨Z3352,Z7364,Z3352,Z3352⟩⟩,⟨⟨Z653,(R Z4586 u106 106),Z653,Z653⟩,⟨Z1739,(R (R Z5602 u50 50) u114 114),Z1739,Z1739⟩,⟨(R (R Z2502 u80 80) u108 108),Z6892,(R (R Z2502 u80 80) u108 108),(R (R Z2502 u80 80) u108 108)⟩,⟨Z3566,(R Z7588 u28 28),Z3566,Z3566⟩⟩⟩,⟨⟨⟨Z87,Z3824,Z7824,Z87⟩,⟨(R (R Z967 u84 84) u91 91),Z4876,(R (R Z967 u84 84) u91 91),(R (R Z967 u84 84) u91 91)⟩,⟨Z1931,Z5852,Z1931,Z1931⟩,⟨(R u117 Z2862 117),Z7047,(R u117 Z2862 117),(R u117 Z2862 117)⟩⟩,⟨⟨(R u71 Z321 71),Z4071,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u88 (R Z1229 u84 84) 88),(R Z5269 u106 106),(R u88 (R Z1229 u84 84) 88),(R u88 (R Z1229 u84 84) 88)⟩,⟨Z2078,(R Z6410 u28 28),Z2078,Z2078⟩,⟨(R u62 (R u57 Z3125 57) 62),(R Z7196 u80 80),(R u62 (R u57 Z3125 57) 62),(R u62 (R u57 Z3125 57) 62)⟩⟩,⟨⟨Z519,Z4375,Z519,Z519⟩,⟨Z1581,(R (R (R Z5437 u50 50) u91 91) u114 114),Z1581,Z1581⟩,⟨(R Z2342 u125 125),(R (R Z6783 u28 28) u80 80),(R Z2342 u125 125),(R Z2342 u125 125)⟩,⟨Z3405,(R Z7418 u80 80),Z3405,Z3405⟩⟩,⟨⟨(R Z702 u80 80),Z4624,(R Z702 u80 80),(R Z702 u80 80)⟩,⟨Z1789,Z5646,Z1789,Z1789⟩,⟨Z2630,Z6918,Z2630,Z2630⟩,⟨Z3613,Z7618,Z3613,Z3613⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3661,Z7679,(R u1 Z12 1)⟩,⟨Z762,(R Z4741 u106 106),Z762,Z762⟩,⟨(R u44 Z1827 44),(R (R Z5697 u50 50) u114 114),(R u44 Z1827 44),(R u44 Z1827 44)⟩,⟨Z2664,Z6953,Z2664,Z2664⟩⟩,⟨⟨(R Z192 u84 84),Z3875,(R Z192 u84 84),(R Z192 u84 84)⟩,⟨(R u117 Z1056 117),(R (R Z4956 u91 91) u106 106),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z1971,Z6031,Z1971,Z1971⟩,⟨(R u57 Z2942 57),Z7086,(R u57 Z2942 57),(R u57 Z2942 57)⟩⟩,⟨⟨(R u88 (R u71 Z363 71) 88),(R Z4216 u106 106),(R u88 (R u71 Z363 71) 88),(R u88 (R u71 Z363 71) 88)⟩,⟨(R Z1364 u28 28),(R (R (R Z5334 u50 50) u90 90) u114 114),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u44 Z2197 44),Z6633,(R u44 Z2197 44),(R u44 Z2197 44)⟩,⟨(R Z3234 u64 64),Z7278,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨Z586,(R (R Z4447 u50 50) u114 114),Z586,Z586⟩,⟨(R u88 Z1641 88),(R (R (R Z5494 u50 50) u91 91) u114 114),(R u88 Z1641 88),(R u88 Z1641 88)⟩,⟨Z2420,(R Z6842 u28 28),Z2420,Z2420⟩,⟨Z3454,(R Z7476 u80 80),Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3713,(R Z7753 u28 28),(R u65 Z28 65)⟩,⟨(R u1 Z828 1),(R (R Z4804 u91 91) u107 107),(R u1 Z828 1),(R u1 Z828 1)⟩,⟨Z1851,(R Z5766 u106 106),Z1851,Z1851⟩,⟨(R (R (R Z2718 u84 84) u114 114) u120 120),(R Z6994 u28 28),(R (R (R Z2718 u84 84) u114 114) u120 120),(R (R (R Z2718 u84 84) u114 114) u120 120)⟩⟩,⟨⟨Z271,(R Z3986 u90 90),Z271,Z271⟩,⟨Z1107,(R (R Z5012 u106 106) u107 107),Z1107,Z1107⟩,⟨(R u7 Z1997 7),Z6206,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R (R u121 Z2964 121) u125 125),(R Z7131 u28 28),(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z4280 u90 90) u107 107),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1475,(R (R (R Z5373 u90 90) u106 106) u107 107),Z1475,Z1475⟩,⟨(R u44 Z2254 44),Z6731,(R u44 Z2254 44),(R u44 Z2254 44)⟩,⟨(R u126 Z3306 126),(R Z7322 u28 28),(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨Z632,(R (R Z4532 u50 50) u114 114),Z632,Z632⟩,⟨(R u65 Z1700 65),(R Z5546 u106 106),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2451,Z6871,Z2451,Z2451⟩,⟨Z3517,(R Z7530 u28 28),Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3754,Z7782,(R u1 Z44 1)⟩,⟨(R (R Z913 u84 84) u114 114),(R (R Z4859 u106 106) u107 107),(R (R Z913 u84 84) u114 114),(R (R Z913 u84 84) u114 114)⟩,⟨(R Z1897 u53 53),(R (R (R Z5805 u50 50) u107 107) u114 114),(R Z1897 u53 53),(R Z1897 u53 53)⟩,⟨(R u62 (R u56 Z2787 56) 62),Z7026,(R u62 (R u56 Z2787 56) 62),(R u62 (R u56 Z2787 56) 62)⟩⟩,⟨⟨(R u7 Z306 7),Z4042,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u88 (R u71 Z1158 71) 88),(R (R Z5046 u50 50) u114 114),(R u88 (R u71 Z1158 71) 88),(R u88 (R u71 Z1158 71) 88)⟩,⟨(R u56 Z2042 56),(R Z6322 u80 80),(R u56 Z2042 56),(R u56 Z2042 56)⟩,⟨(R u121 Z3045 121),Z7165,(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨Z477,(R (R Z4336 u91 91) u107 107),Z477,Z477⟩,⟨(R Z1547 u90 90),(R (R (R Z5403 u50 50) u90 90) u114 114),(R Z1547 u90 90),(R Z1547 u90 90)⟩,⟨(R Z2318 u46 46),Z6755,(R Z2318 u46 46),(R Z2318 u46 46)⟩,⟨Z3372,Z7383,Z3372,Z3372⟩⟩,⟨⟨(R (R Z676 u30 30) u46 46),(R Z4592 u107 107),(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨(R Z1761 u114 114),(R Z5616 u106 106),(R Z1761 u114 114),(R Z1761 u114 114)⟩,⟨(R (R Z2506 u80 80) u108 108),Z6896,(R (R Z2506 u80 80) u108 108),(R (R Z2506 u80 80) u108 108)⟩,⟨Z3572,(R Z7592 u28 28),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3829,Z7834,(R u7 (R u1 Z100 1) 7)⟩,⟨(R u20 Z974 20),Z4887,(R u20 Z974 20),(R u20 Z974 20)⟩,⟨(R Z1945 u46 46),Z5962,(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨(R u117 Z2866 117),Z7055,(R u117 Z2866 117),(R u117 Z2866 117)⟩⟩,⟨⟨(R u71 Z326 71),(R Z4084 u106 106),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R (R u88 (R Z1233 u84 84) 88) u120 120),(R Z5280 u107 107),(R (R u88 (R Z1233 u84 84) 88) u120 120),(R (R u88 (R Z1233 u84 84) 88) u120 120)⟩,⟨(R Z2082 u120 120),Z6431,(R Z2082 u120 120),(R Z2082 u120 120)⟩,⟨(R (R u62 (R (R Z3194 u30 30) u46 46) 62) u64 64),(R Z7217 u28 28),(R (R u62 (R (R Z3194 u30 30) u46 46) 62) u64 64),(R (R u62 (R (R Z3194 u30 30) u46 46) 62) u64 64)⟩⟩,⟨⟨(R (R Z544 u91 91) u107 107),(R Z4384 u106 106),(R (R Z544 u91 91) u107 107),(R (R Z544 u91 91) u107 107)⟩,⟨Z1589,(R (R (R Z5458 u50 50) u91 91) u114 114),Z1589,Z1589⟩,⟨(R Z2347 u125 125),(R Z6788 u80 80),(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3417,(R (R Z7444 u28 28) u80 80),Z3417,Z3417⟩⟩,⟨⟨(R u7 Z707 7),Z4647,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1794,(R (R (R Z5666 u50 50) u106 106) u114 114),Z1794,Z1794⟩,⟨Z2640,Z6923,Z2640,Z2640⟩,⟨Z3617,Z7624,Z3617,Z3617⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3670,(R Z7736 u28 28),(R u1 Z16 1)⟩,⟨Z773,Z4746,Z773,Z773⟩,⟨Z1831,(R (R (R Z5719 u50 50) u107 107) u114 114),Z1831,Z1831⟩,⟨(R u56 Z2672 56),Z6965,(R u56 Z2672 56),(R u56 Z2672 56)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z3879,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1070,Z4966,Z1070,Z1070⟩,⟨Z1975,Z6054,Z1975,Z1975⟩,⟨(R u57 Z2947 57),Z7092,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u88 (R u71 Z370 71) 88),Z4228,(R u88 (R u71 Z370 71) 88),(R u88 (R u71 Z370 71) 88)⟩,⟨(R (R (R Z1442 u84 84) u90 90) u91 91),(R Z5344 u90 90),(R (R (R Z1442 u84 84) u90 90) u91 91),(R (R (R Z1442 u84 84) u90 90) u91 91)⟩,⟨Z2215,Z6654,Z2215,Z2215⟩,⟨Z3255,(R Z7294 u80 80),Z3255,Z3255⟩⟩,⟨⟨(R (R Z597 u80 80) u108 108),(R Z4473 u106 106),(R (R Z597 u80 80) u108 108),(R (R Z597 u80 80) u108 108)⟩,⟨Z1659,Z5514,Z1659,Z1659⟩,⟨Z2426,Z6850,Z2426,Z2426⟩,⟨Z3469,(R Z7491 u28 28),Z3469,Z3469⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3727,(R Z7758 u28 28),(R u65 Z32 65)⟩,⟨(R u65 Z847 65),Z4813,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1860,(R (R (R Z5774 u50 50) u106 106) u114 114),Z1860,Z1860⟩,⟨(R u117 Z2755 117),Z7002,(R u117 Z2755 117),(R u117 Z2755 117)⟩⟩,⟨⟨Z289,Z3995,Z289,Z289⟩,⟨(R u88 Z1116 88),(R Z5019 u106 106),(R u88 Z1116 88),(R u88 Z1116 88)⟩,⟨(R u71 Z2013 71),Z6238,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u62 (R u57 Z2972 57) 62),(R Z7136 u28 28),(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩⟩,⟨⟨(R u65 Z431 65),(R (R (R Z4291 u50 50) u90 90) u114 114),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1490,(R (R Z5380 u90 90) u106 106),Z1490,Z1490⟩,⟨(R u44 Z2258 44),Z6735,(R u44 Z2258 44),(R u44 Z2258 44)⟩,⟨Z3323,Z7330,Z3323,Z3323⟩⟩,⟨⟨Z641,(R (R Z4556 u106 106) u107 107),Z641,Z641⟩,⟨Z1712,(R (R Z5560 u50 50) u114 114),Z1712,Z1712⟩,⟨(R u44 Z2459 44),Z6883,(R u44 Z2459 44),(R u44 Z2459 44)⟩,⟨Z3524,Z7541,Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3762,Z7794,(R u65 Z64 65)⟩,⟨Z917,(R Z4866 u106 106),Z917,Z917⟩,⟨(R u117 Z1905 117),(R (R Z5817 u50 50) u114 114),(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u126 Z2818 126),Z7037,(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨(R u7 Z312 7),Z4056,(R u7 Z312 7),(R u7 Z312 7)⟩,⟨(R u71 Z1167 71),(R (R Z5212 u91 91) u106 106),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2057,(R Z6342 u80 80),Z2057,Z2057⟩,⟨(R (R Z3093 u28 28) u64 64),Z7181,(R (R Z3093 u28 28) u64 64),(R (R Z3093 u28 28) u64 64)⟩⟩,⟨⟨(R (R Z490 u90 90) u106 106),(R Z4344 u91 91),(R (R Z490 u90 90) u106 106),(R (R Z490 u90 90) u106 106)⟩,⟨Z1558,(R (R Z5421 u91 91) u106 106),Z1558,Z1558⟩,⟨Z2323,Z6759,Z2323,Z2323⟩,⟨Z3378,(R Z7398 u80 80),Z3378,Z3378⟩⟩,⟨⟨Z685,(R (R (R Z4598 u50 50) u107 107) u114 114),Z685,Z685⟩,⟨Z1765,(R (R Z5626 u50 50) u114 114),Z1765,Z1765⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6901,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3593,Z7599,Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3837,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R (R (R u20 Z995 20) u24 24) u28 28),(R (R Z4893 u50 50) u114 114),(R (R (R u20 Z995 20) u24 24) u28 28),(R (R (R u20 Z995 20) u24 24) u28 28)⟩,⟨Z1952,(R Z5990 u28 28),Z1952,Z1952⟩,⟨(R u56 Z2881 56),Z7061,(R u56 Z2881 56),(R u56 Z2881 56)⟩⟩,⟨⟨(R u71 Z330 71),Z4095,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u57 Z1242 57),(R (R Z5301 u50 50) u114 114),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u57 Z2091 57),(R Z6534 u28 28),(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R u126 Z3203 126),Z7232,(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨Z548,Z4391,Z548,Z548⟩,⟨(R Z1601 u91 91),(R (R (R (R Z5467 u50 50) u91 91) u106 106) u114 114),(R Z1601 u91 91),(R Z1601 u91 91)⟩,⟨(R u126 Z2388 126),Z6800,(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3425,(R (R Z7450 u28 28) u80 80),Z3425,Z3425⟩⟩,⟨⟨(R u7 Z716 7),(R (R Z4652 u50 50) u114 114),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R Z1815 u107 107),(R Z5673 u107 107),(R Z1815 u107 107),(R Z1815 u107 107)⟩,⟨Z2645,Z6927,Z2645,Z2645⟩,⟨Z3627,Z7632,Z3627,Z3627⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3677,(R Z7742 u28 28),(R u65 Z20 65)⟩,⟨Z780,Z4779,Z780,Z780⟩,⟨(R u44 Z1835 44),(R (R Z5741 u50 50) u114 114),(R u44 Z1835 44),(R u44 Z1835 44)⟩,⟨(R u56 Z2683 56),Z6970,(R u56 Z2683 56),(R u56 Z2683 56)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z3883,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R (R Z1097 u24 24) u30 30),Z4983,(R (R Z1097 u24 24) u30 30),(R (R Z1097 u24 24) u30 30)⟩,⟨(R u7 Z1984 7),Z6094,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u121 Z2952 121),Z7099,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z4255 u90 90) u91 91),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1459,(R (R Z5353 u90 90) u106 106),Z1459,Z1459⟩,⟨(R u44 Z2246 44),Z6682,(R u44 Z2246 44),(R u44 Z2246 44)⟩,⟨(R Z3259 u125 125),(R Z7299 u80 80),(R Z3259 u125 125),(R Z3259 u125 125)⟩⟩,⟨⟨Z620,Z4487,Z620,Z620⟩,⟨(R u1 Z1674 1),(R Z5522 u106 106),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨Z2431,Z6858,Z2431,Z2431⟩,⟨Z3475,Z7500,Z3475,Z3475⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3735,(R Z7766 u28 28),(R u1 Z36 1)⟩,⟨(R u65 Z854 65),Z4831,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1867,(R Z5788 u106 106),Z1867,Z1867⟩,⟨(R u117 Z2764 117),Z7016,(R u117 Z2764 117),(R u117 Z2764 117)⟩⟩,⟨⟨Z293,(R Z4012 u106 106),Z293,Z293⟩,⟨Z1127,(R Z5024 u107 107),Z1127,Z1127⟩,⟨(R u71 Z2021 71),Z6271,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u57 Z3020 57),Z7146,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z453,(R Z4316 u91 91),Z453,Z453⟩,⟨(R Z1498 u125 125),(R (R (R (R Z5384 u50 50) u90 90) u107 107) u114 114),(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨(R u44 Z2264 44),Z6742,(R u44 Z2264 44),(R u44 Z2264 44)⟩,⟨Z3333,Z7340,Z3333,Z3333⟩⟩,⟨⟨Z649,(R Z4563 u106 106),Z649,Z649⟩,⟨Z1734,(R (R Z5575 u50 50) u114 114),Z1734,Z1734⟩,⟨(R (R Z2478 u46 46) u64 64),Z6887,(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩,⟨Z3533,Z7566,Z3533,Z3533⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3789,Z7810,(R u65 Z68 65)⟩,⟨Z943,(R (R (R Z4870 u50 50) u107 107) u114 114),Z943,Z943⟩,⟨Z1919,(R (R Z5827 u50 50) u114 114),Z1919,Z1919⟩,⟨(R u56 Z2833 56),Z7041,(R u56 Z2833 56),(R u56 Z2833 56)⟩⟩,⟨⟨(R u7 Z317 7),(R Z4063 u91 91),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u71 Z1174 71),(R (R Z5229 u50 50) u114 114),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2069,Z6382,Z2069,Z2069⟩,⟨Z3119,(R Z7189 u80 80),Z3119,Z3119⟩⟩,⟨⟨Z503,(R Z4364 u91 91),Z503,Z503⟩,⟨Z1571,(R Z5426 u91 91),Z1571,Z1571⟩,⟨Z2332,Z6774,Z2332,Z2332⟩,⟨Z3385,(R Z7409 u80 80),Z3385,Z3385⟩⟩,⟨⟨Z696,(R Z4618 u107 107),Z696,Z696⟩,⟨Z1777,Z5637,Z1777,Z1777⟩,⟨Z2617,Z6911,Z2617,Z2617⟩,⟨Z3606,Z7607,Z3606,Z3606⟩⟩⟩,⟨⟨⟨(R u20 Z161 20),Z3860,(R u20 Z161 20),(R u20 Z161 20)⟩,⟨Z1025,(R Z4940 u90 90),Z1025,Z1025⟩,⟨Z1957,Z6005,Z1957,Z1957⟩,⟨(R (R u56 (R Z2902 u24 24) 56) u64 64),(R Z7069 u80 80),(R (R u56 (R Z2902 u24 24) 56) u64 64),(R (R u56 (R Z2902 u24 24) 56) u64 64)⟩⟩,⟨⟨Z334,Z4120,Z334,Z334⟩,⟨(R u121 Z1279 121),(R (R Z5316 u90 90) u91 91),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u121 Z2126 121),(R Z6562 u28 28),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u126 Z3207 126),(R Z7252 u28 28),(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R u44 Z555 44),(R (R Z4400 u50 50) u114 114),(R u44 Z555 44),(R u44 Z555 44)⟩,⟨(R Z1605 u91 91),(R (R (R (R Z5475 u50 50) u91 91) u107 107) u114 114),(R Z1605 u91 91),(R Z1605 u91 91)⟩,⟨Z2401,Z6811,Z2401,Z2401⟩,⟨Z3441,(R Z7456 u80 80),Z3441,Z3441⟩⟩,⟨⟨(R u7 Z723 7),Z4672,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1819,Z5680,Z1819,Z1819⟩,⟨Z2649,(R Z6932 u80 80),Z2649,Z2649⟩,⟨Z3637,(R Z7649 u28 28),Z3637,Z3637⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35366 ok35366)
