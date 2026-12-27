import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1_H1_R1_H1_R1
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
private def s26489 : Store4 := (node (node (node (node (node (node (lf 548869) (lf 9060401236) (lf 548869) (lf 548869)) (node (lf 57727112224777) (lf 8486403096093294919738) (lf 57727112224777) (lf 57727112224777)) (node (lf 14027448523) (lf 1130507970007253012) (lf 14027448523) (lf 14027448523)) (node (lf 1153058410315284712) (lf 936849887629803542) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 1155211) (lf 918820091528314908) (lf 1155211) (lf 1155211)) (node (lf 1466531) (lf 1117002666804412488) (lf 1466531) (lf 1466531)) (node (lf 12765696389844703002650) (lf 138000521805862) (lf 12765696389844703002650) (lf 12765696389844703002650)) (lf 3440925)) (node (node (lf 3557007381) (lf 136347495596072) (lf 3557007381) (lf 3557007381)) (node (lf 1153027620231151800) (lf 125352782102612) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 128108474179749) (lf 828743704423596040) (lf 128108474179749) (lf 128108474179749)) (lf 3318163)) (node (node (lf 6375612447) (lf 8486484153190006341676) (lf 6375612447) (lf 6375612447)) (node (lf 4899512329) (lf 138000118751274) (lf 4899512329) (lf 4899512329)) (node (lf 15906676941) (lf 6124985642184786214924) (lf 15906676941) (lf 15906676941)) (lf 9328836648))) (node (node (node (lf 1597579) (lf 119853881704455) (lf 1597579) (lf 1597579)) (node (lf 837764100167843978) (lf 9150566947541339553850) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 123709085556937) (lf 138001058545686) (lf 123709085556937) (lf 123709085556937)) (node (lf 2056413) (lf 12349472800) (lf 2056413) (lf 2056413))) (node (node (lf 6346382602072256233604) (lf 9150566931048665137180) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 1107989974287270054) (lf 109959619362888) (lf 1107989974287270054) (lf 1107989974287270054)) (node (lf 14832738461) (lf 1130531061228175402) (lf 14832738461) (lf 14832738461)) (lf 3375405)) (node (node (lf 188437) (lf 123152416636968) (lf 188437) (lf 188437)) (node (lf 14161600707) (lf 125351439925334) (lf 14161600707) (lf 14161600707)) (node (lf 128108608413863) (lf 6272586614173472079880) (lf 128108608413863) (lf 128108608413863)) (lf 3457393)) (node (node (lf 6509830173) (lf 981890277923356724) (lf 6509830173) (lf 6509830173)) (node (lf 1044949476249747592) (lf 1130496974085505032) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 958563) (lf 792723703766220812) (lf 958563) (lf 958563)) (lf 1026915282369413164))) (node (node (node (lf 10000375941) (lf 125353386295396) (lf 10000375941) (lf 10000375941)) (node (lf 103915460010125) (lf 900825487046672448) (lf 103915460010125) (lf 103915460010125)) (node (lf 12544308434414017740820) (lf 1130512368456482842) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 14093884496544902398014) (lf 1044936279626416164) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 1302663) (lf 94566456066088) (lf 1302663) (lf 1302663)) (node (lf 9224227824150620029082) (lf 981896877409255500) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1843297) (lf 138003608961118) (lf 1843297) (lf 1843297)) (lf 3277119)) (node (node (lf 85232590957989897410068490) (lf 94563771777068) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 918844288368394372) (lf 9150612001129799385178) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 7047258153) (lf 792724803009429512) (lf 7047258153) (lf 7047258153)) (lf 3441021)) (node (node (lf 12013854883) (lf 119852807913524) (lf 12013854883) (lf 12013854883)) (node (lf 981897982089117834) (lf 666609718919331852) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 2007251) (lf 738671705165398036) (lf 2007251) (lf 2007251)) (lf 136348502523956))) (node (node (node (lf 2751537157) (lf 1116978477548240924) (lf 2751537157) (lf 2751537157)) (node (lf 11879702695) (lf 9150566950839874437184) (lf 11879702695) (lf 11879702695)) (node (lf 991319) (lf 138002668584992) (lf 991319) (lf 991319)) (node (lf 3178765) (lf 891820490170613828) (lf 3178765) (lf 3178765))) (node (node (lf 14026940557) (lf 1026926274868150312) (lf 14026940557) (lf 14026940557)) (node (lf 11732696719620923834398) (lf 7114244180) (lf 11732696719620923834398) (lf 11732696719620923834398)) (node (lf 7181492323) (lf 1130525565817438282) (lf 7181492323) (lf 7181492323)) (lf 3195211)) (node (node (lf 18143888187405) (lf 900814491930394668) (lf 18143888187405) (lf 18143888187405)) (node (lf 1035941177416278150) (lf 1035953265735155812) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 59930564976683) (lf 936849886690279432) (lf 59930564976683) (lf 59930564976683)) (lf 85771235803164)) (node (node (lf 125355869642914) (lf 119855223881780) (lf 125355869642914) (lf 125355869642914)) (node (lf 8117504253868195217548) (lf 1130485979774369812) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 958517) (lf 909828289731313684) (lf 958517) (lf 958517)) (lf 1116994971229945914)))) (node (node (node (node (lf 77978150488493595035746308) (lf 136348502523988) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 58826892337187) (lf 9150503897146556252218) (lf 58826892337187) (lf 58826892337187)) (node (lf 14966972619) (lf 1130525562193559572) (lf 14966972619) (lf 14966972619)) (node (lf 1153058410180968632) (lf 738675003700281370) (lf 1153058410180968632) (lf 1153058410180968632))) (node (node (lf 1155085) (lf 1026906483659014172) (lf 1155085) (lf 1155085)) (node (lf 1387172460461703204) (lf 1117002666804428872) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 122610245066907) (lf 1130512369261789222) (lf 122610245066907) (lf 122610245066907)) (lf 3178789)) (node (node (lf 46732801122309) (lf 125351037157416) (lf 46732801122309) (lf 46732801122309)) (node (lf 4765294659) (lf 136347495776340) (lf 4765294659) (lf 4765294659)) (node (lf 9003074083391570215076) (lf 5682272789415183171592) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3457381)) (node (node (lf 4228112407) (lf 8486511174787770613804) (lf 4228112407) (lf 4228112407)) (node (lf 114912455614661) (lf 138003608412254) (lf 114912455614661) (lf 114912455614661)) (node (lf 876647) (lf 7010429357724455305228) (lf 876647) (lf 876647)) (lf 126453166161960))) (node (node (node (lf 7158066364012550996100) (lf 119856096591962) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1351139264859291684) (lf 1026922976736215098) (lf 1351139264859291684) (lf 1351139264859291684)) (node (lf 1008921229322191048) (lf 1130514567211335702) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 2105565) (lf 122058139484192) (lf 2105565) (lf 2105565))) (node (node (lf 7527046286980775231620) (lf 9150611967044938924060) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 1107989973884518550) (lf 1008918473160163404) (lf 1107989973884518550) (lf 1107989973884518550)) (node (lf 69825498701911) (lf 138001864065092) (lf 69825498701911) (lf 69825498701911)) (lf 3522861)) (node (node (lf 2214764553) (lf 1117018059967332392) (lf 2214764553) (lf 2214764553)) (node (lf 1613893) (lf 1117019159478976598) (lf 1613893) (lf 1613893)) (node (lf 1044962122311188646) (lf 101164196823048) (lf 1044962122311188646) (lf 1044962122311188646)) (lf 3252619)) (node (node (lf 87046201075363972919820304) (lf 109956934729780) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 58829979607107) (lf 138001058430984) (lf 58829979607107) (lf 58829979607107)) (node (lf 974931) (lf 101166882062348) (lf 974931) (lf 974931)) (lf 102263909990452))) (node (node (node (lf 13221666949) (lf 126452897923174) (lf 13221666949) (lf 13221666949)) (node (lf 8707655931444491223180) (lf 1035933474257272896) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 52232641470535) (lf 134701180551200) (lf 52232641470535) (lf 52232641470535)) (node (lf 141303889002688) (lf 1044931881714122790) (lf 141303889002688) (lf 141303889002688))) (node (node (lf 1695903) (lf 119852807651368) (lf 1695903) (lf 1695903)) (node (lf 12953559227) (lf 1008918475173527628) (lf 12953559227) (lf 12953559227)) (node (lf 6510223393) (lf 1130517868430622782) (lf 6510223393) (lf 6510223393)) (lf 3408193)) (node (node (lf 120409073885339) (lf 1116987273641361452) (lf 120409073885339) (lf 120409073885339)) (node (lf 1026932878649892996) (lf 1117012562409242714) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 8121032745) (lf 7305676339897124077576) (lf 8121032745) (lf 8121032745)) (lf 3359103)) (node (node (lf 8338730055520019054755) (lf 7114227764) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 44535388921869) (lf 137998104789004) (lf 44535388921869) (lf 44535388921869)) (node (lf 2023635) (lf 101165002129428) (lf 2023635) (lf 2023635)) (lf 864793392365174842))) (node (node (node (lf 4899282953) (lf 1026906483658752028) (lf 4899282953) (lf 4899282953)) (node (lf 12819226791) (lf 1008911878103760960) (lf 12819226791) (lf 12819226791)) (node (lf 8120868937) (lf 134705744511008) (lf 8120868937) (lf 8120868937)) (node (lf 3211535) (lf 891817192172601406) (lf 3211535) (lf 3211535))) (node (node (lf 1204243) (lf 1026930672914726952) (lf 1204243) (lf 1204243)) (node (lf 12953575583) (lf 1026940568519524436) (lf 12953575583) (lf 12953575583)) (node (lf 15369789635) (lf 5534653800828964536328) (lf 15369789635) (lf 15369789635)) (lf 3490125)) (node (node (lf 86322065875085) (lf 9150503889449974857772) (lf 86322065875085) (lf 86322065875085)) (node (lf 4899528773) (lf 125352782151780) (lf 4899528773) (lf 4899528773)) (node (lf 109412288167125515646877738) (lf 8191237149027105013768) (lf 109412288167125515646877738) (lf 109412288167125515646877738)) (lf 1116978477548142599)) (node (node (lf 125355869642884) (lf 1117015860944044084) (lf 125355869642884) (lf 125355869642884)) (node (lf 8707854109071898083468) (lf 134700106776596) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 8523817079) (lf 7305793440084505690132) (lf 8523817079) (lf 8523817079)) (lf 105562176667712)))) (node (node (node (node (lf 1335429) (lf 123151745466379) (lf 1335429) (lf 1335429)) (node (lf 90068884532267570048622602) (lf 1035930175722389562) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 53331750395977) (lf 134700240994326) (lf 53331750395977) (lf 53331750395977)) (node (lf 1007707) (lf 6272640667264605274138) (lf 1007707) (lf 1007707))) (node (node (lf 81000834017446539126980612) (lf 85770363371548) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 12416606375) (lf 981894678385999944) (lf 12416606375) (lf 12416606375)) (node (lf 9224371956933029609626) (lf 138000521838634) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 3260711)) (node (node (lf 85771907383428) (lf 8456421416) (lf 85771907383428) (lf 85771907383428)) (node (lf 6644359235) (lf 1026940568519524438) (lf 6644359235) (lf 6644359235)) (node (lf 7047274535) (lf 7231799291609604079624) (lf 7047274535) (lf 7047274535)) (lf 3441003)) (node (node (lf 12819095707) (lf 1026915280154820652) (lf 12819095707) (lf 12819095707)) (node (lf 114912455614601) (lf 1103464381204840456) (lf 114912455614601) (lf 114912455614601)) (node (lf 1040431) (lf 7674512144379207122956) (lf 1040431) (lf 1040431)) (lf 9060728872))) (node (node (node (lf 4630585349) (lf 123154362876000) (lf 4630585349) (lf 4630585349)) (node (lf 97318390292645) (lf 1035930177333149754) (lf 97318390292645) (lf 97318390292645)) (node (lf 1008921229187940496) (lf 137999044313114) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 2007229) (lf 828753601907441700) (lf 2007229) (lf 2007229))) (node (node (lf 1187979) (lf 1116978477548781596) (lf 1187979) (lf 1187979)) (node (lf 34638576115755) (lf 1117004865827668044) (lf 34638576115755) (lf 34638576115755)) (node (lf 105785658223678075989245982) (lf 138003608895582) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (lf 3506485)) (node (node (lf 1269787) (lf 126452293746728) (lf 1269787) (lf 1269787)) (node (lf 55531042086981) (lf 136347898544214) (lf 55531042086981) (lf 55531042086981)) (node (lf 1908841) (lf 1044909887320227848) (lf 1908841) (lf 1908841)) (lf 3449251)) (node (node (lf 2886000675) (lf 112155823800372) (lf 2886000675) (lf 2886000675)) (node (lf 99740291233317385788735498) (lf 1103490769484300296) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 1007667) (lf 792716007721582612) (lf 1007667) (lf 1007667)) (lf 9328820276))) (node (node (node (lf 188423) (lf 136348770959466) (lf 188423) (lf 188423)) (node (lf 1433647) (lf 981890277923536960) (lf 1433647) (lf 1433647)) (node (lf 5839167561) (lf 16443113504) (lf 5839167561) (lf 5839167561)) (node (lf 3293443) (lf 909823893161197610) (lf 3293443) (lf 3293443))) (node (node (lf 1140957193) (lf 136347495333928) (lf 1140957193) (lf 1140957193)) (node (lf 12953559197) (lf 9150621000632472748108) (lf 12953559197) (lf 12953559197)) (node (lf 123709958095056) (lf 1130512371275055172) (lf 123709958095056) (lf 123709958095056)) (lf 3547567)) (node (node (lf 8043492070650799079562) (lf 7527136367765052981292) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 98531217785703672605851654) (lf 1026943867457142880) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 136904835915977) (lf 882802293115224072) (lf 136904835915977) (lf 136904835915977)) (lf 3539327)) (node (node (lf 55528357437477) (lf 123151745466420) (lf 55528357437477) (lf 55528357437477)) (node (lf 114912724082885) (lf 138000521592844) (lf 114912724082885) (lf 114912724082885)) (node (lf 2056371) (lf 792723704303091732) (lf 2056371) (lf 2056371)) (lf 102263910219834))) (node (node (node (lf 900799099506311300) (lf 7527109337371195686940) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 105564995961004) (lf 8486421118188385828936) (lf 105564995961004) (lf 105564995961004)) (node (lf 794697) (lf 134702523777060) (lf 794697) (lf 794697)) (node (lf 3326223) (lf 999913478834339920) (lf 3326223) (lf 3326223))) (node (node (lf 10134659219) (lf 1117004865827602472) (lf 10134659219) (lf 10134659219)) (node (lf 1581121) (lf 119855223881812) (lf 1581121) (lf 1581121)) (node (lf 1876069) (lf 792710509358055432) (lf 1876069) (lf 1876069)) (lf 3342673)) (node (node (lf 990895282651873428) (lf 94565114216492) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 57729796874311) (lf 1117019159881777254) (lf 57729796874311) (lf 57729796874311)) (node (lf 7315742797) (lf 8191246156226359771144) (lf 7315742797) (lf 7315742797)) (lf 94567328481320)) (node (node (lf 10847144904496058220550) (lf 125352782102580) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 6376005711) (lf 1130493676355878932) (lf 6376005711) (lf 6376005711)) (node (lf 8523800663) (lf 999881586956828694) (lf 8523800663) (lf 8523800663)) (lf 1116998270033264704)))) (node (node (node (node (lf 1335431) (lf 9060565078) (lf 1335431) (lf 1335431)) (node (lf 102816082649251) (lf 1116994970223034426) (lf 102816082649251) (lf 102816082649251)) (node (lf 101553310987325458780586000) (lf 1130494776001740822) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 1007725) (lf 765703198936973344) (lf 1007725) (lf 1007725))) (node (node (lf 95118293049477) (lf 85770363387932) (lf 95118293049477) (lf 95118293049477)) (node (lf 12013854871) (lf 9150611991234194735176) (lf 12013854871) (lf 12013854871)) (node (lf 14832853197) (lf 1130512369530224682) (lf 14832853197) (lf 14832853197)) (lf 3457321)) (node (node (lf 10671546515) (lf 119853881704488) (lf 10671546515) (lf 10671546515)) (node (lf 13624713411) (lf 1026943867054456918) (lf 13624713411) (lf 13624713411)) (node (lf 6912794663) (lf 8191029983444245594120) (lf 6912794663) (lf 6912794663)) (lf 3285391)) (node (node (lf 14966841503) (lf 1035922480751755308) (lf 14966841503) (lf 14966841503)) (node (lf 128107132035209) (lf 137997836353544) (lf 128107132035209) (lf 128107132035209)) (node (lf 13503584173789402480686) (lf 6272586616372495335436) (lf 13503584173789402480686) (lf 13503584173789402480686)) (lf 837764098019508268))) (node (node (node (lf 9463472261) (lf 123154631475296) (lf 9463472261) (lf 9463472261)) (node (lf 103915728511141) (lf 900825484228100160) (lf 103915728511141) (lf 103915728511141)) (node (lf 14698569923) (lf 138000521707546) (lf 14698569923) (lf 14698569923)) (node (lf 9445858999802391134396) (lf 891809494249029668) (lf 9445858999802391134396) (lf 9445858999802391134396))) (node (node (lf 1695889) (lf 94563637493800) (lf 1695889) (lf 1695889)) (node (lf 11585104751532957909018) (lf 112157300277324) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 123160269373598) (lf 138001998348358) (lf 123160269373598) (lf 123160269373598)) (lf 3440955)) (node (node (lf 50031738740763) (lf 864785690750517292) (lf 50031738740763) (lf 50031738740763)) (node (lf 125907840344261) (lf 9150593986731289870426) (lf 125907840344261) (lf 125907840344261)) (node (lf 7047274569) (lf 828752500516749320) (lf 7047274569) (lf 7047274569)) (lf 3219847)) (node (node (lf 11476967587) (lf 112157300195380) (lf 11476967587) (lf 11476967587)) (node (lf 8043708269824413548682) (lf 1130525561388253192) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 111830139851395718072385586) (lf 693635708623208468) (lf 111830139851395718072385586) (lf 111830139851395718072385586)) (lf 123154631229492))) (node (node (node (lf 1237127) (lf 85765396955164) (lf 1237127) (lf 1237127)) (node (lf 4228243495) (lf 8265123235300205346880) (lf 4228243495) (lf 4228243495)) (node (lf 8120967255) (lf 138001460477984) (lf 8120967255) (lf 8120967255)) (node (lf 3482023) (lf 114361558761552) (lf 3482023) (lf 3482023))) (node (node (lf 5435957257) (lf 102261695397928) (lf 5435957257) (lf 5435957257)) (node (lf 35738356244511) (lf 119852807929940) (lf 35738356244511) (lf 35738356244511)) (node (lf 140752589652176) (lf 1130517868967493702) (lf 140752589652176) (lf 140752589652176)) (lf 3227975)) (node (node (lf 1286173) (lf 7527172396562072010796) (lf 1286173) (lf 1286173)) (node (lf 127007486189767) (lf 1035951068054077536) (lf 127007486189767) (lf 127007486189767)) (node (lf 136355080093896) (lf 999895883427069960) (lf 136355080093896) (lf 136355080093896)) (lf 837755301926486044)) (node (node (lf 88253503491431971867082756) (lf 1026940568519524404) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 130306155323589) (lf 1130514566540247052) (lf 130306155323589) (lf 130306155323589)) (node (lf 9224480056518695862450) (lf 101166882127892) (lf 9224480056518695862450) (lf 9224480056518695862450)) (lf 1026922978950807610))) (node (node (node (lf 106507) (lf 9150449837458353291292) (lf 106507) (lf 106507)) (node (lf 105564995944592) (lf 109956934828104) (lf 105564995944592) (lf 105564995944592)) (node (lf 52232909905947) (lf 1130517866685792292) (lf 52232909905947) (lf 52232909905947)) (node (lf 3277083) (lf 8191291226307494019142) (lf 3277083) (lf 3277083))) (node (node (lf 14161207443) (lf 123151745450024) (lf 14161207443) (lf 14161207443)) (node (lf 106115691421881) (lf 123153758814292) (lf 106115691421881) (lf 106115691421881)) (node (lf 107598678058756990325784612) (lf 666607513789169672) (lf 107598678058756990325784612) (lf 107598678058756990325784612)) (lf 3391835)) (node (node (lf 1302559) (lf 94565114232876) (lf 1302559) (lf 1302559)) (node (lf 57729259986953) (lf 137999045009434) (lf 57729259986953) (lf 57729259986953)) (node (lf 892973) (lf 5534689831825006821388) (lf 892973) (lf 892973)) (lf 109960223064104)) (node (node (lf 1035923583015338118) (lf 8456585268) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 647243) (lf 134701986775060) (lf 647243) (lf 647243)) (node (lf 2023655) (lf 101166882144278) (lf 2023655) (lf 2023655)) (lf 1008916276754251848))))) (node (node (node (node (node (lf 286739) (lf 123154362794068) (lf 286739) (lf 286739)) (node (lf 1333122667058085924) (lf 900822188511789114) (lf 1333122667058085924) (lf 1333122667058085924)) (node (lf 14027448519) (lf 1130512368053829652) (lf 14027448519) (lf 14027448519)) (node (lf 9445854497302812360888) (lf 999900282413105174) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 1269899) (lf 918820091662532636) (lf 1269899) (lf 1269899)) (node (lf 1466515) (lf 109959619182664) (lf 1466515) (lf 1466515)) (node (lf 12765696389844702937114) (lf 138001058676774) (lf 12765696389844702937114) (lf 12765696389844702937114)) (lf 3490077)) (node (node (lf 5704491029) (lf 8456405032) (lf 5704491029) (lf 5704491029)) (node (lf 1153027620231151792) (lf 126450951569492) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 9003074085041039229124) (lf 7231790284410349322248) (lf 9003074085041039229124) (lf 9003074085041039229124)) (lf 3514795)) (node (node (lf 2080595991) (lf 981879283881033772) (lf 2080595991) (lf 2080595991)) (node (lf 7047094345) (lf 16845766773) (lf 7047094345) (lf 7047094345)) (node (lf 15906676909) (lf 6272559594774731063308) (lf 15906676909) (lf 15906676909)) (lf 123154362794024))) (node (node (node (lf 1335443) (lf 119856096428122) (lf 1335443) (lf 1335443)) (node (lf 837765199679471754) (lf 981886981804605498) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 114912724066449) (lf 1130507970141470742) (lf 114912724066449) (lf 114912724066449)) (node (lf 2056381) (lf 127555160834080) (lf 2056381) (lf 2056381))) (node (node (lf 7526974222789667537028) (lf 981870489130188828) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 1107989974287270038) (lf 1117002667207360584) (lf 1107989974287270038) (lf 1107989974287270038)) (node (lf 1826911) (lf 12349472891) (lf 1826911) (lf 1826911)) (lf 3391789)) (node (node (lf 2214780937) (lf 1117015860944044072) (lf 2214780937) (lf 2214780937)) (node (lf 15235342531) (lf 1117018059967332438) (lf 15235342531) (lf 15235342531)) (node (lf 127008828350631) (lf 792718205939564552) (lf 127008828350631) (lf 127008828350631)) (lf 3482023)) (node (node (lf 53330676293661) (lf 1026926274868150324) (lf 53330676293661) (lf 53330676293661)) (node (lf 1663051) (lf 134701986676744) (lf 1663051) (lf 1663051)) (node (lf 958547) (lf 6272640659568023879692) (lf 958547) (lf 958547)) (lf 1035922481624170540))) (node (node (node (lf 11074117765) (lf 125353654730852) (lf 11074117765) (lf 11074117765)) (node (lf 130303739076749) (lf 8043699256020504772672) (lf 130303739076749) (lf 130303739076749)) (node (lf 6376054855) (lf 1130514567479771162) (lf 6376054855) (lf 6376054855)) (node (lf 17249018081) (lf 792727004045983782) (lf 17249018081) (lf 17249018081))) (node (node (lf 1433735) (lf 105557411659816) (lf 1433735) (lf 1433735)) (node (lf 9224227824150619963546) (lf 8412724216084984234060) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 6510338129) (lf 1130511271360757822) (lf 6510338129) (lf 6510338129)) (lf 3309887)) (node (node (lf 102815008792731) (lf 981879282806980652) (lf 102815008792731) (lf 102815008792731)) (node (lf 8412634141899923931268) (lf 1026940570264436826) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 66527500738601) (lf 828753600028393480) (lf 66527500738601) (lf 66527500738601)) (lf 3473789)) (node (node (lf 15235080355) (lf 123151745450036) (lf 15235080355) (lf 15235080355)) (node (lf 1679437) (lf 1130484879725854732) (lf 1679437) (lf 1679437)) (node (lf 2007219) (lf 747678904554356756) (lf 2007219) (lf 2007219)) (lf 136348770959412))) (node (node (node (lf 40134925950981) (lf 774704901304713244) (lf 40134925950981) (lf 40134925950981)) (node (lf 12819243183) (lf 981890280339488832) (lf 12819243183) (lf 12819243183)) (node (lf 6510256201) (lf 122053643190304) (lf 6510256201) (lf 6510256201)) (node (lf 3195149) (lf 936857585956028486) (lf 3195149) (lf 3195149))) (node (node (lf 11879456905) (lf 105560230330408) (lf 11879456905) (lf 11879456905)) (node (lf 11732696719070832476190) (lf 136347495612500) (lf 11732696719070832476190) (lf 11732696719070832476190)) (node (lf 6913024067) (lf 1130531063375659082) (lf 6913024067) (lf 6913024067)) (lf 3244363)) (node (node (lf 1279039888305635348) (lf 918828887621337132) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 1035941177349128326) (lf 9150621013826612281444) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 7181459531) (lf 1044936277747367944) (lf 7181459531) (lf 7181459531)) (lf 981870490002604060)) (node (node (lf 1026915284114751620) (lf 1026943867054456884) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 8707800064226900869260) (lf 1103466581033435156) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 2040053) (lf 936849887495585812) (lf 2040053) (lf 2040053)) (lf 1116994971498381370)))) (node (node (node (node (lf 1106053) (lf 136348770959444) (lf 1106053) (lf 1106053)) (node (lf 58827831877675) (lf 918836587021303866) (lf 58827831877675) (lf 58827831877675)) (node (lf 14966972615) (lf 1103509461987557396) (lf 14966972615) (lf 14966972615)) (node (lf 2056315) (lf 765696601867157530) (lf 2056315) (lf 2056315))) (node (node (lf 42334217805837) (lf 1035913683047972892) (lf 42334217805837) (lf 42334217805837)) (node (lf 1387172460461703188) (lf 109959619199048) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 122610245001371) (lf 1130514568285077542) (lf 122610245001371) (lf 122610245001371)) (lf 3162407)) (node (node (lf 85771907383428) (lf 126450683002920) (lf 85771907383428) (lf 85771907383428)) (node (lf 5033730115) (lf 8456585300) (lf 5033730115) (lf 5033730115)) (node (lf 9003074085041038983332) (lf 675614713043927048) (lf 9003074085041038983332) (lf 9003074085041038983332)) (lf 3506533)) (node (node (lf 6375596055) (lf 1008900881645305900) (lf 6375596055) (lf 6375596055)) (node (lf 128106595147973) (lf 1130480481410842632) (lf 128106595147973) (lf 128106595147973)) (node (lf 1040491) (lf 7231790286609372577804) (lf 1040491) (lf 1040491)) (lf 9329000488))) (node (node (node (lf 1089541) (lf 1026943869403299936) (lf 1089541) (lf 1089541)) (node (lf 1351139264859291660) (lf 9150611983537613340730) (lf 1351139264859291660) (lf 1351139264859291660)) (node (lf 941365585509941392) (lf 1130517865746268182) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 2105533) (lf 127555697704992) (lf 2105533) (lf 2105533))) (node (node (lf 385041) (lf 1035913683316555804) (lf 385041) (lf 385041)) (node (lf 16711688377) (lf 1026932871938080844) (lf 16711688377) (lf 16711688377)) (node (lf 69825364451415) (lf 138001998282822) (lf 69825364451415) (lf 69825364451415)) (lf 3391797)) (node (node (lf 270357) (lf 125352782102568) (lf 270357) (lf 270357)) (node (lf 46734412161093) (lf 126452293746774) (lf 46734412161093) (lf 46734412161093)) (node (lf 9076843046387410583718) (lf 891787497707929608) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 3375481)) (node (node (lf 1335331) (lf 981894675969933364) (lf 1335331) (lf 1335331)) (node (lf 99739700883462732043010058) (lf 1130507969201946632) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 974899) (lf 7674737324360576057356) (lf 974899) (lf 974899)) (lf 105562444922932))) (node (node (node (lf 13221798021) (lf 126452293746699) (lf 13221798021) (lf 13221798021)) (node (lf 8707709976289488486540) (lf 105560230494272) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 65427317907527) (lf 137999715434528) (lf 65427317907527) (lf 65427317907527)) (node (lf 3187075) (lf 1044936279760633894) (lf 3187075) (lf 3187075))) (node (node (lf 1695919) (lf 123151745187880) (lf 1695919) (lf 1695919)) (node (lf 12685107373) (lf 1026932872340865100) (lf 12685107373) (lf 12685107373)) (node (lf 123710025212113) (lf 1130525565012131902) (lf 123710025212113) (lf 123710025212113)) (lf 3440961)) (node (node (lf 120409073901723) (lf 94566456131628) (lf 120409073901723) (lf 120409073901723)) (node (lf 1630279) (lf 119855224012890) (lf 1630279) (lf 1630279)) (node (lf 7047028777) (lf 8191120055436793167880) (lf 7047028777) (lf 7047028777)) (lf 3383707)) (node (node (lf 1351717) (lf 136347495596084) (lf 1351717) (lf 1351717)) (node (lf 42336231399437) (lf 1130493675819008012) (lf 42336231399437) (lf 42336231399437)) (node (lf 2023603) (lf 891794094777696276) (lf 2023603) (lf 2023603)) (lf 900822189384204346))) (node (node (node (lf 79791760605864921497911300) (lf 85769020932124) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 106114751783085) (lf 1116998268758081600) (lf 106114751783085) (lf 106114751783085)) (node (lf 696393) (lf 1130496975964553252) (lf 696393) (lf 696393)) (node (lf 3244303) (lf 891820490707484740) (lf 3244303) (lf 3244303))) (node (node (lf 1812111379) (lf 1117002666804314152) (lf 1812111379) (lf 1812111379)) (node (lf 12819325103) (lf 1035947767908483156) (lf 12819325103) (lf 12819325103)) (node (lf 15369789603) (lf 5682227753418909384712) (lf 15369789603) (lf 15369789603)) (lf 3178833)) (node (node (lf 103914386186389) (lf 94563772039212) (lf 103914386186389) (lf 103914386186389)) (node (lf 57729259987013) (lf 1117018060370149476) (lf 57729259987013) (lf 57729259987013)) (node (lf 1941613) (lf 8560172030501967134728) (lf 1941613) (lf 1941613)) (lf 1116978478555529244)) (node (node (lf 1368103) (lf 123153758814260) (lf 1368103) (lf 1368103)) (node (lf 1695823) (lf 81372115107860) (lf 1695823) (lf 1695823)) (node (lf 8121147495) (lf 96767089836054) (lf 8121147495) (lf 8121147495)) (lf 105562445103168)))) (node (node (node (node (lf 1597573) (lf 123154631229526) (lf 1597573) (lf 1597573)) (node (lf 90068884532267569981440010) (lf 1116994970223018042) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 5436448841) (lf 137998775877654) (lf 5436448841) (lf 5436448841)) (node (lf 1007675) (lf 7453232287984164061210) (lf 1007675) (lf 1007675))) (node (node (lf 81000834017453136398098442) (lf 981870486714236956) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 12819308711) (lf 1008916274808094792) (lf 12819308711) (lf 12819308711)) (node (lf 9224362949183415074970) (lf 138001058709546) (lf 9224362949183415074970) (lf 9224362949183415074970)) (lf 3309863)) (node (node (lf 10470203524) (lf 1008926169741606952) (lf 10470203524) (lf 10470203524)) (node (lf 5570650179) (lf 119853881704534) (lf 5570650179) (lf 5570650179)) (node (lf 57731273252903) (lf 7305586267904576503816) (lf 57731273252903) (lf 57731273252903)) (lf 3457387)) (node (node (lf 14966579355) (lf 9150611975841031946284) (lf 14966579355) (lf 14966579355)) (node (lf 128106595147913) (lf 1130485978969063432) (lf 128106595147913) (lf 128106595147913)) (node (lf 8523702375) (lf 8191020978444014092300) (lf 8523702375) (lf 8523702375)) (lf 9329164328))) (node (node (node (lf 2483134469) (lf 1117015861950873696) (lf 2483134469) (lf 2483134469)) (node (lf 97318390292621) (lf 1116994970223198266) (lf 97318390292621) (lf 97318390292621)) (node (lf 5839167571) (lf 1130493676758532122) (lf 5839167571) (lf 5839167571)) (node (lf 1941725) (lf 792727003911766052) (lf 1941725) (lf 1941725))) (node (node (lf 1187975) (lf 85770363551772) (lf 1187975) (lf 1187975)) (node (lf 34638576115739) (lf 112158642438220) (lf 34638576115739) (lf 34638576115739)) (node (lf 123710025195727) (lf 134705745100904) (lf 123710025195727) (lf 123710025195727)) (lf 3522869)) (node (node (lf 32437539397651) (lf 136347495776296) (lf 32437539397651) (lf 32437539397651)) (node (lf 97926681079912863791333380) (lf 8412724223781565628506) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 7047274597) (lf 6125057697579801018376) (lf 7047274597) (lf 7047274597)) (lf 3473785)) (node (node (lf 3422904355) (lf 112155958018100) (lf 3422904355) (lf 3422904355)) (node (lf 113813212455107) (lf 1130512367248523272) (lf 113813212455107) (lf 113813212455107)) (node (lf 811091) (lf 828744804740546580) (lf 811091) (lf 811091)) (lf 9060401204))) (node (node (node (lf 319495) (lf 9060728938) (lf 319495) (lf 319495)) (node (lf 3154468903) (lf 1008911876090413120) (lf 3154468903) (lf 3154468903)) (node (lf 8120885333) (lf 16845766688) (lf 8120885333) (lf 8120885333)) (node (lf 3318163) (lf 107764488994884) (lf 3318163) (lf 3318163))) (node (node (lf 2214731789) (lf 8456142888) (lf 2214731789) (lf 2214731789)) (node (lf 12684992669) (lf 1035940072937799756) (lf 12684992669) (lf 12684992669)) (node (lf 140752589668572) (lf 1130525565414785092) (lf 140752589668572) (lf 140752589668572)) (lf 3178821)) (node (node (lf 8043618172539944263818) (lf 8043645201829859950636) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 98531217821732469624815622) (lf 9150612004428334268512) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 136904835899593) (lf 891809492369981448) (lf 136904835899593) (lf 136904835899593)) (lf 774704907143184412)) (node (node (lf 29139809902597) (lf 7114244148) (lf 29139809902597) (lf 29139809902597)) (node (lf 114912724082829) (lf 1130507969470382092) (lf 114912724082829) (lf 114912724082829)) (node (lf 1859795) (lf 828752501322055700) (lf 1859795) (lf 1859795)) (lf 981886982408585274))) (node (node (node (lf 109960357789828) (lf 8043618171436002656284) (lf 109960357789828) (lf 109960357789828)) (node (lf 97318457409680) (lf 918844282260521032) (lf 97318457409680) (lf 97318457409680)) (node (lf 991329) (lf 1130507971080994852) (lf 991329) (lf 991329)) (node (lf 3227927) (lf 7674737355146901635140) (lf 3227927) (lf 3227927))) (node (node (lf 10403094675) (lf 112158642372648) (lf 10403094675) (lf 10403094675)) (node (lf 21475369022) (lf 1026943867054456916) (lf 21475369022) (lf 21475369022)) (node (lf 57731139018789) (lf 7305541231908302716936) (lf 57731139018789) (lf 57731139018789)) (lf 3424597)) (node (node (lf 990895282651873420) (lf 1116987273641623596) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 44535120453641) (lf 136347898544234) (lf 44535120453641) (lf 44535120453641)) (node (lf 7315742765) (lf 8191264170624869285896) (lf 7315742765) (lf 7315742765)) (lf 9328558120)) (node (node (lf 10847144907794660253702) (lf 126450951569460) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 663631) (lf 1103473178103300116) (lf 663631) (lf 663631)) (node (lf 7986798679) (lf 1044917583901622294) (lf 7986798679) (lf 7986798679)) (lf 918844284475113544)))) (node (node (node (node (lf 1597575) (lf 136348502523990) (lf 1597575) (lf 1597575)) (node (lf 6862972516324592599178) (lf 8412697184591615311930) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 114912858317001) (lf 1130496975025029142) (lf 114912858317001) (lf 114912858317001)) (node (lf 208915397509228) (lf 96768163627040) (lf 208915397509228) (lf 208915397509228))) (node (node (lf 112710479093893) (lf 8265123215508996046876) (lf 112710479093893) (lf 112710479093893)) (node (lf 12819161239) (lf 1035937872572366920) (lf 12819161239) (lf 12819161239)) (node (lf 14832853149) (lf 1130514568553513002) (lf 14832853149) (lf 14832853149)) (lf 3195179)) (node (node (lf 86871553228934) (lf 119855223881768) (lf 86871553228934) (lf 86871553228934)) (node (lf 14161584323) (lf 123152416637014) (lf 14161584323) (lf 14161584323)) (node (lf 128108608643271) (lf 8559964864919107715080) (lf 128108608643271) (lf 128108608643271)) (lf 3309935)) (node (node (lf 999903581552459926) (lf 1116987273641803820) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 1044949476249747652) (lf 1103472077786349576) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 893009) (lf 738667307118886924) (lf 893009) (lf 893009)) (lf 900814492802809900))) (node (node (node (lf 10000343173) (lf 1035953267949748324) (lf 10000343173) (lf 10000343173)) (node (lf 97318390243469) (lf 900825484362317888) (lf 97318390243469) (lf 97318390243469)) (node (lf 14698569875) (lf 138001058578458) (lf 14698569875) (lf 14698569875)) (node (lf 8523800671) (lf 909823892758544420) (lf 8523800671) (lf 8523800671))) (node (node (lf 1302667) (lf 94563771711528) (lf 1302667) (lf 1302667)) (node (lf 11585104749883086422042) (lf 1117004865827684428) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 1008928926708908190) (lf 138002266783818) (lf 1008928926708908190) (lf 1008928926708908190)) (lf 3522875)) (node (node (lf 85231410240267290920763402) (lf 900814488306352172) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 112713432342661) (lf 1008926171754922074) (lf 112713432342661) (lf 112713432342661)) (node (lf 7047274537) (lf 7010501413119470108680) (lf 7047274537) (lf 7047274537)) (lf 3375485)) (node (node (lf 12013838499) (lf 1117004865827602484) (lf 12013838499) (lf 12013838499)) (node (lf 927853687049044106) (lf 1103509461182251016) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 2023669) (lf 6051225691885624573972) (lf 2023669) (lf 2023669)) (lf 125353654517812))) (node (node (node (lf 1368199) (lf 85767544438812) (lf 1368199) (lf 1368199)) (node (lf 385063) (lf 8412697187890150195264) (lf 385063) (lf 385063)) (node (lf 794711) (lf 138001863180320) (lf 794711) (lf 794711)) (node (lf 3383707) (lf 122058140155998) (lf 3383707) (lf 3383707))) (node (node (lf 5436088337) (lf 1116994970222805032) (lf 5436088337) (lf 5436088337)) (node (lf 69823350956091) (lf 123151745466452) (lf 69823350956091) (lf 69823350956091)) (node (lf 1859683) (lf 1130525565549002822) (lf 1859683) (lf 1859683)) (lf 3260743)) (node (node (lf 18143888236565) (lf 900814489246040108) (lf 18143888236565) (lf 18143888236565)) (node (lf 927851487757353094) (lf 1117015860944126048) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 136355080077512) (lf 1044931879700856840) (lf 136355080077512) (lf 136355080077512)) (lf 864776899690758172)) (node (node (lf 125905692565667) (lf 1035947767908483124) (lf 125905692565667) (lf 125905692565667)) (node (lf 114912724033677) (lf 1130517865075179532) (lf 114912724033677) (lf 114912724033677)) (node (lf 991349) (lf 891809493175287828) (lf 991349) (lf 991349)) (lf 1035930178205564986))) (node (node (node (lf 221195) (lf 900805693018800156) (lf 221195) (lf 221195)) (node (lf 1466419) (lf 1008916274136907848) (lf 1466419) (lf 1466419)) (node (lf 52232909840411) (lf 1130525563267301412) (lf 52232909840411) (lf 52232909840411)) (lf 3293467)) (node (node (lf 14161240211) (lf 125351037141032) (lf 14161240211) (lf 14161240211)) (node (lf 106115691389105) (lf 1035953265466703956) (lf 106115691389105) (lf 106115691389105)) (node (lf 107598678076771388835266596) (lf 6051198663690790535176) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (lf 3473755)) (node (node (lf 2214846491) (lf 1116987273641639980) (lf 2214846491) (lf 2214846491)) (node (lf 5436416069) (lf 16845283360) (lf 5436416069) (lf 5436416069)) (node (lf 7315693645) (lf 5682263784414951669772) (lf 7315693645) (lf 7315693645)) (lf 9060384808)) (node (node (lf 22542605918217) (lf 136347898544180) (lf 22542605918217) (lf 22542605918217)) (node (lf 6375989319) (lf 138000521658388) (lf 6375989319) (lf 6375989319)) (node (lf 2039929) (lf 891809493309505558) (lf 2039929) (lf 2039929)) (lf 112159246417996))))) (node (node (node (node (node (lf 548883) (lf 123154631229524) (lf 548883) (lf 548883)) (node (lf 1333122667058069512) (lf 8486421110491804434490) (lf 1333122667058069512) (lf 1333122667058069512)) (node (lf 14966989007) (lf 1130514567077117972) (lf 14966989007) (lf 14966989007)) (node (lf 1153058410315284664) (lf 8560172038198548529174) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 1400971) (lf 918820093004709916) (lf 1400971) (lf 1400971)) (node (lf 12550824099) (lf 1008916274136924232) (lf 12550824099) (lf 12550824099)) (node (lf 12765696388194831515674) (lf 1130507971215212582) (lf 12765696388194831515674) (lf 12765696388194831515674)) (lf 3522845)) (node (node (lf 5704687637) (lf 119852807929896) (lf 5704687637) (lf 5704687637)) (node (lf 1153027620096901296) (lf 1117019159478976596) (lf 1153027620096901296) (lf 1153027620096901296)) (node (lf 9003074085041039229092) (lf 7305577260705321746440) (lf 9003074085041039229092) (lf 9003074085041039229092)) (lf 3391845)) (node (node (lf 4228112411) (lf 9150566939844758159404) (lf 4228112411) (lf 4228112411)) (node (lf 5436416009) (lf 138001460928574) (lf 5436416009) (lf 5436416009)) (node (lf 15906480301) (lf 792714907673067532) (lf 15906480301) (lf 15906480301)) (lf 125353654517800))) (node (node (node (lf 1597587) (lf 1117012563684425818) (lf 1597587) (lf 1597587)) (node (lf 1417261) (lf 9150593969139103825978) (lf 1417261) (lf 1417261)) (node (lf 123709085556881) (lf 1130511268676403222) (lf 123709085556881) (lf 123709085556881)) (node (lf 2105589) (lf 108863999754272) (lf 2105589) (lf 2105589))) (node (node (lf 7527046280383705464964) (lf 9150593952646429409308) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 1107986675349635222) (lf 112155958083660) (lf 1107986675349635222) (lf 1107986675349635222)) (node (lf 53332690034775) (lf 16845832368) (lf 53332690034775) (lf 53332690034775)) (lf 3440941)) (node (node (lf 270359) (lf 123153758814248) (lf 270359) (lf 270359)) (node (lf 14161633475) (lf 125352782102614) (lf 14161633475) (lf 14161633475)) (node (lf 1108013067185963206) (lf 738665108095631368) (lf 1108013067185963206) (lf 1108013067185963206)) (lf 3539313)) (node (node (lf 4362346513) (lf 1116998268757737524) (lf 4362346513) (lf 4362346513)) (node (lf 50032947060803) (lf 138000521560072) (lf 50032947060803) (lf 50032947060803)) (node (lf 1007735) (lf 7453232280287582666764) (lf 1007735) (lf 1007735)) (lf 94567060553772))) (node (node (node (lf 13221601413) (lf 126450951569419) (lf 13221601413) (lf 13221601413)) (node (lf 6936768500368374268044) (lf 9150503900445091135552) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 6376054807) (lf 1130517866014703642) (lf 6376054807) (lf 6376054807)) (node (lf 17249018049) (lf 101166882275366) (lf 17249018049) (lf 17249018049))) (node (node (lf 1695879) (lf 5637570600) (lf 1695879) (lf 1695879)) (node (lf 9224218816401005428890) (lf 1008918473831350348) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 6510338081) (lf 1130512370872401982) (lf 6510338081) (lf 6510338081)) (lf 3350935)) (node (node (lf 102814874558611) (lf 1008900880973856812) (lf 102814874558611) (lf 102814874558611)) (node (lf 1026930679425286276) (lf 1035947768177016922) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 57731139051561) (lf 7010510420318724866056) (lf 57731139051561) (lf 57731139051561)) (lf 3506557)) (node (node (lf 12013887651) (lf 125351037141044) (lf 12013887651) (lf 12013887651)) (node (lf 44535388921925) (lf 1130485979237498892) (lf 44535388921925) (lf 44535388921925)) (node (lf 2056439) (lf 765693303332274196) (lf 2056439) (lf 2056439)) (lf 9060728884))) (node (node (node (lf 2751602697) (lf 774704903452196892) (lf 2751602697) (lf 2751602697)) (node (lf 11745452199) (lf 8412724209487914467392) (lf 11745452199) (lf 11745452199)) (node (lf 8120967253) (lf 138003608223776) (lf 8120967253) (lf 8120967253)) (node (lf 3326221) (lf 999907980739330118) (lf 3326221) (lf 3326221))) (node (node (lf 14026940553) (lf 1116998268757737512) (lf 14026940553) (lf 14026940553)) (node (lf 12953575611) (lf 8456421460) (lf 12953575611) (lf 12953575611)) (node (lf 6913024035) (lf 1130525566220091472) (lf 6913024035) (lf 6913024035)) (lf 3342667)) (node (node (lf 1279038238836817932) (lf 8265060173910305767468) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 1646665) (lf 1035953267077333092) (lf 1646665) (lf 1646665)) (node (lf 7181459499) (lf 7305793433487435923464) (lf 7181459499) (lf 7181459499)) (lf 1008892087766876188)) (node (node (lf 125355399856260) (lf 1035951066443415604) (lf 125355399856260) (lf 125355399856260)) (node (lf 8707854109071898132620) (lf 693635714730115092) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 2007269) (lf 999900282278887444) (lf 2007269) (lf 2007269)) (lf 102263910547514)))) (node (node (node (node (lf 1138821) (lf 9060728916) (lf 1138821) (lf 1138821)) (node (lf 90067113590792198824411146) (lf 102260353433658) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 999913480378728646) (lf 1130531059751780372) (lf 999913480378728646) (lf 999913480378728646)) (node (lf 1040507) (lf 96767358271514) (lf 1040507) (lf 1040507))) (node (node (lf 80999653353768227677749252) (lf 85769021194268) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 11363716796102272647188) (lf 981894677043822664) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 9224371956933029675210) (lf 1130517866820010022) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 3211559)) (node (node (lf 10470203538) (lf 7114244136) (lf 10470203538) (lf 10470203538)) (node (lf 5033746499) (lf 136347898544212) (lf 5033746499) (lf 5033746499)) (node (lf 1892455) (lf 792716006916276232) (lf 1892455) (lf 1892455)) (lf 3539301)) (node (node (lf 6375858207) (lf 9150593961442522431532) (lf 6375858207) (lf 6375858207)) (node (lf 110514274869385) (lf 1103463281693196296) (lf 110514274869385) (lf 110514274869385)) (node (lf 1040487) (lf 7305577262904345001996) (lf 1040487) (lf 1040487)) (lf 136348502523944))) (node (node (node (lf 872488965) (lf 1035951068658057312) (lf 872488965) (lf 872488965)) (node (lf 11068532857727317475340) (lf 1026922978078392378) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 1008921229322190992) (lf 1130525562327777302) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 2007277) (lf 1044942872669356064) (lf 2007277) (lf 2007277))) (node (node (lf 647185) (lf 9150620974244193681436) (lf 647185) (lf 647185)) (node (lf 16644571321) (lf 1035940071327039564) (lf 16644571321) (lf 16644571321)) (node (lf 105785658228184424664121374) (lf 138002266718282) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (lf 3424565)) (node (node (lf 172041) (lf 126450951569448) (lf 172041) (lf 172041)) (node (lf 55530505183301) (lf 136347495776342) (lf 55530505183301) (lf 55530505183301)) (node (lf 1108013067185733798) (lf 936823494652723208) (lf 1108013067185733798) (lf 1108013067185733798)) (lf 3408249)) (node (node (lf 2617548835) (lf 109958276907060) (lf 2617548835) (lf 2617548835)) (node (lf 99740291179273090748661770) (lf 1103489669972656136) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 1007715) (lf 675621310113693716) (lf 1007715) (lf 1007715)) (lf 109960223064116))) (node (node (node (lf 7231862348606289805445) (lf 126453166358630) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 8707709974640019669132) (lf 1116998268757901376) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 52232641372183) (lf 137999849668640) (lf 52232641372183) (lf 52232641372183)) (node (lf 3195139) (lf 855780697632653354) (lf 3195139) (lf 3195139))) (node (node (lf 7600842271574581133446) (lf 125351036878888) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 12685107357) (lf 9150611993433217990732) (lf 12685107357) (lf 12685107357)) (node (lf 141302345490641) (lf 1130531062570352702) (lf 141302345490641) (lf 141302345490641)) (lf 3473729)) (node (node (lf 120409073868947) (lf 7379535393577343860780) (lf 120409073868947) (lf 120409073868947)) (node (lf 56630687883331) (lf 1117012562812010586) (lf 56630687883331) (lf 56630687883331)) (node (lf 136904835916005) (lf 101166882029576) (lf 136904835916005) (lf 136904835916005)) (lf 3408255)) (node (node (lf 55528088969251) (lf 8456405044) (lf 55528088969251) (lf 55528088969251)) (node (lf 44535388872717) (lf 1130494775330652172) (lf 44535388872717) (lf 44535388872717)) (node (lf 2056419) (lf 909808493555613716) (lf 2056419) (lf 2056419)) (lf 102263641767994))) (node (node (node (lf 79174032212100) (lf 1116978477548339228) (lf 79174032212100) (lf 79174032212100)) (node (lf 106114751766673) (lf 105561572851776) (lf 106114751766673) (lf 106114751766673)) (node (lf 991317) (lf 96768030105636) (lf 991317) (lf 991317)) (node (lf 3260687) (lf 936857586492899398) (lf 3260687) (lf 3260687))) (node (node (lf 1812127763) (lf 112155823800360) (lf 1812127763) (lf 1812127763)) (node (lf 12819325087) (lf 119853881704532) (lf 12819325087) (lf 12819325087)) (node (lf 15504007363) (lf 630578716770140168) (lf 15504007363) (lf 15504007363)) (lf 3211601)) (node (node (lf 846763051944411276) (lf 981879282807242796) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 40136939708425) (lf 1117019159479009382) (lf 40136939708425) (lf 40136939708425)) (node (lf 893035) (lf 7453376393276635529224) (lf 893035) (lf 893035)) (lf 1116978477548142603)) (node (node (lf 10846892702916925472774) (lf 125351439925300) (lf 10846892702916925472774) (lf 10846892702916925472774)) (node (lf 5436465227) (lf 137998641659924) (lf 5436465227) (lf 5436465227)) (node (lf 8121147479) (lf 101165136347158) (lf 8121147479) (lf 8121147479)) (lf 1026926277485690944)))) (node (node (node (node (lf 1138823) (lf 125353386082390) (lf 1138823) (lf 1138823)) (node (lf 102816082665643) (lf 1008908577555529786) (lf 102816082665643) (lf 102816082665643)) (node (lf 6510223437) (lf 1103472078725873686) (lf 6510223437) (lf 6510223437)) (node (lf 2056411) (lf 101166882177050) (lf 2056411) (lf 2056411))) (node (node (lf 95118293082253) (lf 85769021210652) (lf 95118293082253) (lf 95118293082253)) (node (lf 12819308695) (lf 9150593976835685220424) (lf 12819308695) (lf 12819308695)) (node (lf 9224371956382669815962) (lf 1130507971483648042) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 3326247)) (node (node (lf 1237015) (lf 1026940568519524392) (lf 1237015) (lf 1237015)) (node (lf 6644392003) (lf 1117012562409111638) (lf 6644392003) (lf 6644392003)) (node (lf 6913024071) (lf 7453160220494521352200) (lf 6913024071) (lf 6913024071)) (lf 3506539)) (node (node (lf 12819095703) (lf 1026915281496997932) (lf 12819095703) (lf 12819095703)) (node (lf 114912455598217) (lf 1130488177992351752) (lf 114912455598217) (lf 114912455598217)) (node (lf 8523702351) (lf 8559955859918876213260) (lf 8523702351) (lf 8523702351)) (lf 94567060111404))) (node (node (node (lf 4630618117) (lf 1117015862219309152) (lf 4630618117) (lf 4630618117)) (node (lf 130304007577771) (lf 102263037968442) (lf 130304007577771) (lf 130304007577771)) (node (lf 6107603027) (lf 1130494776270176282) (lf 6107603027) (lf 6107603027)) (node (lf 1941693) (lf 101166882258980) (lf 1941693) (lf 1941693))) (node (node (lf 1302673) (lf 1116978477951549468) (lf 1302673) (lf 1302673)) (node (lf 34638576050203) (lf 1008918473160179788) (lf 34638576050203) (lf 34638576050203)) (node (lf 123710025195679) (lf 138004279984232) (lf 123710025195679) (lf 123710025195679)) (lf 3359035)) (node (node (lf 50029725442067) (lf 8456585256) (lf 50029725442067) (lf 50029725442067)) (node (lf 125907571876035) (lf 8486511200076538052698) (lf 125907571876035) (lf 125907571876035)) (node (lf 57731273498665) (lf 6272631650169745866760) (lf 57731273498665) (lf 57731273498665)) (lf 3539321)) (node (node (lf 6644129827) (lf 1008918473160097844) (lf 6644129827) (lf 6644129827)) (node (lf 120410416455883) (lf 1130514566271811592) (lf 120410416455883) (lf 120410416455883)) (node (lf 811059) (lf 7305586274501646270484) (lf 811059) (lf 811059)) (lf 9328836660))) (node (node (node (lf 581639) (lf 136348502573176) (lf 581639) (lf 581639)) (node (lf 4228243499) (lf 105560230510656) (lf 4228243499) (lf 4228243499)) (node (lf 712789) (lf 16443179040) (lf 712789) (lf 712789)) (node (lf 3350935) (lf 108864000622662) (lf 3350935) (lf 3350935))) (node (node (lf 5435957261) (lf 102260219002920) (lf 5435957261) (lf 5435957261)) (node (lf 1564735) (lf 1117004865827848268) (lf 1564735) (lf 1564735)) (node (lf 1153045214564942032) (lf 1103509465208782916) (lf 1153045214564942032) (lf 1153045214564942032)) (lf 3162439)) (node (node (lf 8043618171440365453450) (lf 8265006130714777223212) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 98531217821735768226848774) (lf 1026943868799320160) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 136355080093924) (lf 909823890879496200) (lf 136355080093924) (lf 136355080093924)) (lf 85770967089180)) (node (node (lf 55528894308389) (lf 136347495612468) (lf 55528894308389) (lf 55528894308389)) (node (lf 112713566560397) (lf 1130511268005314572) (lf 112713566560397) (lf 112713566560397)) (node (lf 1859763) (lf 792724803814735892) (lf 1859763) (lf 1859763)) (lf 981886982677020730))) (node (node (node (lf 109960827576454) (lf 837755299711893532) (lf 109960827576454) (lf 109960827576454)) (node (lf 864788446912544912) (lf 9150503904843137646664) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 991305) (lf 1130512369127571492) (lf 991305) (lf 991305)) (node (lf 3277079) (lf 8191246189211708604484) (lf 3277079) (lf 3277079))) (node (node (lf 10403111059) (lf 5772050472) (lf 10403111059) (lf 10403111059)) (node (lf 175926223028256) (lf 123152416637012) (lf 175926223028256) (lf 175926223028256)) (node (lf 107598678076773038304280644) (lf 5534689829625983565832) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (lf 3490133)) (node (node (lf 8117414155484147122316) (lf 94566456393772) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 7047028807) (lf 137998105485324) (lf 7047028807) (lf 7047028807)) (node (lf 893029) (lf 8191291192222633558024) (lf 893029) (lf 893029)) (lf 102263909990440)) (node (node (lf 10847144907794593103878) (lf 126452293746740) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 5302214727) (lf 1130494775867523092) (lf 5302214727) (lf 5302214727)) (node (lf 16712130791) (lf 792723704437309462) (lf 16712130791) (lf 16712130791)) (lf 109960223162440)))) (node (node (node (node (lf 1204363) (lf 136348770959446) (lf 1204363) (lf 1204363)) (node (lf 783720904639398026) (lf 8486484160886587736122) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 123709085573325) (lf 138000521674774) (lf 123709085573325) (lf 123709085573325)) (node (lf 2105595) (lf 101166210138144) (lf 2105595) (lf 2105595))) (node (node (lf 112711552835717) (lf 8486484144393913319452) (lf 112711552835717) (lf 112711552835717)) (node (lf 16577257623) (lf 1035937873914544200) (lf 16577257623) (lf 16577257623)) (node (lf 15101305037) (lf 1130517867088445482) (lf 15101305037) (lf 15101305037)) (lf 3260715)) (node (node (lf 2214780949) (lf 1026943867054456872) (lf 2214780949) (lf 2214780949)) (node (lf 15235326147) (lf 1117015860944044118) (lf 15235326147) (lf 15235326147)) (node (lf 128108608643239) (lf 693629111553441800) (lf 128108608643239) (lf 128108608643239)) (lf 3342703)) (node (node (lf 2214830097) (lf 94566456573996) (lf 2214830097) (lf 2214830097)) (node (lf 936859236700815496) (lf 1130493675550572552) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 860241) (lf 765688905285763084) (lf 860241) (lf 860241)) (lf 94567060373548))) (node (node (node (lf 11074084997) (lf 125353654567012) (lf 11074084997) (lf 11074084997)) (node (lf 130304007577765) (lf 8043681241621995257920) (lf 130304007577765) (lf 130304007577765)) (node (lf 119860928987282) (lf 1130507970409906202) (lf 119860928987282) (lf 119860928987282)) (node (lf 8523800639) (lf 1044931881579905060) (lf 8523800639) (lf 8523800639))) (node (node (lf 1433739) (lf 981879282806915112) (lf 1433739) (lf 1433739)) (node (lf 105015911276699) (lf 981896876067078220) (lf 105015911276699) (lf 105015911276699)) (node (lf 123160269275294) (lf 138002669437008) (lf 123160269275294) (lf 123160269275294)) (lf 3162431)) (node (node (lf 85232590831888008332066826) (lf 918828887084269612) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 125907840311429) (lf 8486529214475047567450) (lf 125907840311429) (lf 125907840311429)) (node (lf 8121032805) (lf 7305649318299359805448) (lf 8121032805) (lf 8121032805)) (lf 3391869)) (node (node (lf 15235063971) (lf 112158642372660) (lf 15235063971) (lf 15235063971)) (node (lf 981897982156300426) (lf 1130531058946473992) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 2056437) (lf 6125012668180596998164) (lf 2056437) (lf 2056437)) (lf 126453166161972))) (node (node (node (lf 1630343) (lf 1026906483658653724) (lf 1630343) (lf 1630343)) (node (lf 516143) (lf 8486484164185122619456) (lf 516143) (lf 516143)) (node (lf 8120885321) (lf 138001997414432) (lf 8120885321) (lf 8120885321)) (node (lf 3178761) (lf 127555698294888) (lf 3178761) (lf 3178761))) (node (node (lf 9731940489) (lf 981890277923356712) (lf 9731940489) (lf 9731940489)) (node (lf 11732417495893935505438) (lf 125351037157460) (lf 11732417495893935505438) (lf 11732417495893935505438)) (node (lf 6913040483) (lf 1103509465343000646) (lf 6913040483) (lf 6913040483)) (lf 3293511)) (node (node (lf 18143888236557) (lf 8486403088396713525292) (lf 18143888236557) (lf 18143888236557)) (node (lf 8486430125394151096454) (lf 123153758896224) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 7315742795) (lf 882806691161735176) (lf 7315742795) (lf 7315742795)) (lf 85770967351324)) (node (node (lf 125905692565637) (lf 119853881704500) (lf 125905692565637) (lf 125905692565637)) (node (lf 130306155323533) (lf 1130525561656688652) (lf 130306155323533) (lf 130306155323533)) (node (lf 958565) (lf 882806691967041556) (lf 958565) (lf 958565)) (lf 102261695397895))) (node (node (node (lf 352267) (lf 9150485866255372320796) (lf 352267) (lf 352267)) (node (lf 3959857203) (lf 1026930672914825288) (lf 3959857203) (lf 3959857203)) (node (lf 50033349713947) (lf 1103509463061299236) (lf 50033349713947) (lf 50033349713947)) (lf 3375389)) (node (node (lf 1220629) (lf 126450682986536) (lf 1220629) (lf 1220629)) (node (lf 106115557171377) (lf 125351439925332) (lf 106115557171377) (lf 106115557171377)) (node (lf 107598678076773038304034852) (lf 6124985639985762959368) (lf 107598678076773038304034852) (lf 107598678076773038304034852)) (lf 3490139)) (node (node (lf 2214846487) (lf 94566456410156) (lf 2214846487) (lf 2214846487)) (node (lf 44535120437257) (lf 137999716098084) (lf 44535120437257) (lf 44535120437257)) (node (lf 7315693613) (lf 666609712812425228) (lf 7315693613) (lf 7315693613)) (lf 9328820264)) (node (node (lf 57727112241189) (lf 7527172404258653405242) (lf 57727112241189) (lf 57727112241189)) (node (lf 647239) (lf 134702523645972) (lf 647239) (lf 647239)) (node (lf 1693419988264583272) (lf 999895884366594070) (lf 1693419988264583272) (lf 1693419988264583272)) (lf 1035940073810214988))))) (node (node (node (node (node (lf 548899) (lf 125353386082388) (lf 548899) (lf 548899)) (node (lf 1400875) (lf 918836585679126586) (lf 1400875) (lf 1400875)) (node (lf 13893198023) (lf 1130517865612050452) (lf 13893198023) (lf 13893198023)) (node (lf 1121531563521933496) (lf 8191291199919214952470) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 1663115) (lf 9150503880653881835548) (lf 1663115) (lf 1663115)) (node (lf 12550824083) (lf 109958277021768) (lf 12550824083) (lf 12550824083)) (node (lf 122610245066955) (lf 1130511269750145062) (lf 122610245066955) (lf 122610245066955)) (lf 3178785)) (node (node (lf 46732801187861) (lf 123151745466408) (lf 46732801187861) (lf 46732801187861)) (node (lf 1597507) (lf 126452293746772) (lf 1597507) (lf 1597507)) (node (lf 9003056068993060733092) (lf 8559955857719852957704) (lf 9003056068993060733092) (lf 9003056068993060733092)) (lf 3424613)) (node (node (lf 6375596059) (lf 8412724198492798189612) (lf 6375596059) (lf 6375596059)) (node (lf 7047028745) (lf 138002266234954) (lf 7047028745) (lf 7047028745)) (node (lf 130307430383788) (lf 828743704692031500) (lf 130307430383788) (lf 130307430383788)) (lf 126452897726504))) (node (node (node (lf 1597603) (lf 119855828156506) (lf 1597603) (lf 1597603)) (node (lf 24741897609229) (lf 1008908579568877626) (lf 24741897609229) (lf 24741897609229)) (node (lf 123709085524113) (lf 1130512368188047382) (lf 123709085524113) (lf 123709085524113)) (node (lf 2105581) (lf 114361557975072) (lf 2105581) (lf 2105581))) (node (node (lf 7527046286980976582794) (lf 1008892086894460956) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 1107989974287171734) (lf 981896874993287244) (lf 1107989974287171734) (lf 1107989974287171734)) (node (lf 69825498701915) (lf 138001461411902) (lf 69825498701915) (lf 69825498701915)) (lf 3457325)) (node (node (lf 188425) (lf 1035953265466703912) (lf 188425) (lf 188425)) (node (lf 15235375299) (lf 126450951569494) (lf 15235375299) (lf 15235375299)) (node (lf 1108013067185963174) (lf 96766150311944) (lf 1108013067185963174) (lf 1108013067185963174)) (lf 3359091)) (node (node (lf 6510092321) (lf 918844280247222324) (lf 6510092321) (lf 6510092321)) (node (lf 58829979623499) (lf 134702523547656) (lf 58829979623499) (lf 58829979623499)) (node (lf 974947) (lf 792727002301153292) (lf 974947) (lf 974947)) (lf 1116987274916986924))) (node (node (node (lf 11074183301) (lf 1117019160754192486) (lf 11074183301) (lf 11074183301)) (node (lf 8707709976289488486564) (lf 105558888316992) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 5839052823) (lf 1130525562596212762) (lf 5839052823) (lf 5839052823)) (node (lf 17248821441) (lf 891809494383247398) (lf 17248821441) (lf 17248821441))) (node (node (lf 1433759) (lf 5771788328) (lf 1433759) (lf 1433759)) (node (lf 9224227823600260169882) (lf 9150593979034708475980) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 53332689952801) (lf 1130514569895690302) (lf 53332689952801) (lf 53332689952801)) (lf 3375425)) (node (node (lf 120407060603027) (lf 94565113954348) (lf 120407060603027) (lf 120407060603027)) (node (lf 1026932878448541828) (lf 1035947769519194202) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 8121032777) (lf 792727002032717832) (lf 8121032777) (lf 8121032777)) (lf 3539325)) (node (node (lf 15235113123) (lf 126450682986548) (lf 15235113123) (lf 15235113123)) (node (lf 59928820162635) (lf 1130488178260787212) (lf 59928820162635) (lf 59928820162635)) (node (lf 2023651) (lf 96766955618324) (lf 2023651) (lf 2023651)) (lf 9329164340))) (node (node (node (lf 40134926016521) (lf 774704906270769180) (lf 40134926016521) (lf 40134926016521)) (node (lf 12819226795) (lf 1008911876761583680) (lf 12819226795) (lf 12819226795)) (node (lf 794709) (lf 127551201411104) (lf 794709) (lf 794709)) (node (lf 3162383) (lf 1044943977013116998) (lf 3162383) (lf 3162383))) (node (node (lf 14027202705) (lf 109956800512040) (lf 14027202705) (lf 14027202705)) (node (lf 12953575599) (lf 1008926169741606996) (lf 12953575599) (lf 12953575599)) (node (lf 15504023779) (lf 5460866824533992112136) (lf 15504023779) (lf 15504023779)) (lf 3457357)) (node (node (lf 1279039888305586188) (lf 918828889097732140) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 44535120453701) (lf 1117018059967381604) (lf 44535120453701) (lf 44535120453701)) (node (lf 7181262891) (lf 7674728314962298044424) (lf 7181262891) (lf 7181262891)) (lf 1026906486007955484)) (node (node (lf 1026915284114751620) (lf 123152416636980) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 8707854107422429315212) (lf 1130488178797658132) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 2023543) (lf 1044936278552674324) (lf 2023543) (lf 2023543)) (lf 105562445086784)))) (node (node (node (node (lf 1204357) (lf 123154362794070) (lf 1204357) (lf 1204357)) (node (lf 90068884478223274941366282) (lf 981886979388637242) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1712209) (lf 1130488178931875862) (lf 1712209) (lf 1712209)) (node (lf 1007723) (lf 792723704705744922) (lf 1007723) (lf 1007723))) (node (node (lf 81000833945388945089052676) (lf 1116978477548601372) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 1387172460461588500) (lf 9150566955237920948296) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 9224371956933029675162) (lf 1130525563401519142) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 3227943)) (node (node (lf 10000416900) (lf 136347495612456) (lf 10000416900) (lf 10000416900)) (node (lf 5570617411) (lf 1008926169741606998) (lf 5570617411) (lf 5570617411)) (node (lf 7047274567) (lf 828744803935240200) (lf 7047274567) (lf 7047274567)) (lf 3359083)) (node (node (lf 10671579287) (lf 1008900882987483180) (lf 10671579287) (lf 10671579287)) (node (lf 128107132035271) (lf 1130484879457419272) (lf 128107132035271) (lf 128107132035271)) (node (lf 843823) (lf 7453151215494289850380) (lf 843823) (lf 843823)) (lf 136348770959400))) (node (node (node (lf 2483101701) (lf 1035951068926492768) (lf 2483101701) (lf 2483101701)) (node (lf 1351139264859242508) (lf 1035930175990972474) (lf 1351139264859242508) (lf 1351139264859242508)) (node (lf 1008921229322158224) (lf 1103509462121775126) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 2007261) (lf 792724804888477732) (lf 2007261) (lf 2007261))) (node (node (lf 81605370723245044590002182) (lf 1035913684658733084) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 1531963) (lf 112157300260940) (lf 1531963) (lf 1531963)) (node (lf 105785658228184424395685918) (lf 138002669371472) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (lf 3473717)) (node (node (lf 270345) (lf 1117019159478976552) (lf 270345) (lf 270345)) (node (lf 55531042054213) (lf 8456585302) (lf 55531042054213) (lf 55531042054213)) (node (lf 1108012517094375590) (lf 999873890375434248) (lf 1108012517094375590) (lf 1108012517094375590)) (lf 3424633)) (node (node (lf 2885984291) (lf 109959619084340) (lf 2885984291) (lf 2885984291)) (node (lf 99740291233317385855918090) (lf 1130511267736879112) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 1007699) (lf 6051207677487115059220) (lf 1007699) (lf 1007699)) (lf 9060384820))) (node (node (node (lf 73735) (lf 136348502524010) (lf 73735) (lf 73735)) (node (lf 8707709976289488437388) (lf 105561572671552) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 6510272597) (lf 138000118136864) (lf 6510272597) (lf 6510272597)) (node (lf 3252619) (lf 891809494651682858) (lf 3252619) (lf 3252619))) (node (node (lf 1187857) (lf 7113965608) (lf 1187857) (lf 1187857)) (node (lf 12953559213) (lf 1026932873683042380) (lf 12953559213) (lf 12953559213)) (node (lf 1153045214564942032) (lf 1103490773510832196) (lf 1153045214564942032) (lf 1153045214564942032)) (lf 3522881)) (node (node (lf 6862900449933387776138) (lf 9150422824656682041388) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 98530627489893313900199942) (lf 8486529217773582450784) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 128108608659657) (lf 855780695350951944) (lf 128108608659657) (lf 128108608659657)) (lf 3506559)) (node (node (lf 29140078370853) (lf 119852807929908) (lf 29140078370853) (lf 29140078370853)) (node (lf 12249124496039062568972) (lf 1130496974353940492) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 2056403) (lf 1044916484389994516) (lf 2056403) (lf 2056403)) (lf 102263910203450))) (node (node (node (lf 900799099506311300) (lf 7379535384781250838556) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 864788446912544912) (lf 1116998269160849472) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 8120967241) (lf 138000521789476) (lf 8120967241) (lf 8120967241)) (node (lf 3293455) (lf 999907981276201030) (lf 3293455) (lf 3293455))) (node (node (lf 5570256915) (lf 981896874993221672) (lf 5570256915) (lf 5570256915)) (node (lf 864796144299262110) (lf 1117012562409111636) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 15504007331) (lf 6124949611188743929864) (lf 15504007331) (lf 15504007331)) (lf 3244369)) (node (node (lf 990878240020267148) (lf 1035922479140995116) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 5436416071) (lf 126452293779558) (lf 5436416071) (lf 5436416071)) (node (lf 7315742821) (lf 7674737322161552801800) (lf 7315742821) (lf 7315742821)) (lf 1116978478823964700)) (node (node (lf 88859811084653856798556166) (lf 1117018059967332404) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 5436465223) (lf 1103472078591655956) (lf 5436465223) (lf 5436465223)) (node (lf 8523800679) (lf 891795194289324054) (lf 8523800679) (lf 8523800679)) (lf 1035933476740448320)))) (node (node (node (node (lf 1204359) (lf 125353654517846) (lf 1204359) (lf 1204359)) (node (lf 102815948431523) (lf 102261695627322) (lf 102815948431523) (lf 102815948431523)) (node (lf 6510223433) (lf 1130493676490096662) (lf 6510223433) (lf 6510223433)) (node (lf 2056379) (lf 96768029392928) (lf 2056379) (lf 2056379))) (node (node (lf 112710479126669) (lf 1116978477548617756) (lf 112710479126669) (lf 112710479126669)) (node (lf 12416508055) (lf 1008916276150272072) (lf 12416508055) (lf 12416508055)) (node (lf 15101305051) (lf 1130511270018580522) (lf 15101305051) (lf 15101305051)) (lf 3408169)) (node (node (lf 10256777031044682629126) (lf 1035947767908483112) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 13356277955) (lf 119855223881814) (lf 13356277955) (lf 13356277955)) (node (lf 7986798663) (lf 7674521149379438624776) (lf 7986798663) (lf 7986798663)) (lf 3539307)) (node (node (lf 14966579351) (lf 1035922479409578028) (lf 14966579351) (lf 14966579351)) (node (lf 128106595131529) (lf 134699301470216) (lf 128106595131529) (lf 128106595131529)) (node (lf 8523702319) (lf 6051225687487578062860) (lf 8523702319) (lf 8523702319)) (lf 837764097751072812))) (node (node (node (lf 2483200005) (lf 123154363039840) (lf 2483200005) (lf 2483200005)) (node (lf 95119232770189) (lf 1116994970625966138) (lf 95119232770189) (lf 95119232770189)) (node (lf 6107619411) (lf 1130496975293464602) (lf 6107619411) (lf 6107619411)) (node (lf 1810621) (lf 855780697230000164) (lf 1810621) (lf 1810621))) (node (node (lf 1433745) (lf 864785690750451752) (lf 1433745) (lf 1433745)) (node (lf 32439015923739) (lf 1026932871938097228) (lf 32439015923739) (lf 32439015923739)) (node (lf 123160269373646) (lf 138001461477438) (lf 123160269373646) (lf 123160269373646)) (lf 3391803)) (node (node (lf 50031738724379) (lf 136347898544168) (lf 50031738724379) (lf 50031738724379)) (node (lf 125907840311491) (lf 1008926170412744794) (lf 125907840311491) (lf 125907840311491)) (node (lf 8121032807) (lf 792723703497785352) (lf 8121032807) (lf 8121032807)) (lf 3187075)) (node (node (lf 11208532131) (lf 1026932871938015284) (lf 11208532131) (lf 11208532131)) (node (lf 120410282221763) (lf 1130517864806744072) (lf 120410282221763) (lf 120410282221763)) (node (lf 679987) (lf 8559964871516177481748) (lf 679987) (lf 679987)) (lf 123154362794036))) (node (node (node (lf 1122439) (lf 136348771008632) (lf 1122439) (lf 1122439)) (node (lf 385067) (lf 105561572687936) (lf 385067) (lf 385067)) (node (lf 6510272585) (lf 16845832224) (lf 6510272585) (lf 6510272585)) (node (lf 3449251) (lf 111063023878218) (lf 3449251) (lf 3449251))) (node (node (lf 2214731785) (lf 981886979388424232) (lf 2214731785) (lf 2214731785)) (node (lf 35738356244527) (lf 1117004866230616140) (lf 35738356244527) (lf 35738356244527)) (node (lf 140752589668560) (lf 1130514570432561222) (lf 140752589668560) (lf 140752589668560)) (lf 3211591)) (node (node (lf 8043618172539877081226) (lf 8412580083304722071596) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 98531217821735768159698950) (lf 1035951066711900256) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 128108541542600) (lf 936845488643768328) (lf 128108541542600) (lf 128108541542600)) (lf 85771235524636)) (node (node (lf 55528894341157) (lf 8456421428) (lf 55528894341157) (lf 55528894341157)) (node (lf 121510062301381) (lf 1130512367516958732) (lf 121510062301381) (lf 121510062301381)) (node (lf 1728691) (lf 828753600833699860) (lf 1728691) (lf 1728691)) (lf 1008908580441292858))) (node (node (node (lf 1138699) (lf 9150422815860589019164) (lf 1138699) (lf 1138699)) (node (lf 105564995960976) (lf 918844283602698312) (lf 105564995960976) (lf 105564995960976)) (node (lf 1794139) (lf 1130514568150859812) (lf 1794139) (lf 1794139)) (node (lf 3195163) (lf 8560226106682844512324) (lf 3195163) (lf 3195163))) (node (node (lf 12013723795) (lf 119852807913512) (lf 12013723795) (lf 12013723795)) (node (lf 21475368992) (lf 1117015860944044116) (lf 21475368992) (lf 21475368992)) (node (lf 107598678076773038304280612) (lf 5682263782215928414216) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (lf 3359067)) (node (node (lf 990895282651824268) (lf 1008900880974135340) (lf 990895282651824268) (lf 990895282651824268)) (node (lf 4899528713) (lf 137998776573974) (lf 4899528713) (lf 4899528713)) (node (lf 893005) (lf 8560226073697495678984) (lf 893005) (lf 893005)) (lf 105562444922920)) (node (node (lf 15503515811) (lf 136347495776308) (lf 15503515811) (lf 15503515811)) (node (lf 6375989323) (lf 1130496974890811412) (lf 6375989323) (lf 6375989323)) (node (lf 2040055) (lf 828753600967917590) (lf 2040055) (lf 2040055)) (lf 109960223178824)))) (node (node (node (node (lf 1335435) (lf 9060728918) (lf 1335435) (lf 1335435)) (node (lf 837765199746654346) (lf 981886980462428218) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 123709085573321) (lf 134702523662358) (lf 123709085573321) (lf 123709085573321)) (node (lf 2056429) (lf 909818389160312864) (lf 2056429) (lf 2056429))) (node (node (lf 112711552966797) (lf 981870487788011548) (lf 112711552966797) (lf 112711552966797)) (node (lf 855785096216887446) (lf 1117002666804592712) (lf 855785096216887446) (lf 855785096216887446)) (node (lf 15101304989) (lf 1130525563669954602) (lf 15101304989) (lf 15101304989)) (lf 3309867)) (node (node (lf 1543675913) (lf 1035951066443415592) (lf 1543675913) (lf 1543675913)) (node (lf 13624729795) (lf 123153758814294) (lf 13624729795) (lf 13624729795)) (node (lf 135805324288199) (lf 6051225685288554807304) (lf 135805324288199) (lf 135805324288199)) (lf 3408241)) (node (node (lf 4362346525) (lf 1116987274044571692) (lf 4362346525) (lf 4362346525)) (node (lf 8560226109437932765320) (lf 1130494775062216712) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 202317388120144) (lf 96766418747404) (lf 202317388120144) (lf 202317388120144)) (lf 94567060389932))) (node (node (node (lf 13221568645) (lf 1117018061242564708) (lf 13221568645) (lf 13221568645)) (node (lf 130304007577741) (lf 900825485704495168) (lf 130304007577741) (lf 130304007577741)) (node (lf 5704818709) (lf 1130511268944838682) (lf 5704818709) (lf 5704818709)) (node (lf 8523604031) (lf 891813892295540772) (lf 8523604031) (lf 8523604031))) (node (node (lf 1695883) (lf 1116987273641295912) (lf 1695883) (lf 1695883)) (node (lf 9224227824150620029098) (lf 9150566957436944203852) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 122610177917086) (lf 122058139721822) (lf 122610177917086) (lf 122610177917086)) (lf 3244351)) (node (node (lf 85232590957989897477251082) (lf 94563637559340) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 1026932878649893058) (lf 1026940568922259546) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 7047258185) (lf 6272640657369000624136) (lf 7047258185) (lf 7047258185)) (lf 3416479)) (node (node (lf 11476983971) (lf 5772050484) (lf 11476983971) (lf 11476983971)) (node (lf 981896882577490058) (lf 1103463281961631756) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 2007267) (lf 6272586620770541846548) (lf 2007267) (lf 2007267)) (lf 9329000500))) (node (node (node (lf 1122313) (lf 1035913683047612444) (lf 1122313) (lf 1122313)) (node (lf 11879702699) (lf 981890278997311552) (lf 11879702699) (lf 11879702699)) (node (lf 712777) (lf 138002265882656) (lf 712777) (lf 712777)) (node (lf 3227913) (lf 1044939578966605886) (lf 3227913) (lf 3227913))) (node (node (lf 11879456909) (lf 1008911876090232872) (lf 11879456909) (lf 11879456909)) (node (lf 96114251527134608856825886) (lf 126450683002964) (lf 96114251527134608856825886) (lf 96114251527134608856825886)) (node (lf 7181475939) (lf 1130517869235929162) (lf 7181475939) (lf 7181475939)) (lf 3342663)) (node (node (lf 15944730714125) (lf 900814490588217388) (lf 15944730714125) (lf 15944730714125)) (node (lf 1035937878814244998) (lf 1117015861346893920) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 7315742763) (lf 891813890416492552) (lf 7315742763) (lf 7315742763)) (lf 85771235786780)) (node (node (lf 94569074278532) (lf 1117012562409111604) (lf 94569074278532) (lf 94569074278532)) (node (lf 8707854109071898132676) (lf 1103464382010146836) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 958549) (lf 891813891221798932) (lf 958549) (lf 958549)) (lf 102263910383674))) (node (node (node (lf 614411) (lf 900805695837372444) (lf 614411) (lf 614411)) (node (lf 1532083) (lf 109958277005384) (lf 1532083) (lf 1532083)) (node (lf 12765696389844703002698) (lf 1130496976098770982) (lf 12765696389844703002698) (lf 12765696389844703002698)) (lf 3391773)) (node (node (lf 46732801122323) (lf 7114227752) (lf 46732801122323) (lf 46732801122323)) (node (lf 141300197695665) (lf 1117018059967332436) (lf 141300197695665) (lf 141300197695665)) (node (lf 130307766132901) (lf 792714907404632072) (lf 130307766132901) (lf 130307766132901)) (lf 3277151)) (node (node (lf 4228128799) (lf 8412697176895033917484) (lf 4228128799) (lf 4228128799)) (node (lf 7047028805) (lf 137999850315814) (lf 7047028805) (lf 7047028805)) (node (lf 7315497005) (lf 6051198665889813790732) (lf 7315497005) (lf 7315497005)) (lf 9060401192)) (node (node (lf 57727112241161) (lf 900822185693216826) (lf 57727112241161) (lf 57727112241161)) (node (lf 778319) (lf 138001058529300) (lf 778319) (lf 778319)) (node (lf 141303956185273) (lf 891813891356016662) (lf 141303956185273) (lf 141303956185273)) (lf 1117004866834595916))))))
set_option maxRecDepth 524288 in
private def p26489 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x12dc25f841f09b119065ca8641181e048c61846419f862f9c02c80f10c82031c08d46419f862f9c07886410c4618843788c3503f630cc023810b02e6037c7e046f1852e30ea332c6f10d8a19927e6c05d08060c5c1ad4fcb808e043a7e4c0df047609ba7e3c26104ed028604080df047602827e2c72f0d953f0e0958c30911b06fc132822290d722344e4810310d52236080810511191a7e26084b68ca31a7c00487010ca13f0611d82729f7f17f47dec61b0e5a1cfc39e4fbb8d5e1a6639186989f73003c01c8fb782ee05527dac7190cd93ec67d88fb3982604bc5c94fb1824e04945cc4faf816a030479c4fad8c7e30b27d5c5e90bf93ea604186150c2e055c0a986230c42008c00780f303be08ec0bb4fa78e9a1be639f86f88e5f1cc43974fa58cde02ba471cc3d03d2308a320c61711b224d4311861d0c820b5416d88e306020aac486c93308da23fa467c1e91875190630b88d90c2a246449a860b121a17c425586410e9a1cfc35b88ce9f47178413e828a9f430f046634f9f844632527cec5d10b8a0aa27cdc5f1095219027ccc27d05113e5e1fc8cc683d3063c0f44eef8106185430b80f302d20552467c2b904fa233a3a4c74b0e923bba7cacc370ace310a25cc4b917293cee0768f369e57014464f8c991e76062c7954f6381ba3d8a7c9c0f31e191c8605a80bb0e413e467c88f931786056c5e34f9382c205745f34f9197da30c40af8bc89eef3ddc607817b18253e3e0bc8c4f02f605f461b81e918353e3610780af1e2a1a6a7c5c0dd00d93e260cc84be9f0f015c30a8ed119be03941c880749f0b185464d8ed119313e0e30a83bd07a60f0c016808e9f0306c428c81f49eff1ca43474f7d98362fdc08f8ba08cbf1ca432f4f7b8c2a2ed47688bb29ef318541fc83fd19163b446444f3780a202bc79b81168d6b1d2c35a43d38c2a021c76883bd17ae0f4c66c4f7782fa060c6184e979916146466b47278c2a30d462185191da231022dcc5b90c363a5c393465b8cb619027bac5db0cb63bba7b9ccd91ed233927b8c58d1edf16245a540a1808602827b6c7390d353dae0298f4e9ed3102c7a54f6782f60574057808f1ecb199c39b86609ec7020401c80a09e67185c518858b145d01be02c806f0dab188c3108039007605d2325c02d0ca601ac0f7865d000e192c36a83509e171004785468b87f20ff466b46558dbe02bc32a86708ca71a2c349864b0ca6197436e8f328c9f193c7b0c66b015d3d7e05786670cd6192c327865d0db23cce799806a9ebb0c247adc0af06a219ac7acc7290db13d5e34987010db93d56029805519113d4e0d582229ea30a546604f4f836207ba785c0810c2a3c2a7a6c30d089a0d5a7a5c615097d3d2628c83509e8f008c1114f4580a6185c0f68eff0356324413382229e8718541fc83fd1e8332b47688caa9e7f159c186847b076107a604181e89e7b3b4466d4f3b81d203b47868c369d6f00f475b4f39807601b279bc6730e5219aa79ac183030e30b2799c00106a13cc62b38c289e5f01ec03e8c369e5b010c0ef4f2b889a045a794c293192519e638c8678994b0a4c6524f2783aa2c62792cf09015d3c8e02b806c9e431ce433b4f1f849e3c760dc82229e37102425f4f198e6e1b5278bc3ef00aa061c05786670cd6192c32786eb0db21064252834e9e2b1ce43344f099e1219ba789c6170c2a3c4604181529e1f17442e2805900b60a92786c1911de93c2e1e983bc9d83021c7604f0983da3c1e32986929e0b00e40364f0381be09ca77ec693015e194c33741e98c2e185477e41e183c200440f44f0181063bf277fc1b103d93bf607a81568e430104050407380ae01ca32cc6590e413bee02e831706bd3be6009802703bd3bde01f8eaa8cb71d2432d873b8e76186a77ac6170c2a3bce04181569de3102c25f41c38382070c2ec4eef8bd23b92776c72d0d571cfc3554eeb8d960bca774c0cb09793b9e2fb85e30c8a0aac3024ee58c1a190232bc6ad05ea195c3654ee385163b1e30d8ec70d591bce39886f28def1d2c37b4ee18c2e0b04161828504393b7e39886ac9dbb128404bc09702e53b6e16886388863099410e4429885202e42184ed9801e00941a041bb837606e47674ed785823b3c04281b904ce087276ac0571da7038c0364ed1810e101c18f83c08c13190c30442c58c2e0b2c1624ecf8c2e0b1235ec7370d793b3616786388ceb01741ad451f8db61c6433a451b8a36147c2ec4ecb8aea177427e8ec98c361c1c763c7310e8106f60dd81bd0bb13b1602e840706b53b0e0438bb91d8310241e04ebf80ba18042fa83629d7b12741f24ebb8bea181a75cc49d07d13ade02b839900e13ad62c286389d67178c3044eb180ae038c0384eaf80ae0e5c0384ead899a132c31c44b9976a11ec5dc43b9810e0c641dc44b78972032425b4ea588063a92755c05701ca0e540384ea980ae100c1c8835c87730f4420083b89d4f100c1c8835a9d4b0e442174ea38c360bcc39e873f0d913a8625082d30c713a7e25086389d3b18441d385711d3711fc74cc61b0dee3a5e3a5873a9d2b176c2fe84f71d271cb4382c73f0e093a46308857f1d1f08a4746c61b0d4e1c8c3a14e8b8b0a3a2624e86389d0f18441d384849d0b107c21380cc9d071d2c3a44e8181f6054273fc5790b3d39f630884a5086e11fa73dc5790451) (q (ReplayFast.packedGroup 6 0x2fb46268f9303f63fc25f6c3ff1e2a05e4027807b015e19ac39486d900c63d2433687190dfe199c39b866116ee065406380bb0c2e40a431f902708f6326c10f9001044a2fb45ec502980f6031c05d8617192a087c800822517da2f4a813c179204713142564f83889611242dc4f4f8c2a325464d863f08f62d1a7a4c0c9018e02ec02786150c2e0e8c1e08027060e0c641118c9718fe40947c2406387fe3c540bc804f00f602bc33687190d8219ac394868f0db219a439c86e10d36199c39b866116ee065406480bb0c2a17342e290231da20ef41e0852f07860c1c7a48319081e3c2c8138c8700c62f5c0ae8f82990f01ec6438bcd00620574047406380f6013c28c8f4f06a2018c1b68f6717a9409e0278c4d18ba316c812c5191ffd3d2605d80c90c2a2ddc0ca83ff02f2013c03d80af0cd21ce434d86e10cda1c64360902307820c1c768866b0e521b648128c4d18c231741b98f48a04b407c5bb861d0c42135405d8615019206541ff8179009e01ec05786690e721a6c370866d0e321b0481183bd07863b4433387370dd6198430b90250c7e0ad416f8a31144e068c2638f830a323232812ccc9198a131c1b98418a04701ec1ff81790c2a182c30b900b190a3e7c5c28cc708f640862b38a1f041e2d2c1d783b1056e18ec811500b8c7e400e15a82e2981f185430b8c0f18b13c762b38a1e9e2b2ddc0ca901f03d6031c30a861701ae034406c8c3118b231946298bc918c240047858c4f181f317c15a856708f6287a5bbd01f200607ac0bc80c70176013c30b8c0f183230b403d900b1e2a2ddc60d8223004e06e460b81fb04b6408477e80d11e3a3072810c0c90182143428c8363184d3bf677e81ee96ef400c60c8253203e30b478a900b03d6303c03d8b7702f2013c30a860b0c2e4084614847b0ace2d2c50f863b056e304c06b80af0cd21ce434d86e1041e0ebc1d890238afe0c4c18a85b8a04307ac607807b02f2032405d804f0c2a3b441e08c27060e0c6428c8c2506da0d4436c87290cd602bc06b8c12a03f17442e28199203b065c154500b818e02ec30b81ab0362088c60d4feb8c2a0fe41fe8feaa007400c805501b8ace3252801c123016a031c62b900318a540660cc8c58a02f0d741b2806aa02706c415a9011844a0832805c1151f393f4e15a82dc9f3f031c05d8617035606c47cf4fb787b6028a5f6c02d02ba02320f5c5d10b8a07a40c882a903d6064c7f6900b1f6e0ffc5f64fb78c42187403e807900fe313c5e78c9b1f0a3c2c22684d5193a131c4084bed9fda07ac5f68123189d2fb60f5819103d205e405d804f0c2a185c8088fd3024631648098bed04aa00b407980af02aa199c0ac87370cc2023411282271f6e312a808c0d12021405612a8ca6a0272f247778beca02304c47e880d701b231845e48f0b201f159c62f4fb7836e3edc0ef500d84ae02ba805c1eb032640260918c64a00f0fe46708ed107fa336a802c56719c13ffe1b683509ffb14340fc41eb83d230740f48193185a3c540c88c2303d630647f68c1b04aa304c06b8179009e01f4057866d0e321b040bc80b5018e18fc7fdc2e11ff30bc413b41eb832207a42e885c503d60aa27f8c0c70176185c77f81ed1ea6313a7f5cc5f1da231727d8c7190d813e4e62786c318953de6178822504dd3c768008bc49e2b18541fb83fb18523b44613406180c20192637c263054101960328c5697e300240578f150c9901962e885c50252048c5ff8c2101e2016408d81950541018603081fb00be0194128825904a62f9c6378bf118e531be02f86c3192a2fc614a8fb097cf185c6378c91010a3c72032c5fb0c4618740328c530246307414a8f9280cb17ec03081fb00ca2fc4639829517cd2fc67bc812917ce0a545f88c009ef3316417d82ac80cb04b403282d50ba217140978bed05522fc60238ffc8d8706e47f540658bf601840fd8065009e2fc4625812302fe305c0f480f118662fd463d82ad05e201ec7bc86c30e0219bc1ff80ae9ef318fc1704bf580b2065c08d420384be31fa030cbf519063fec7ce80f1190a3fc431186210c2e3ffc030825504a231fc0428223002205cc08540619ffe2f345fa8ff1186a15240308065009e32147ce8c4d1ef2080a7c9c3030559080e0ae80f100b201e46418f930c2e02bc333866d0e6e1c6433086c1011a089408d80bb018e087c63f8227056a080c17146df8d8a1b7a7f8c1e91ff13e4e7c98c85030a06247f84f939f2630d40c182951831400e17d8276a003020430b8233043d3ffe5fa8041190617442e28ffb05523ff6078810e9ff70a547fccc4d024630625fac12d17e919ee36187010cf53fde7b280ae9feb1ce47f9c669015d3fc661a81e918313fbe64882b5194d3fb6042888c9fd7185c042823104413f4e08f8fd29fd30bec1544fe785260c0a7f2c2b502753f8e15a820c9fc310dc25284809fbf185c0c88fdd84c60bba7edc0c71f851a6603e820c84073eac10186990e653eae2ed8faa82a7020c31186210c2a185c130826f016a037c0a98fd99dea03cc0bb4fb78106188c31086150c2e003c02380431f6d3f5e16d82f29fab097c111488d8c2e2232356c6ad0e621b2c17b46b78e7e1ada7e9c12918253f463208fcf83d22f9a7e1c0b504ed2f9e02f8fb08c8330e47e18be70c823f0602b803b1da51bc631086150c3a) (ReplayFast.packedGroup 6 0xd6e1b2835a814f30240cc80631fda029c369c25d2085029e6048197026e0564077901703d6018c7f68f2f02f202d405d804f0c2a02bc33487390cee1a6c3709009039a3b44369901918be0ea42b383ad04220f0c0458225014e2f22369c13702b2065c80b81eb00c63fb4797815b02ba048c5f08bc501421b4a0e6c15918ba056c0ae8c0317ae028439081cd18e940260318fed20653026604903f201230b281fcc090c2a11ec8088ed1206f317c815c12318514046077900d98ba048c6134c0980c603bc7db8fed033607ac7978179009e18540ca8f3f056a09540578c090cd21ce433b869b0276000c1068213044a403466d8ed1200940360f580631fda3cbc0bc804f015e19b438c86c1202e02d4063863f207e0b7a7dbc61507fe336c1fc8ff0981305640318fed01de066c0ca8f3f04aa0ad40f58f2f02f2013c30a80af0cd219b439c87190d361b047db8cdb18ca3b440ad815d19c230245ee85670e4208941084fb79e7e095415a86150c7e0b7c7db8c5d1da2303a7dbc6210c3a185c0d184d3144d3cfe30a8cc519963b4423d8cc683373e1423d8c9e81df07ac0318fed1e5e05e402783fd01de30dc7db900c81df18540778617033604ce50f858b144503be0998f3f01de0ff40f580631fda3cbc0bc804f033640ac05790450c2a4042815cf3f01de07ac0318fed1e5e05e433487390cee04f4076902b1845066e79f83fd03d6018c7f68f2f02f2013c0cd9037015d41160cc904384ae325281bc0631fda095c819d033189d066e077819b09460664612d01902463cf20cdcf3f00c607ac0cd829318ae048c79f83fd00c6032406380c101761854616847b18520f04817831918493cfe07783fd03d6018c7f68f2f02f2013c08a81951e7a325412b80af0cd21ce437090371e7e331a81bc1eb00c63fb479783fd02f2013c0778c9504ae02bc06480c7018202ec30a8fa1878240bc18c8cc2826704cc7d0501184ae306c64f844d1626165c58b4fa19f42065403182931843315c0918c209f43056407783fd202e07ac0318fed1e5e05e40278c9518b2095c0ad815d015e30045e9866901421c8439c8c73044a193434d8fa09f5b3cbc30a86172022288c0a080ed1f59404615a8c1b193e18fc22684b081df018c0f58fed1e5e0ff40bc804f04ba02bc0778fb787fa018c0f580c9018e030405d8615207a0f048178319187d03be07781eb00c63fb479783fd02f2013c12e80af0cda1c6437f9043193a313c7db9035193e18fc26384ac9f6f03bc0f580631fda3cbc1fe8179009e097405786670e6e1bac06480bb0c2a32746278373206a327c23d84c719361064635c3c307792fde627815b17ed2f561e184188da7306c5e28c170e4207360d7901081df07ac0318fed1e5e0ff40bc804f04ba02bc33687190dfe19a439c86e10cee1854305861717aa40f48228b8119360c346279037039a40d464f863f08f60ec4511813d0962158c2ae82b301de0cce22585b8839b0c3433487390dc2193433387370da619741fe901703d6018c7f68f2f016a02ec027815902b602845fb8c6b008200bc7db80a3192e0f0c1b683ab066601ac09a81cd001141165ea903d20870ad40f580631fda3cbc1fe8179009e0974057866d0e321b0480b80b5018e09747fc82dca08302d406382729ef308347bc82dca07f0bc4137503d80c63fb40f5903b9f2a3f4281cc56707613ede05a80bb1f6d40d60318fed206940de0318fed189e07ac61b86230c422f3c0b9815d2062327c81ac1972067048c60d50318c2a18fc23d88a297ab0ff40f580631fda3cbc0bc80c9018e030405d804f0c2a0ef41e083d11e160f0c5ea8c9704ba40bc0574bd587fa07ac0318fed1e5e05e406380c1009e0954057902f187e2f540168f6718b540be33587290db20c1c013804f06da3ff41a8502da0323192815c2931841405e03190172053329465350179e86405a813c1b50366407e2bf85b88753095415a8005000e05041d48212a02f07ac0318fed1e5e324412a8179009e02bc33687190d8207ac61c806302f2314c80b8cb1032e048c60e50179fda3244805c2552015401e31f82e29ebf013c7af4fff8cda1c6436082e29fe33b446704fa180c63fb464a81eb1e5e032405d804f0c2a00bc0d78009041e0c1c2b38fa09e7b332c0cb8c229e2b3c2c6634cb7852e32da5bbced11989018e5bb819500c6334e12d825d19092fb60fd81ec80c73c545bb8195203e07ac30a8063191e332c6238bed193e0ad48038cd29e4b3cf46704cd397da327c0d881eb188e01ec0bc80c90176013c30a80af0cd219ac39c87290d361b64109856719c23b441e08cdb060e0c6428c8fff19a52fb60f58c4700f605e406480c7018202ec02786150c2e088c01381ab03720f0463d8ce103f600bc1fc8efd015e143428c866719b61cdc7a440639e2a2fb40318ff11902031c80b8f2503f62f9a80bc0c7035a2f9a792c3ff02f2013c03d8f249fe307ac61c406397da07ac0318c3897db0ffc78a81eb02f2032405d804f0c2a2fb47e88c351fe23cbc61b8f95015e159c76883c10cd61c9c620830706321ca461f86d91ffd3fc60f581790192031c06080bb009e185c11190010d86009c0d58bc7186601e401681fb015e3bf4333850d0a321cdc6208f498cba405a5f6c3ff1e2a05e4027807b015e19ac394868f00c6))) (q (q (ReplayFast.packedGroup 6 0x1ca43478257009e3e020cdc0870c2a066a604c257009e3e046464bd18c2e331417782f1035231725e2c5c50c2a3c2476885cd0a5e024c30b82b50ce718fc7ff43d38632037c1f4419b8802039c1e983c08157013c1b980870c2a12ac253834f08320c1c1e183be8127024c0558fed192a0a6c81940ab812602ac0cd826704be329a0cdc0ab1e12018c30b90110336334c12d82ef1902193e17d8c828337185404386170446009c1df83c3078210040dc821f044a171476885cd0a5e0ffc0c3807b009e02bc33387370cc23ff463583d5013e066c110c58b0b1a3ccc09b88aa8157024c30a8f091da20ffc0c3807b009e31fc64a825b0442404432780aa8443024c64a8263192102ae3398f2b18360a546494093978a024c7f682611921024e78480870c2a2f1406583c1004e094430b80ab04be0884049833381b207366048f0b195d024e11285c50c2a3c2476885cd0a5e021c1e08319077a0ffc0c386170c7e066c7858fff00f6013c05786670e6e19840438615077a0f0c09b809317a1066e310861f0c2e0fa404f900b1e2d02ae78480870c2a2f1406583c1060e0ef41e182510336073419980d101552f16784808707fe061c03d804f0c2a4044796805b1fda066c12e80af178a0ee42008c97205e0f025e2cfed04ba021c30a8c9d203202e45e242df84ba3fe416f50199fda0ffc03d8187009e0974057866d0e321b0431f8ffb1921405e2cc856d0621404604380630c2e033c06880d90156088c00c80cd080232bc8008bda9e5b0b5466985c50c2a3c2476885cd0a5e021c1ff818700f6185c31f8333043e088c01381b907820efc2008f2d201704dc7ffca350b1228c27fec02d01213cb61e18225009e02bc33387370cc217142e6852f012631ac04f8f17916616244574c6b97b62f345eb8bcb06e614640fd8f5e866718fc1ff807b030e0b54669804f015e19ac39486d90cce1cdc33085c50c2a3c2476885cd0a5e021c23c860b0c2e066c5c08c7f0a322dbc5188137056615b41888c9d015610040168c6b011d0c4602783731e2a0d5418883329e1311ec7848ffd08f63c5c64d8f0904a20ffc0c3807b009e3cb47dbc63f056a061c7ff4f179e1211ec7db4f0988f63c2464d825707fe061c03d804f1e2e3cb605780d718bd3c5e23d8f091936018c30b8f2d0cda1c643608f16a01302e413b4feb8b9a171430b8fea9e1311ec1ff818700f640247848f48a0130344656900117b13ff6663826319593fae2978e9714613ede12f8cac9ea3337c310861d0c2e135462f8a27898e289a796cf2d198d3d260278617010a22341118c8b0032009c0d581b904b631dc05781fb005e199c77e87370a1a3d2474b4f2d9e5a0bba79ac29319753cb665d82fb19593c5e0c3900a9e1302fc23d83ff030e01ec0278617111a088c64581ab0372096c63b80af03f63c2262dc3ed009e0c3462d4f15809e316e1b9835098973d4479a4c1385f63302053c04f0c2e22341118c8f037209640538c7a981f013c1fd864f17c130260688bd097c3013c36c835106da32a25e2c3bd07820f0c18381cc83d7185c04282230032188c30f8617010a087c11180cd037207aa328c04f0356001c0d883511ffa322a1e9c01b019907ae070824e839b01ec06c83731e2d029e05781fb005e19ac32f806a80c707ac05380d101b2018c5e38c451e1640f209fcbdd1e163392077cccb19922f4c23d8f148157327c5e78c9d08f63c2c64d4063814e035c03180ab0526315a055c0a701ae03445e480d918c23c2c62f80631fda313c2b386150c2e316405582b50616287c62d83a507b6281a055c0a701ae03445e480d918c23c2c62f80631fda313c2b38c53015607ac7978c59181e0ad46328197182603b40778c4b036e08ec79640ef809e00bc0d786510425029e0f5861501de029c6208ed12079029e05381eb00c63fb47978179009e185430b8c090332065c39081cd17c23b445e2813f0cee1ce43348feb015d04fe09e813f01da0ad461141cd9812066405380ef0192185430b8fb7039a0f4c7688feb9f2e0ad45118595143d0f4e62e868b07e605741e941cd9f6e018c0778c0903321c840cb80a7202e07ac7f68f2f02f2013c30a80af0cd21ce433b869b0dc207347688feb01da050415a812318b13fae6118c291fcb0ea481c41cd998a0ad40e64fb7978a30260318fed18121c8412b8f289813018c80b80ef1f6e029c0f58fed1e5e05e402780af18120a4c0ca8c20981319b438c86ff0cd21ce4370869b0cee3cbc0bc8615181204fc09e80051e620ad46628ed12072331a798c66d0e321bfc64a8c4f193e18fc8114c0982f202d405d861502b230247988cc518b23b440ad815d198e30045e9856700820ebc1e180a29e63185430b82b5039a288c50f8ed1184b18fc8024c09992a313c64f863f034212b2338c671015d2e2615a860b0c2e159c23d847d075228d41088213075a2e2431e9026814f018c30a8c090332065c39080a717c23b4461281231fd530961fc8c2897c3065c808472184ae3fb412e8c94814f029c6048197033203bc0f580631fda3cbc0bc804f0c2a02bc33487390cee1a6c3908ed1178a2f8409d800301da3cc41094be198122f140cc84a3056a30925e2c0631fda40d46274721984e326466280ed1fc9029e6048197014e3fac07780c902ba0fcc1fc83d32055) (ReplayFast.packedGroup 6 0x101466f8caf17b60c341888c9d056a159c51a81b30e721b5c328858d06a1194630b806711b106ce33b869b0dc206ca1d2c34b0b9a171430b83a5191906a630a809300c63c6c0d4437d86fa1062106c0870c2a0f0418c801b077a187c130819b019a037c75c41a98126018c30a81a907d612fa0d4c1a904aa0614049807b00c6013c30a80af0cd21ce433b869b0dc208340d98b828c7b061403d8f3a841b024c0318615041a12fa187c69b00f6001c18782130abe3a6a106c1a904aa01ec0c2804f015e19a439c86770d361b840d9869f00b619ac39486d9056a024c065840519be0dcc328820d044a32b40dac0b9019609ca0d9c2b504aa061403d860b0c2e11f41d48567075a084c3ef8211146a0f0c2bf8003035e06d40d982250c7a04ec0ac808b0b722dd45be804301511a7e1a581a904aa01ec0c2804f015e19a439c86e10d3619dc15a85cd0b8a14bc34f8a279d2e3cca34fc5c50696173429782b504aa061403d860b0c2e11f41d48567075a084c51782110afe06c40da81b30a2e2dfc2dc46878c2a0dcc34f84188353024c0d4861500c63c6a0d4c09300c606a412e8185012601ec031804f0c2a02bc335866d0e521c6436c86c1144e3fb464d868716f73fb45c48b7b19212e260318f4a96f709847f6825d0172101464e8c5b0b1a3fea513c25d030a024c34980ab144e2dea5c1cef119ad2dee04980630c2a3bc46554a2784ba0614077ccad00f603bc6404701819612fa077c04f015e19ac39486d900c6185428c8c5b097e101465740ab810a01ec02780af0126018c30b825f0d860c4410f8223044a06ac0558f6919ae19a439c864d0cce1cdc330807b009e31d45eb802f01dd02ae03d804f015e19a439c864d0cce1cdc3308701005e1c6c6458bcd061a02aa38dc04f0a3207ec77e47018cd21ce432686670e6e198403d804f18ee2f2c186802d015702ac046469384ba01ec0c2804f015e19ac39486d900c6185464d8c7f0ce61a1e7788c988ce7018c30a851918b63274337c405097d06a67b4868a826b09646404093812604d40d4813f03da332a09fc13f00f6061415a866e827f034406c813e8cdf32c430a8ed119b60ff412b804f015e19ac39486d90d1e19bc02d866d0e321b0433487390d36018c130819b19ca19cc78a850d03f206ac109859305c519ce1308257010e185418380070782084c05c858b05bd19be12b8cdb009e3e0464741a98126185409a8ed119b60ff403d8c9f0ce606a466581850cdd19ce0498c9f026a404412f8cb08cdf32c430a8ed119b6021c031825f014e066c1b98ce4826b024c09a80d718c90ee664785cd0b8a185c66d83a58a5e0cce28c8a2e8623097c80041358126338409a8ccb012607b665880630c2e098c60982ee835301ec0278617010a22341338c8f0446096c0d581b918f607ec0f686930e0219bc62580ae826b024c1fc807b009e061412e80af0cd21ce433b869b0dc204d47f68b89193d04d604983f900f60614027825d015e19a439c869b191e04d464f8567056a06c4109413581260fe403d8185009e09740578cb1010a19a439c864d0cce1cdc330809300f6013c30b825f2002087c1118bdd044a06ac01680ef9ffa02341d280ab826a0022049c0631e12024c05583330352035c06880d901de09a41888ca48353024c78480ab066640a41ff807b030e024c78480ab0666095c02780af0cd61ca436c86670e6e1bac0318261033606a41dc80630336185476886210c3a185c78b8a35144e166e2c4847986e6021c02786150ce506a60318261033601ec0c3825708f204dc15b81a9077333241498cbc8353098402780af0cce1cdc34386151da2018c5e8804f015e199c39b86870dd619ac39486d904c20ee40d485170a2a073630585890b3616e42ef8b0a83530dcc02780af0cce1cdc34386eb0cd61ca436c83b90cde1c0438d860b039a405c1aa82f1094a06a45bd43b980c6066c30b84a71e2e3324177831105e206a2199c18700f60ad45c1826106660ee25c1c05b010e018c1dc80cf01ae0364066840118c10ee612a83b88ce73c541aa8307094a2f541df43b987fe013c057866d0e321b0480341cd809e02bc33587290db2021c30a8f15060e40241e040ab81263c2405583b90ce6034406c80ef04c60732339cf09012602ac1dc80870c2a032c1e08319060e094476883ff030e01ec02780af0cd61ca436c867304c632ac6078a318a323202339c04f1e7e32148128cc28773185476882b50b8a173429786170ce502ae78480630156035c06c81cd0623066c63040ab8126095c2e286151e123b442e6852f010e0ffc0c3807b009e02bc333866b0e6e1ca433086eb0d1e2f1465580ab0622302478583b908020ef41e083c3060e2f8428c8c8718990c461ff807b030e095c02780af0cde1c0438d866b0e521b6423c860b0c2e320428c8a310b3215b415b8b83062102ae34786d9010e18540558c09077210041e083070b1a2f825e2c3ff00f6061c0498bc504ae013c057866b0e521a3c36c86670e6e1bac2e286151e123b442e6852f00c6185c0cd8c971e2e31ac7ff4a2798ba13545134c6b80f6061c12b804f015e04dc6358c829e2f185476880630c2e02ac65cccc505de0bec65c4c9798123362635c6670e6e1a1c0318c6b17a32f442638c5c9907018c30b864f990a193c1774c6b8cd6)) (q (ReplayFast.packedGroup 6 0x61402780af0cd21ce4370869b0cce1cdc33084090816032c05f80930c2e02ac1b98cd707520ebc1d5856700022812055c07b030a013c05786690e721b8434d86770cce1cdc32e85c50b9a102c2978409012602ac66b83a9069a0eaa055c0930c2a185c05582b50a322872055c07b030a013c057866b0e521b6434985190d863d7c62d81fb18ed0016207809300f6013c30a80ab000a2b045188ccb190a33140c3805d1da2331c66980af0cce19a439b87390cba19dc3708411060e0d6c09e4ac18c2a0fc41f68f2494630614055809300f6013c66980af0cda1c6437f8b7f16ea01ec0c2804f015e0e1430a8ed10cd21ce4370809300f6185c5188ac10c2a3b4433687190dfe19a439c86e1030a024c03d835917892dfe30a85cd0b8a336c297863f1ede2d1a053c0df01990016055809300f6013c30a860b017e032c1f580a719962e1466281871da2331c66980af0cce19a439b87390cc219dc34d86e108220004002800706260c540a08b7f192a0adc2b38b4b041e0ebc31d901e96ff185c188821f17a608941e48090882340e41d58c9507920c445e9413d8c2a3b44663809300f6013c310861f060e0004002830b00d604f466181ff03f605646668c730716140402580a107ca0d0a053c3eb0156024c03d804f0c2a185c0c28cd3015e19a433687390e321b8437f8a071da22dfc0538b8308222b0615a9039144618fc6704411881e188430a861f178a18fc256841107562b047c2831107c92f166708c9f07560c441e48bdc970702ac027809307d601ec0c28cd3015e281c33687190dfe2dfc05383650cd61ca434780c5060e001c1af850d03e92dfe0c283eb16eb323c1acc63f098612b2053c6151da219a439c86e1012628c4053863f16962a441ac8589168d029e0c283eb019602fc049807b014e338481c8c9e896318fc2584a318cd21ce433b86670e6e19740c2809300f6013c000800500d6050409e81fb056a103c31086150c3a13547c981a1144f2cec505c58b166d281e04986150c2e336c644863f14460ad464c86c318ea07ec48d4a0599320c4410f8bd7044a02421d4c259017202fc03d83c3078a0f246688bd70622011464c901301490d360c2807b009e00041d4806b193207ec3618c748157024c30a85cd0b8a0d2c29780ab039a3212055c0ab19a60fbc03d804f030a0d340574673a0720f2463f831117990ec631f8b46869b013c1f78373069619ac39486d90ce619a439c86e10cee06142e285cd0a5e024c30a834d010e0f041838f711e290d36207861d0c4213541f7834b012601ec1a68f151d2e16241d8434d812601ec30a8005061a0d3409e8c5f03422cd2339c34b069e0d54183830d0a2a3a5a055c34b012618542e685c501563214331c52f039b14645a3858b168902b65e98311192902ae1b983ef0696103c03d804f030a334c20680af0cd21ce433b80ad039a031404980630156046a0e6c07b030a013c057866d0e321bfc33487390cee032c05f80930262185c7d680a70d86088c2268c1703561c6c60c40ad8cd61ca436c86690e7219dc33387370dd6061405f837307de024c03d804f0c2a0d3c1aa8307000a0efc09e83c30832068428c8c4c8157061406580bf00f6185c01180e901e2088c0a0813d056a2fda049c0630c2e024c05680ab019e035c06880d918b2314c5e4826305de020463082fb080a0732055c0930c2a018c05584be8c9f04c40bd8f770536316228bc0df16f9145630a8211810e0f020e6cf0f019903be30b82108157024c20580ab1956018c0658617015a024c2058cb90157024c20280ab195e018c0658617015a024c20280ab19920bbc17d8cbc815702b40779029012603bc05582570812102c1f5807b009e17342e286170a5e32b42b381cd015e04e4108cf330b1a28d20e6c66b0e521b645188c5a81df02b4049840901de073479a8cc6839b073405582570172032c03d86170ace28d4108858d145d08462868c5b0dae09cc39c82250d3608420e6c0ef0126102405681cd198e0a6c81b41cd87d601ec0558257009e04e4057866b0e521b6415b847d18b6145428b858d039903be05680930156102406580630c2e03bc3278cc705de0bec65d464f8126171420585cd0a5e02b406580630c2e159c51785190c9d03be05680ab04ae0fac065807b009e04e4057866b0e521a3c7c08c82815702b405580ef1fda329464a40ef812602ac204840b07d617342e2852f01de04e45188f3281df03bc0d4c25b190102ae05680ab1fda3ca464a40ab81261024205840507d601ec02785cd0b8a14bc0d48a270cc602ac1888c7f04b619cc7c78654815702ac0bd8bc88cc7188430f808907920f9430b8a071416164c50241a9815a024c1f580cb00f6018c30b8139026e198c0d480ab0622325417782fb192502ae049840907d62f3c0558bcc8cc7024c20483eb1936322c055c25b015506a601683c9011e198c39c86ed0d0d02b604980630352035c0568f6918b92806202840b19b102b60d480d701a203645e4808118a61a7c15a80cf00c6017c30a85cd0b8a185c1a580ad16fa2dd42978f0b077a32341ea851906ee0e745004b7d80b6098406640ad812610240564b75869617342e286170a5e317c626856706650e9666f856707491a7e6278311179119465ed8311193902b60d480d901a202b4049804f0c2e) (ReplayFast.packedGroup 6 0x17342e2852f0352080c0c28187194e320465880050a3210245a2856719590016065804f19022f9c002851903f6194a101c003035201ec02780af040619ac394868f1f023202106c2b3194d080e00180cb00f632045f381ad0e35001606580bf19022f9c0fd8f448007024c0318615000a016c130800307d60fcc1ff83f9027e039c06688290b2a208a09fc61519ca337c10684ba800700141898003000a09847f6805b012604c403186230c42185409f82030536112c819844901ce066c0668081104605cc2b3876318be05745ec444b8892100c806444998c2048c6154203827e000c00282611fda016c049806306b2080c33982b30891080e66480e70336080c06644498c2a325464e863f01ce20a40664359940207b41ac841185660f1a1acccc908063312159c6150c2e198a0f6cc9d0806326209fc09300c6185409f835908220acc25f81ec86b304fc00280031fda024c03d804f08220acc0f684050812327466f825706b1104609f800500c6098414d80031fda024c03d804f1856306c0cd825718520d66057835506b619a2159c07b0c2a03b42268b13162e165c79b413f800600141308fed012601ec031804f027e1b4c05786690e721b84208863b00f6013c0028fed0da60aca09fc003000a3fb403d804f06b21b4c057813f19921014665413f8cd21ce43708003000a3fb4049807b0cde04fc202840906aa337a1acc003000a09847f6809300f6018c02786d3015e19a439c86e106b2104664a8cc903360d54663435980f6013c159c0af0126185430b86630cda1c6437f8003000a09847f6809300c618543058617193a2e0431f84b10336288c5a5844b0892326c15985630aba16e2001c00500060c4e0c2864e8007000c1ac80048007000c002806308220c4c3398ccb1ed23312101c203198d19ce7f6809300c6185425f83c78c2a185c66d8c9f1da20ad478e8ce0862701ec027800508221c8405786690e721b847f680930c2a182c30b83c7170a32546628ed10626331a208c003000a3fb4049807b00c6013c30a84110da602bc33487390dc218ec64a8ccb06aa12ec1068cc68c7719a439c86e1000a3fb40318615097e04fe049807b193e04fc1aa8ce08823000c00282611fda016c049807b009e185436980af0cd21ce437083c7192a0d5466380871f410f1e33687190dfe00147f680930c2a185c31f8a23095a0ad42638c4e80070014001835985260a6c6104355861a40e218ac61506a9000e0018315030a02ac2058cc4862b000c0028fed0da6024c03d804f0c2a182c30b80af0cd21ce43708359170a32546628ed10816331c66583138ace104450f8b4b075e0c4c18a82b70c760f1c2dc4359800a3fb4369807b009e02bc33687190dfe000c04986150c2e0d641d482b502650ea664f840b1931000e0028003030a060c65b8c22800700147f686d3012601ec02780af075219a439c86e10006332c2048cc7061a1042001c0051fda1b4c03d804f015e19b438c86c10cd21ce434d8677075202e413080930cde0ad40a080031ef119be7f68c9f081219b438c86c10cd61ca436c8fed16f6326a1d4c373000a024c03d804f015e19ac39486d9075232dc30a8c23089a0d5658983550b262c5a1d4c0b90126185430b83a90cc70ad431f8a22875300141309018815706140c38cca811b159c649406580c6098c30b82ef05f6315a002c063000a098c30b82ef05f60192002c0930c2a02340028f9703b22dda002c005011a33240318615015619bc66540ab800a023466480e7170a3214049807b00c6013c30a860b0c2e061c0558cd3015e19a439c869b0dc20764662805d1da2331c10180cd04be32540d8902084071854042901b1045076664286150b9a17141a58662815700140468cc9190a024c30a85cd0b8a100c3318cc4811b024c0318615011a0fac25f861507fe0ff41fc8ff116fd023604680051712024c30a85cd0b8a10142058a010cc63232046c0050126018c30a8617011a02ac6478c8d0c7e039c51188271052033415a82028157061403d804f000a023466980af0cda1c6437f86690e721b8433387370cba024c30a861701563b440ec82b5143e309451141d98c2a3b441a5805d030a01ec03183a903b23e1412f8f488753339464f80e70699076602e81850126018c30a863f105212b426081d9019a097c64e83a906ca10ba1d4c4c1012601ec00083ab078610b20ecc1310c46188407380df0ca231840b9806182ba40c2000c6151522017402785cd0b8a0c1c000836300d6149c2a88061169902ae04986150b9a171429781cd16fd02360c28005012601ec02786150c2e02fc0658cd3015e199c39b86610d1202ac503840319ca323431f8a23056a327432886c30446087c0168c790022008c0d5822503f60764046810102b2042c60340ab830a01ec02780af0cda1c6437f80930b9a17141a5852f0156323c22184b08157061403d804f015e19ac394868f019602fc04986150c2e146450e8b47056a18fc64f8f5303e9001600280ab07d62e22055c0ab190a00140318615097e024c03d840b081233146638519061a316c20886d706b71ce437040ab87e600140318615015612fa1a6c08504be033209ec087077902ae0c28005012601ec027840b0812334c05786670cd21cdc39c86eb0dc202ac6448c8b061a19cc34340ab80f6)))) (q (q (ReplayFast.packedGroup 6 0xe03186210c2a187c03380031fda098404984490312103c04383bd07820f4c5be400380ce000403186150c2e000c03280871da20f04620802502ad01960018cd300ce018c032809304be185430b808300c6055c07981e905be185430b808300c6055c07981e900023f442b383b080cb00047e88063009e310461a8c43031201fc1fc86c306223da46198bc700ca06b40fd80d10b123bf2001c06700c6185425f85c50b9a0d2c2978cd300ce0004031804f0c2a019400183a3010e0f04012830706323bd461f8c470e4e0db41fe863f06a2212c36c87290cd602bc06881331e162f1a001c5c500ce174400181ab0b8a17341a5852f0002018c6228c35188e0624073863f0a32021412f88490199000e000806519a617442e281ab01b20d2c3458001186a310c28c80028127188c31086150c2e024a0c4c0012075019e0008fd100c618540658067075e01940c48fed04ba066c0f6856708f2335c2018cde8337032c7f6844903d2185430b80bf00c6055c07483af07d6112c0cd813319ca30ac64e844d00fa3cda225c0011fa240cc2b39036889300047e88063188a066c7ca41898002019c1d780cb017e018c30a86170312112c0f48157004603cc111844908f33b440cd8cd8889731142018c40875f032c05f80011fa2018c30a8617080a10246228cdf02ae159c0118223193906262e285cd069614bc03380cb0002018c0c4819b188a3234672851903d218fc615844d16550626000806519a617442e28189035707a4154418987d6032c05f80011fa2185c61a8c431f2a01fc3618311044630cc5e381ab01a21c6a033c0cb018a02fc00080630c2a185c0c4806700ca11e412e83af03d2055c01180f303f2112c7f68001081e3f4420685210aba159c2ce8ce28abb1674650447980020624033806519a611e2033c0cb017e00047e880631ed21024033856719ad11e606580bf00c6185430b83af03d2055c01180f304461124225ced1184e047c601444980023f441d8856705bd0ec602f8f7c875f03641f580cb017e00047e8804f0c2a185c6208ed11f2a310c3618311043e01fc6198bc7044a02bc01783c91eca024216fcc29023e30120c4cfcf03110ac60f48f9c841b146463f418981b20fac05c80cb00023f44027860b16f209740c48fed1e5e30dc7ca85650abe10240328c47015e18fc333866b0cda1cdc39487190dd61b6436086ff0b360b7c25882b11f050626000825d06e60d2c06c83eb1fa218542e685c50a5e30d428c820d1f2a1024623818907610836000804f0d860c446198bc703f6192a0c4c001186a14641a585c50b9a14bc12e80d9081e0fac0278065081a311c31f884b015e199c33587370e521bac36c8478827f096463f409381063c4c0ab801701e6024c066413381ae0364630409381be05da033c00100c6185430b8c4119323d1c0ab40658312063461681e9188d000e027807f0caa316a000c00101ae314c001800101ae0192001c00101ae314c000800301ae3162001c0630126000406880d90006019c130819b0266033c30a8617056a287c3ea8b7d080a0acc80240678266018c049800101a203640018615027e2f4c6428f0b198e159c10189190266018c049800101a203640018bd31e16331c2b3861500ce07fc546838f1999080e64286150b9a17142978cc50a322d1209fc1330126000406b86150c2e0ad450f813f1da2403a0f5c725039b1b4436782f6827f185c30a809302660ad42e685c50a5e287430a80930c2e287c2c98a228267000406b8c530002034406b869e800718542e685c50c2e32bc6648651056a0acc50f8a2319ca159c2c98cdf143a3b44204813f0a5d00060018f430001001630a8f2480030004001809300c618546578133194a32040e68cab000a100c0f58c910ace24640ff8cb5071e01a454641eb84ce07aa0e6cca51902188c30a85cd0b8a187c30b834b0a3214bc5a28a1d122e07ec0e682070ace082c65689811e16092a0e6cc9104ce2f9a099c001000632bc049807b009e329c0c2825d015e19a433687390e3219dc34d86e10dfe04cc6558005039a3fb47f28c90839b100c65381850126018c5c48cb1041a18fc64884ad03d6130405b86151696100c2e685c5085e16241c78527168d04ce0018ca7030a000404981cd1fda04ca0e6ccaf089210145c4413384063242000c3f30001001630a8f40800300140018001194a32ac0d4807b00c6013c6408133015e061c7b48cb08267013c30b86690cd61ce439486e10d1e04cc648808504ce088c5f381ab17d904ce30a8ed1195a024c03d856720720ebc48c830b03fe104c6548cb507162a32000c003000a024c30a8ca7195604cc7688085111a32b40e68b891962061403d804f04ba02bc33687190dfe19a439c86e10cce1cdc32e80930c7e12b420b841500020eaa0e6c003010a2234640820704ba0614049807b009e185430b80cb0816088c5f38cb1035607ec31f8f6f1df9001600180930c2a17342e2834b000a329429781cd190100160028fed0126000c09940058006001404980630c2a12fc224c34b0b8a17342978615194e320465883138c7e14645a3420380f6013c0019015015e19a439c8677040e024c03186150c2e3fbc3e9814101d203b408d8c1c800b000c04980051fda3294099c6150c2e3fbc099400586e60d2c00180930c2a) (q (ReplayFast.packedGroup 6 0x69401c80dd097e014c0008ba500ae10142058caf195601bc18685190cd61ca436c807106ca0d420d2c6150e02062604286230c3e185c78f821e827f04d40c2807b0c2a11ec31f8a63034e069425680af1f6a1bfa099c005026a185430b8133190232447f78f430fba28d450f863f036632c439c868d1ed23e046554115872201c2056c66d015d01be1f680af01b6314a030c0011749001630b80050176031c0bc8061187a310c61a807f00a6096418386c30622087c11183f918662f1c1128011006601bc04980d3186101be0008b9507960f2461f8eab188901860028179018e02ec00085cd0b8a185c03d811500c22eac64280531f3e334c7cb806f192a02b4361822318e6009c1998527199a3aa428881fd1992035477e406f80c2001466381150ba217142b382a9016a065c03140618ba21714154806100022ed408a8005018e02ec30b819719c218fc03782b50312326a037cce100022ed47a8840f1f0d01862e885c5055204541a58005016a031c05d8617032e04fc0cd839100de07b40088039044601820f6c0b5018201c2030c061056a104430b847b18ca2f742b3815d10e901865e78c4f00c2327a0cdc0010c46188425c8bb917320acc5d0831102e601845c5413f800a065c08a813f0335076623d82b2827f032405a80c1027d066e30e862109aa000430a84b917722edc5cc863f098e2cea09fc5cd0b8a01b403a80130726149c1b1413989b212da08ac07b000a05e47aa868b19a604e46638c85198a3e7c1868519022a308c076813f0ace325405686c318e600cc004864d0e7219a436b80af1e9a034c816413f8b8a3214662851900022eac2e6852f0c46188430b8203145e04dc4558faf02e104566428cc50a3217142e6852f0c46188430a81151e7a316423d82030ace3254056831102ba05cc44e41398b8a00142e8813905523a5c2e285cd0a5e188c3108615032e338431f8feb168e0ad409b8c9b115e0c440b941398b8a17441548005018e02ec30b819703b20c3c0c4813f193d0016002800103da2e52002c005000207b45d5400580f6185c002808504be088c00c821f044a0c44361818503360c4c0f681388667038c00c8011072601c209cc00102722ed2189c0e7080603320f6c005010a185c12f81898312088a09cc00107f22e7c02981388337061403d868b1eaa185c002808504be088c00c821f044a0c4436181ed05be06240cd42df81ce101406641ed8c2e0014042825f044607640c4c0e3031107662e285cd0a5e000430a8b9f176612e41898bb88337000409c8bb483130064008806c827300045cf8bb7173a2e2c12c803307920354049cff7012100162e685c50c2e001418381850156331c6428c951ed2159c2978cc50406146409c8a2e80c700045d5834b00ba185479f81d9072201c401d80390daa3e4444f40058ba217141548093060e07b40c48f6906960b7c07180630c2a00146638c591e7e159c0ec839100de066c44f815d17a507666658c590c42185430e84d51992131c59b40059ed20d2c1838f2f056a07646458c5f000a014c1ff863f1ea23edc1c880af0336034c5ec41d9856a3da41a586150c2e0fe42b387dd143e11ec0d98c650e7219a405780d301b62f747b98391033506262e285cd0a5e0b7c07180590c2e06246638c85198a076428c8567145e04dc45586d500d9062630a82b506663fac31f81888667185425f830f856a185c2b38a350c7e0ee2183cf950c8108362b380ee83db024c16f83eb017201640318f2f0c2a17342e2860b0c2e0c1c2518f69080a3d5429781ed198e2e1c6458cd7041a0ad428c80af143a19a433587390e520c3c36c835106ca01d20f6c5c50b9a3cbc04982df060e3da42978f55080a128c1f580b900c6185c1998c85198a07b41868519015e159c3358203145e1ca409b86d911560d441b2806e8667185430b82b506b20ccc78e4359874a3dca199c2b50b8a17342978f5507d6185c2b381b3145e1ce433480af01b6313428c8c5c860f0c1c1a584030666331c67082b50c7e3d42199c61d0c4213541f580630666332c6478c6519ca0f1c02980db1fea06ca199c61508f60d641598c59098e159c59b4307860e331c67082b50c7e3faa183c30719960ad42b383b8860f11ec159856704050b7e00086150b9a171430b8b9f17562ed415a8567143e12e47b4852f06662eca106ccdf01b6317a0f6ccc901b631620d5c0011732036c5db413f8b9a171464c852f041a3d3a049cc9b07f231fc02980011742038c61b805900c63cbc6278093027e02bc0698f05179d066e01c80e300b201c209fc615097e0fe464f847b1e61024e6278c9b07f231fc02980630b9a171404980af01b632740f684050806083464f852f1e9d024e1fc8c7f00a619ac39486d90126327c1d48405061a083464e836f06a1024e33687190dfe313c1fc8c950c7e11ec811406380c609541298c8480c704fc64a400388f63302000cfcf0006018c1498001187501967ef82fb0549018e7e780650006000403185d10b8a185c13182ef05f6233c15240038006024c30a808700c6185c0cd806502ae03cc60e811f17f5066e00081e91871062625f8ce08127000c0008fd101263fb4099ccad0ace3242049c00305620192033d015192101960008c388007000403186150c2e000c61e88e30106055c079811f1801) (ReplayFast.packedGroup 6 0xa9e078811a853f0a7c2e582a681273d5c1a8407980f2024a329c0531df91946306865a8c9f034c7b3400980a60022326c07d1fc50df606c837c8c9701fc81c44b187fe12c231ec2590c79190602a8f8087ef0fdc7a6463b8c1a3dd230dc5e31d7d182e30b8ed68627017418946098c2a3b0a035c04f00d515a6307856889071844241447f8c2211fa27cc5dd09f113ee2ee84fa827701ec09d409180f20242107c07d041d050603d814086a701541a9435180aa0d421a7c055069d0d5e02a835683e3014c0f841f580a607d20f7c05303dd07ce02981f2822f014408b43ab80fe0eaa047c079011d0a362f0828c85171784145428f8bc20a3a220c5df08810a262f08288842701f410945fd8bb617f2242c6110909120630884808577184c15d42b98c260ae227ec5dd09f913d62ee84f489ef177427b460780b23ce2302c7310e0d123e39f848e8c071cfc35146018e7e19fa2dec6d10d9d166e36886ba8b2f1b4435945958da21aa22b2c6d10d09157e38186fc8abb1c0c37a450b8e061ba2284c7030d05141e39187128a0b1c8c37345038e461c2225cc74b0e1d12b6362871c892b1c6437f44938e8e186a248c7450c35123e39e861a891b1d0c30d447d8e82186a23cc0dd00723c8a225c5e11f3111263088fe0886318347cd4411810a10c21e9c5e30c110f1e2f18eba8783017475343bf81ca3a92054c0810151029604080a4877b179428243bb810e0eea1dcc087077d07e602d81f884470214111421b810a086a10ec08504390b0630b82c08763178c30043af8c2a123a1d6c61509210ea630a8492874b1854246435d80ba0d7203ac05700e9028e04080a28237016408d436d8bca140a1b1c5e50a150d862f2850686bf1794284407180ae01c21acc5e30c050d562f186068697178c30242c78c2e0b1a161c61705850afe30b82be8667020c7404151810605420a7c083029d05560418154862b185424a431180ba0d7a187c05d06c1000e1d18002827f021409f430780023dea170c31f1d890b7e01e8eb08567039475b42b180022eda110c0011769087e0008bb2841b00045d7420380022e820f6c001173d07660008b9c836700045cc41a580022e2a0cdc001172905be0008baa82db00045de41578b0218e20a9c6af01df1c8c35340af82de18dc0b6408d8b0a091a032c647059e3a2a01bc05d06c5001e12c8053030a3f4c0038efe801309640c282b51dfe0b8c003c68f0e521afa001c0050ba2171400181e900c9000e00282d50c4618842de86150ba21714305861d00123c3c1528195006e038c0468085062204fc0b980111e7201c40038f910c0a1bc40018641110a227c45988b108f615dc7ba4003815e000c61d40af8c2a162c451408d806e00142e285d100120a940ca8f0f0b9a02bc04680ef1ed214bc32086230c4205cc07186151e723e4444f8221116504562c68b4481df1904311862102e6038c78786151e723e44001889e815f3c3c01c8f8a81571b14372408d8012023201bc1390013001430b826305f63f0c17740078c42187c1f28eab07cd0016003800500c2002401b406d83d2307201bc0ef00ae188c310806d1f1602d4055400981e63ebc77a4007822a00140038001175603bc02d8ed2800f045402d8005000e038c077806c800f04541308fed000a00045da8ba1000e039c13b83f904aa00040f48b9300a22e640bf807f001202bc08e80d3171e3bbc5c5400780023fb45d0856707f209540f48b9300a22e640bf807f04c22edc0d580af0cd21ce434d86e10012054c112820f000e06bc1d68b9d07923f245c540098cda1c6436086690e72193412a800103d22e4c0288b9902fe01fc04186150c2e0bc4170863f1772064c7b481571f522ecc07480f3173a0c345c781af006e002209fc6171fa904e60008ba8822b0ac400240ef8076020c31186210c2a185c7dc40ab82ee3c4a031c1d51d29001603180051fda0c1a031c063194e018c6568063000a016c03080ef01ca04e415a80ab022a0014031806101de04e415a80ab056a039402d85cd0b8a01c41cc8525041904e67f68c9081df00140318fed0c3a03bc3108615027103be64881d9196102ae31086150c3e185c01d80390daa00fc7c883e710e621d41d3887080c700140008063027e2eaa031c0050002018c09f8bb480c7018c0028fed1e5e04fc0c28fed0da6098402d80010c2a185c5d08b9907f2159c15a87df143e1f740d987390cd21b5c05780cf0356034c16f8b8b032e2e4c0558bb300023fb45d082b50ace09840778521177a185c2de85cd0c3e236413985410476141451440ab87f20c3430b87dd146a1634223835680c700147f68f2f00b6000430a80ab03362eac6638c9518b2332c07183f708f61b4c2b3882100c633141aa86e30dc21ca439c86d90cd202bc0698bd3007201c41b284430629066e0cd8ce10c7e00147f68c9b18be00045da86230c42187c0d2806f17b205cc1268c7702ba089c433419b800a04fc0cd41a581c6016c782413f8c4601bc07182611fda016c30f82731e0a0932037c03d1da900160378005187101be002806f194d04d602b803d00e104ce23e85b880df0014656806f0ba2171480e861d0c4600141818c8118a63d0c6588053027d01be0028cad000a04cc30e8623060604d40c2807b000218545d28c8118a63d0c029813f1962))) (q (q (ReplayFast.packedGroup 6 0x17402b821a86eb03140608f4a85f3017402b87951d5a0bf410dcd5b06ea354a089c36517ae0f641ed83d117662f245ea84cd0996030402e805b00b2015c10d8a1d0f2a3ab417c82fd0226353c6a98d411a4e34346aa8cf11a46111c1fa80d30c791e5602b8bcf00c1086e5e4836517ae0f641e88bb317aa005c0058bd91d5a086c166810a84372f241b28bd707b22ecc5ea83d117b23ab4061868700322ee41ed8057002e002c08882d304362f6c3ce87970f2a1e942ef86131f4615b47634bdb99e234dc1138d4697b3030c060861705de00125ebc01b001617941a24bd586ca030c02e80571ae20dbc1b48d751ad22f4c26986470d0e35625e9c01b00160f5c1a04bd187b210aa5e7c0c500b6015c00d85150007000c1104bcd829209fc1604bb397660e84419846910052f2e2d5828a9793015c02e8bc91a0a01640938db496ff0d945bf4bc986ee015c02c8bc799ea049467c4bc58bf214ba5d9c4c117652ef627383bc8c9f01ec3274bb98a020fda5dbc6ab051d14a629685c70a512ece1d08bb2976b017402c8def023e372a5d9c46f08ae206a5d7c585013e0fa2457c6ab051120ae0ae8cf6902b2054676815f1a3920560b0815b19d5201e0eb857d09f91ede32b8fa28f6717dc15588ae8f070794322c5830c710e863c18ee70c8a103c02e8057001600643f487b30742201c298855303ca2eba3d9c7b708b61eca403c40f00ba015c1d085531056201c2278814975f075405980c304ee103c02e8057073a0ca46368eca97531b2417b47838f061dec227877e97431c943fbc875051119165d086448fd31fa440784710fed1fa622d845f0ff1191602c87e91c0e191402c80c30d0e37f2322c2ab0c891fa63f4812717512eae3438e649753017402c80571a32111c6b847e98c8a203c5d482ab0fd2015c0d38d2e97531914155880f0fd2049c02c81a71be119165d08644974b111c3fb46459ce217dc061834b0c8a1a1c72d4ba1818a030425e4b9f823a343a5cecb9d024604a46d94b9d9b92047c6f64b99802e002c0874b958a3239ba5c9c5bd0ea11ba616986e8971f030c0598276971707fc70d4b8985920c0a5c3c05d00b2015c6ff8d5f024638925c2c1fb1c692e0e2c183629703017472a4b7f818a02cc21747d58c621f525bdc223043a2de613f8b7785960b025bac30906d20d3a06ec03901b92d1e290872a95830b3474f416b84a607d206ec0dd00e1044e0b58112946b0e8c1d646fb8a0e1bea375c2c90dd521a64348101020a2222434c86902062712518ca2f0eaa04143ae4a2f820604043d74a1d8c2e0b2431c4a078c8e3b32502c03b00e5280626f84f489ab127c26a48e38e3e167a46cc6350c6605cc0b88041014922ae27388aa88ff129c23f48cf83961eee2f087ba919b211c29d878e916717d4457c64506b122ae2a7836c9147108426c488d874e39f2442c4a107c91d260408085049609142c1874890eb140c357487185a21cfa433c0fd02e9212e6e0815d1afd1eee763844a8f0b1eec0e781d70f091eee3b981d10f7521162ed88449093137c27b4763810a1d8c424815d02be3712424c763010202146c1815b1b3921167de85490bf920a62a084f6904f0e9c23f48239046040c08087b090471d5c082875e90430e9c2b447dd8a821e3a3eac69f04991f4e246850309e91d8e04080850106366470581611b7d1d2e12580bd016209da3a4c00d003e07923a3c53d09ed1d1621783e48e8709f47714741894e120239fc0810106127c0b9473d817a02c4139473984ca06fc0fc473784c21caa399c045014907160e281c70bb11cc62ec81c71d9d1cae0db81f88e5312f405a842c86af0fe4186851906ad1c9e12f82728e4b15d437047238e921caa390c43509011c7629e84fd1d2617f227dc4df09f51c6e38480cd01063b3a38cc3c9078a362a389c6590e651c3e7d384808e13021413380cc8e0f14040f24703809600a2380c4ed0dff17e42ec40a986be16042c180a88dfb032c05c81f9002201c21aec40706b91bd616a8207057d0af617782bd0d0909e606f80a484e309e405b82708de33b7c36546eb85ca09fc15f46e98942027c0bb46e78dca23442a089ee8dcb152429e88cc8dc3137427b411381e6053a086c113001e043236cc5df09190d261a4884a86bb0c7c1ae43498b16211219fc33f00260d2236ac48d0cb2167a369c55d09211b46306848e8d9f123428385688637174c1de836d00960c6c1a046b98d723b7c7d146c585aa0b02361c49b02920eba360c4eb0051120e25384828d7f13ac27480288d770b2c31c4165820e059215dc73b04fa1ad415d46b384fa0aea354c4df0ad11a9e21a84848d4712641d4451f827a084418c8eb887ef011c0f2411780a211341fb851f022d1a7e2f281e48d37127c0bb469386ee0e04730468f8b0a0f9a199c4890665135e26b862909a11a2e0718689807e3aba048c0d5006a0f3404843238082043a190c32306421762124c23f04911a1e07382768d0b0bbc166868482770ad40c2813a8d0b09fc76746838992106233fc40b006d19de01381e48ce7100c33a42438d920bca120c243048218e218bc3170ce919be18b80368cdb0c5c1ae43dd807a3c8a124c3dd014909161248635048919ae2ba848e8cd30c5c1a24667892616f417a431d863a0c6c2ec466380763c8a32dcfaf0235) (ReplayFast.packedGroup 6 0x1b061b183bd067a1b02626c875051d312e2a18902988f0b3424c8149075e174c2eb860b06be0f540b94c458baa182a621c1cb077931062298469150930fe4f489d5086227ea5e4cbc916b527964f5859313c92e0624d82cd1701086e10d8492987b114c2328b18927b15cc2b8893c98772dfc166814902e530de164827f05ca0b0261ac1a30ccd274622989d098670b5417945af88020eea2aec6b10b2e157424985af088130c65d78440985b17c43284c2b8c1e137c2b78c299d9213da35dc6170d75309e2f884ab0ca13096108840107d1214e2ed85dd13dd206640c84a910a5308e12f82228d6704c43594c21804a004c08744238846033260ec5e30c8618e25d5c45915b91d0e2f68b248d5315bc354470b81fa04c40ba46fb8c2617843a145a38aba1c2a2d0cbab0b42168c2b486fb09092eae39d86cf0dee2eaa60dce990d4d06e60e381b90779303e60789c89833114c2348a86982f114c58d48ab867222aa609c18f01ea05425e7c60d179d303e2c589cc9797123c23e872d1dbe2f2c2fe4c0986521102603c4ab1635137626e85330aea1f4a13ac54d04e91b4e3698440980b137c3d24b038b1a2c0a601cedf051d11be22c846f14f1300621a847e80c7150c0314bfb802607925fbc5bb0c712fb600c80c304452f9e2c48b0697c306e41af4bdd8a5e149c2a8867497b3105c55044cf8842133a5ebc463089e2a1a19dc33b07d12f564fc843113a52f4e19e81dd06bd2f462ed85df13952f3e247872d1f552f262278b2c8d9f183c36747f582261fd25dcc1a302c5099622b8ae0837f06fc1328222976b0e3c5d9c52f0aa92ec62318465089e2a225d7c5b705150aee30982ba975b15d45b34ba188ca113c4ea4b8b8c1a183c4fc4b878a662e8217fc3fb05fd1f5631687d48e532e2c711418b880a1ca208bc18b022d203e12a90028f4b15d440747258ade1e92326c2550c9912c60c684b08c83095c320460989362e1a208c3ed082114762508bae89f715bc27d43498a661c92124c0e104910006000860880ff01ec30a807f18863b44620807d186e3fb461a85cd0b8a0d220aac6150c2e05540128f11019208440c8800489971474265433383260cca5bfcb7f014a0044009821d01960eea5d5c5b309092e1e0a483ac970305241d785d71d9d2dfe05b80b9043a009c1dd43498a3214bc1a44a9b83ae08b2414c6a51dbe16542f082890b62124a40dc27f0541203e0ea882884571c5c2ca822a8dc314d40e8857d0dc1200e011800f03c91fa62eb82a486a70c241a9416b836205aa3d2c33109f51e7e2b685770aea2b2a3cec57912e11e5e2f985ed0be22dc206ac53f01a91c4e3898a9d0b122a82389c58d0b162a6a349c5f90c7b139c292454781aa2a642a488e881ab152c2a3892880f303541f9807889a3176418e84cd89de00a2208c30b078a0eaa193c1bf08210a660438059053a0a640e185d9064e00a2265c5c70b7e17342e981c304c207e2222c45508b6118457b42ff80f6015422181870caa2dd217cc2f91006116440042f988ca114c40741f18a3207c2089c2f902260ddc02c80571f660d941b783691a2e344417f8d0c87b3077c1af43d78c861362089c12102250bfe1ec8bd7018a030c0598687085610bc13983d7140d0be617c811305fe03f45da43418aea124a17fc2f90252044a17cc11300ae017402c8d13023a34aa13ac4e706d9086e2cb828e8227044c1b2801b00160be424e849f0682005c005811100ba015c10d8d05070237a210dc37706d2340a089c11304ea086c26584450946015c1b7844309a20bfc407444580ba015c25180591ade344c261844509a2203a265c05d06ee18f210dc21b06ee09d402e80591bf6044c13a821b09962dfc2518365018a02cc02e8ddb0d2613341c384451cce1c4c21547238bfa3bb414544cb843609d41bb8b80843709d402b8d4d16fe044c26582750436017402b8d5301660d94062842b0946133402b844306d23544389c40f00ae00645eb83d917720f6c127879f0e26018431c47138a6217fc40d881f1cfe1c4c7d544cd8c56134a265c27500ae33fa17fc4c51a5909d602c805705fe09d402e805906ee049c6ff42ff8226132c17f8b8e8997128c26982f986ca1fa2089c11306ee0be217ec1b10ca50be65d98113099a0d9402e82fd07020e1417c8e7284a7094c7b542fd85fa2e1a1ecc0c501662f4217ec11307022ecc39184cb099a00041b280c5018602cc02e842b07b2333c349868705fa3ad413943d981660d94062842b17662f240898723099613345eb83d9000218e400b800b0f2e0b44085479780ba01645c781271bf51c8e266836500ba0e041c28e751cf22f4c26944cd8186017432383770e4613345d5472380ba2e3c31ec3851cc5044e5d9836500ba015c089863d1ade0dec6b282f90c8e2e3c6a9463d80ae0d941b783691ace0be43238b8f1aad0dd63918faa85f3136400d800b093a0d02089c05900ae044c13acd0f024a34a2089c365018a02cc2158bb317922f54089827500ba015c5d88369175909d626684cb06ea030c02e805704ea0be47568d5305fa1a1a17cc05700ba030c059858504e6354a13ac0c30166015c1b482750c7216141398d5084eb015c06180b305f20b4c16882751aa10be600b800b0215044e5d98bd507b20d945eb811305f2030c05982770437)) (q (ReplayFast.packedGroup 6 0x290c2c58aa990622d740dd854d197906ee2508581059a311419c833d08de06ea521c1b9189e052452181310bc230044b284910abe301c554858b15cd0cd613a833508792b9e5648ce516752aa65738aa91d0e10dc56d4c078bc2290c4b284910abe2bd459b8b5d086a301a600c149148617840dc8d23180215b424984910b2a157c62d8149152a16040988083106e263c59d8c470d4e16242b38b591cf615346214c5b8b1630060a48a430262178459b898b16ba299c21a85790922157c62d8480907316345ab854d03ee149a0dcc1b91072272c5d089e8907320e40dc8465181d26e61668bb111b202e425e4839937206e64b18149186e06e4600883898e718343078b7298032f242278b310b162cb25e4cb09149f162c586483983722d6c2c58b5e81ff03fc5f841b9859a258c24d81b90bca185c5c084a30c9218e441c8bc905aa11944b385e10c762c2c66b8a4e97930b340a48bb1058602147748ee090730b340a485e112ca2f2441c8a6916ba183c75182d51dc202dc46c4bc992ca052424d82cd0c1a18ec16a82c104f6336407e81709703052424d8b8107592746307848e92c7258c4e889df1382114c4e749d192c627444e581b9137627a45e8843513ee33c474e49d18372258c5e889b919ee2744232894713620e9c248855f18e526f60988e991379274623289c8937327444e149698b16279a4b1c1b912c625a459c8aef089e2c524b4c9b9179210d42f08c77089e334c4b484910abe2aec1d38c01166131de5638b5f192a3a72390cc770e412c3e4cd827f05820b5477285ab0512073c49949b999a617844b484910abe2bdc5848ab1074e31ea4b1c963137211945874d2f8c4e0d8a587c9b908b22b624dccae708a62c3a4b1c1b912c611944dc4d2b83960d8255ac4e706c126e613f86110bc22594248855f182e10d41668ab5074e3a1c0988ecf040e1b3c2d385b5059a178423e872f0bfa336429880fd13722b1255ac4531569301e603848098ef131417b49639a56348c4b186110bc20b3469783a718ee1784166847e9a5f09fc30885e1161617a425384910ca2157c16a82c1026211245704d2b9a562aca696c1a705ed34ae2c58aae9a472be42c58af492c7258c2bf857112e1258e557857312c5347674c8720937318cc0b84947927a26e44a349bd8e821a9c4de83a713f1339621a8e86948718443078b36947b28f41958a42958b156430583bc8dff179427386fe851b183c1464741886a1d024b2cac50ae215cc4b24ac5958a15fc4c54cdf8b620a22623c4eb09d2337a0ddc2cd0ab216041b683bd066e06ec66f479d8ada1e725f0c6110c1e2bb254ac4a10b02004c04d833d18491d165818b0a8ab317542758c9087b3043c67241b9859a0f640a48745176212842c084bd017e03141da840b152a1a8c19b8339067a17242e985d7087600a47678327037214bc2ac4bb18176322a54ac405076a0f7a3a2c581188e1822237c081010e02c405f874487b30f6419c846e802b020c00a8ce088df2a545d8846f17c113466648cdf002e10f42684cc9804610f46644d13850a0afa620c0190392086406644d18bca134402d805d0a5d2a566898c411529344e56d8af708ba29ea687c083003e324254aca9508a22c725f0cae308ae2a021ecc58107b215a432484a10b023094040809b0dd62f84061821919bd0f66013801309d20f62681c9df08b2273a67bc6110c1e2772678c4a513a933b620484bc99d733ac4f084a513ad33ae25484a7139d3396166817099c70afc181825f1e0526e62bf89b899c30b0416180850509337e16682850052336e0a28c90850b0a14143802899b317847714cd78c1e3a8a669c6110c1e2d22612cc2507cd3346070842e999f0bcc5334ccd8e761bdc7434ccb874e11fa664c5e50c2e0a1427585d8996f15b465b4baf975e120265cc56d197125a666485710ae625a2664c99b0afe2b52663c54d06a9259e2b68966998b04c41604cc38a9a2cd263fc2e504fe31fa65ac1cf051131161b68c4506c5322e06381991dc122ae2c589748b67160445545698bca1604560448385aa219a23fc60f0e761bdc2468507094e120c23f81310b6616a42b48651040e322a433c5f704fe0b3465a428d8c1a18445a5422d8bc211f42468edf01de0a34116808910cd33062478ba8997b16345ab4cbb85aa3a8a5c0c49b170230ec2c08c46997315e44cd4cb78af2267265ac2c1057e050c0a2832718fd134630b8029050a1342658c3190771259e2bb857912cd32b62bc8575132132867d588079d2a1cb42da88ae8e3b075c29e85790e3a201c64fc5ab0fed32762188b12993706840b14c998bc21a042b28edf092616c41454c9783ae075445f4c958956129c58e4c93864e0afa646c5d30b923232648cecf0582099c10e4c8f83ae22f2646c1f70a5d322e16a82c29913073c4924c8784fe0bac15f4c8588b22b82362c1310d89320e2f1861704fe17dc2ec4be197c2087263fc11b055131ee73e8ae298f309fc1634c778922157c73e8ae498eb10dc5714c739cfa26fa636c57d091d22de0eb81d5116d31ae7648a0097c313ac5f04c5f8b2e317a560c617158131962b9849098c3074474a4c5f8b560a2262ec453163d30ae0eb8c2a98b718fc7514c598b7616fc2924c57840e1baa627c27f0dd60b942fb82ab064e0a82460c1d51181) (ReplayFast.packedGroup 6 0x75c73d45ab89061c843518449109231cc2d546c38bba332c39281d713bd16ae2ee82cd1d9e081c247874d05820b5421884a1162a129c32885ab045a30fa224c8490bba31cc39d86f70926165416689fb169a075c22486a782621d3c353444990923b3c10384488d47120c42485dd18e60b340a486c305821a8c16a899f091e1d34218897a8d87175c36146a3890631cc2ee8849092616540a482cd1d9e081c351844913ed1a8e0a482cd1d9e081c16082d5090621242ee8c730e4211f4379849b1276025c4b48171094603f42278abb066219442d48440812f120c6398849059a343c0a482c11d9e081c648893b038e0c9c16a860b0936177404b82ed18820ed435186090946102c6468593185a2ca249dc5dd13f6075c74746038c061b22424c57d0ade266a390c4831612137c3908af7161a177463982cd10922bbc23f813315c521262418b0d13960b340a4897316121774615853104fe3b3c6488593064e071c58285f90a4d20c65798453163113ee0eb84fb087e0a3a390c57d0ade25c238dc5ed1d291c5e07786a1840e08a2241cc4f0e4204543508b51130e15cc3078a6513c617842418ea28d43313c39087170d422d7459b8b1b0be212ac43382d51dca1d442de8cce8d43266439087171636126c0a4898b13ce075c2be8831059a2d7442485f10bae3b3c160820704ce0b5404b82290d423a0c1768ee50e36128c49d498984fe324c40d4717989e1c5a387c5f1086e12ac3878ee48e2f1c8438b886705aa2622529c2cd0046336a4c4c56f0bba26242b7860f0bba3a8a4c4ca6914b2309c52947178936052439082cd0d8626642e985d71a1e3b3c648860b064e025c38b8c41076a18242058c8d0f5b162c600471782920b3436185d71d9e0c9c1038d0f09361eb421c85d30b921c842b780c919162f740b983ad01120e8c35487170b2a2a6c4c7859313111eb639087ac9183075c4604721989e1c82521c1d5191d2806098817093e721d43d248c19182252a4f6c9f3168511260eb822882671cec37b848f0e9a17c4218844902660b54098827b058126e625382bf1d9e0b5409886510b521202390c11512ca1c824dac10504351d3e2ee84930b2a159c73d47218e9e0454390828d136a04c44dc8a01022a0a344f6858b164127b6224855f092217842c589ec940304544f9c58b167d26e65928b430892157c24885e113e124f62c58ae08e9f24f42ee89b502621c844dc89bd0e9e27962c58a54937b162c52f474f8892157c3a78483086124f64da85dd02621c84146893d13730a34231493d94c624f452b49b58e420b342f189b4845b075c11649b584fe17dc21e49ad8b1616244fa49998936052416686c30bae3244767801112d22ec425e80b9014a05ca398c6170e623242390c7210d8525a624d814918760eb2361c49b02920b3436183a9176233b24b2c56d1959258e3078c6a9093052416686a30d860ed45d884bc8fef1fdc42441eb83d6167a0ddce7f03760bca4a3c6f1051524f674c844892770ed41d644238836108a2d1c4410b46280221ec61719223b3c011843c90730c8401b443d804e10f40e247258c1e177c7648724864705c4191817288e311c422d8a788f5b162c4f543d988d61154542411587b2045219ac60f18c906ee32c86cc837303f460441158376258c0dc8553022a27e42c6833513e506ee0dd81150f5906ee0dd81150e8906ee0dc811503760ce454a858112c60b342a98c4506da020c6238ceb0741118e0d38cc08377258c08a8c0f0bbe24f414689bd180d06e60dc8962827b100409e41b9837215342988115037627944f341bb981e06ec23189ac83770a3423185df127615cc5ec41b9822a1d1408a8c0f03720a3408a81bb103327743d6c58b13c106ee23185df022a1eb449d89af135a06ec2b984a7026234720dcc1b9022a26d40dc8115136206e42318115134d06e608a82cd03721d164b489ea83731d1460783c3128e118c0dc89ac8e8b270423189aa83730e9c2ef847f08c626ba08ac1b9189e0452390c14909360b344b244d1808a05d208ac999022a052416681b91702128c1d081bb04fe26e4562411593320cd408a883908ce156208ac999107206e408a8335837217d427382cd0bca185c13f8c8309a22b9c0a28721066a189c1ac8867087a0a4c190852a8e43139c64185f50636189c1d8471f864e14e614982be89a30b3413f8d0f09ce160454a836d066e134208ac28d0bc20b3429c896715ce123c24881310d92157c3a2811514da1c845a54539859a09fc6878581152a14e419c836d188e20641d04539859a09fc2c08ac5026214e4233879c8a730a3424784910e3e157c3a28a8d0e822a845b7853914852a365a28a8d130614e4554499983722a5c2a685530a6220e42b68c430b1616244cc4c438c1e17845ecc48f0e3e2aa673f84170e2515662c58be687b30b340a48559093606e413f83d919052a5e0dc854d10721d142a98bd69487290c4ce41158e820452521cbd91cfd25962eb83d98876324400883d890730b3452185e103722aa44b2883915922d744c7860f091e1c7c54b827f15ce2b144dc8b80952f14c42a98e7f08262a5a41cc58b1071301e1668ae784fe17dc6488027199120e61668a430ab206e42c68b570bea09fc41c8c909553290c0dc8aa915ce20dc0dd854d180316245ac4ae78372))))) (q (q (q (ReplayFast.packedGroup 6 0xae613e82b89067047c08e8d30905b016c02c85d50b8e0a923fcc05b00ba20b429481130ff21544419482d906e20b2419c2f9106520de2c68836899f12742674483893a120a4bec64709a9214e2c28bd2851b126c14648318c1a20c233dc5e110a50f8e30b867a87c30f8c31983e092f31ab47d149758bba31b24b8ced90a3d25a60838fa292b708541614947928e1c6a4a2c56d0aee2b5249dc081010e0f9a490c27d05b6195a00ac2cd0106021405d80bd0d0a0052465c129023a343234dc2d10d35110621a84409157128c269488582ee05cc3cbc0f31f95099e3cb826690cf082c1144849973a34a45cf8d00901b09f440641d383a6112a418c6110c26288a407c083010a3b3a406c2db05711fd605880bd04dd0a360a3828c8e9f18e47ec81728e4312f41d6471d831e046a1dcc04b06d906460c88ef286330ee4274831906bd083e2b3820e8cf7009c01186151de63c3406485158a2a001232bc657051104ee2f08bd081d703ac09d867b101d1c6e16d82f48ddb0edc1ef46a38bf21a8c2ec46c38afe08ba354c1cf08951a9e15280f90bb11a8e140828300511a86406844f103d182604f88848543175c15042bb8bc20aea238c46708e116ae7228b851a99147e024810e89f7065c14f447f893e3072212ce4503fe35321d2c49b07490cd62bb8492851b10ec1d742678bd62caa0dcc26708d606e2133cae508be2a0a115c26708d608aa133ca4708be28e2115c455147506e622a8a8a822b2594115827f0bba025c24f82cd0372045428f82670e4a108445184d70c4e156425f840907be0ca438e86c2822b0a344ce8983022a25e2133c28d04cd06e64b281b9066a22ac229858b12f90cd619a845309f6162c4eb433589be14f42c589cd15ca075c38d41b992ca08ac146827f0bba0b340dc83350b56267c08a897a866b08ac13f8097093e0cd424186a6866b0cd44b641b992ca147c0dc422b84fe11fa0dcc60f04fe177416681b9045616ac3048721185614fc551422b84fe08aa0dccc7304fe177404b82cd08421094133827f012e10842128c730bba127c16685ab038e293c23e86f31146135c31384a30ab212fc68e840902620f7c0dc8170884b0b340a48ecf19221bb410c84248a3f2594166827f1a1e025c32185f710ce0ec423f82ed05d614c4146851f0d521a8c35046a98bba0b343a78c2b0d511d3e24f87f50266136228fc097093e120a1d9cebd0a3e0ecc76047478946108426b474188da11844b54725983229fc22e8ae08e43177461581150a7e2a22376c097059a2ec426b46c3851a27e44e9811513b91aa6354846b135e04544d446a9935611444e746a788d611544ad46a388d6115454346a195c2117c53f463b92e611544bd46098b1627ea2d5c58b1699165613f8a53012e191c16686eb05ca0c0c12f821d19c60044087869a8ac718343078b0a883b0cc420e4559859a050c5d84267965a2dcc08a8b488457025c24f82cd02920b04767820704ce109425a860902e60e8c044822b0d51141e1ad86ec887b17d421e447f859a052416082eb05da109221ec6430aa20ec219ac3350bea156219ac4770bc60b3421e81310b1618442ee897515ca0cd421b855f090a11fc3a744838c86228a212c2cd1a1e025c0a48c911dba006406683b50966182220ec32f14e9071e21a8c748267109420e80cc822b12ac0e340978266045404b848310622d4a04bc0970266045461e8baa826709fc09944ed8c1e3332266cc9f09ed08b627684cc838f10dc2488c270abe0b5466284808267071c099822d1316075c2be809716ba17a46508543124113ee2b7860f0bba13ea116c133038e025c283856f09be08b2283c56f0c1e177457c898f09f711f476f860509f508b62f4806311f2114c48341c78266279c0998945045a141c2f481c71195141e09989ea845b04cc24189e882670b3404b822d0a0e11642b18133094e25e42f486110bba15f42ca4563812e141c11682cd0266129c2b185e90ade18442ee859583ae194423e849105aa3b7c2af82c1051204c42db8480838f137c2b781c68a0f025c2418459174226fa116c0970266141c116845908ca2b62116c097059a05247678207045a158e22c846512d508b60eb857d0936052430685dd059a08b423e85b50c0a1d1a283c1330906340c04b850708b22502283c2cd02923b3c10382c105aa126c2be860d0bba123c246863b0e9a141c2518bd5146a1aa223fc1d11205071e2a18c608267025c23285db12ea2c2c4e68c4b1855025e13f8097090604546398b6b16a62bfc2ef8b67132615cc166848f0e9a071c5a0847f0ac604cc59141c7859a052416082d508622c8a04bc27f0906071c4c689e903ae2d6c42487210bba31cc16680971672124c39d85950dee24ec10386a71d9d025e24181c7131a27a40eb8b5b10921c8404b8725158d112624985950d421baa0e3c4831092177463982cd0d46071c4cf899b130a137c23f813312f5071e13f84831092177463987210e761bdc2498597091e1d3435182cd038e2dcc4fb8b49094e1d040988b0e838f17742418c7310921c8439d86f70d460b3422485930d8616ac55f89bb15a21d044dc8c2b0bf204c419385310a4e071c64845ab859a120c39088490d4611242ee8c730e76123c3a686f7092616542d581310e82277c49d8207057e0b542188b149277) (q (ReplayFast.packedGroup 6 0x42c1008081010603b43ab819f082b366c704815f1b8103b6298820101da082640087650ec2113c3af40ed801a0074085819f02023702016c201003a003401683fb05a61f243d4810b0eb2067c0808dc704723702016c201009e02f40588087010201dc0068085003e020c13781df0686383c71c8da11c6638ec14b829307ea0c34068802d1bea31e471b87df030603b43cc825504122fc21d5c78108aa1df21a1c0bd0162003400f826f03be082a16bc5310f65082e0ff82011c5d079e0f3820b05a20b5c29587e285af1e3c428860f022e08042b687bb0f85082e3f881e70f1e214408b81ff009e02f40588087010201dc042801f01060eac63c87e3068609bc3d3820b1c8639447278da71c9a07e41bc83f5061a034416c82d70a1a3d6a1a1c0bd016209dc16983428757079c05e80bb010a020c34243438102021412585830fb9079e3c78851022e07fc05e801f0a62079c0fc86930fb90c5621b8480844f068c66041e78ede079c2b38081010a020c7088da302ba38620f3c0870102020c6d28e1302ba387a08bc3430756045c29888cd0bee20040f380bd003e07e4040801d001a021420a844d13ee12840ef8111062a089c3d1444d8b0211ba20ac01f017a07e405f80b1085a113441787fd082a355a237c46f067224ea295c27f101d1136288850f1c8d0eae1a183aa87f70214041827f05890eae05e80b10a6209dc3d988cc8687045c2988692844f0204042808306860eac2898d491a7a089c68243ab810202140418d3f1a6633f4113c227102a1d4a1a3c82b19f10d0e679851319dd0c56040808517b50bbe6bf84f31b15045e08b81e7816200347914117822e02f405d853103ce0c54423884d0fb61ecc17787ef05b602f4006801f03f21e240f28d4503fa34ea18ac1e7022e1fd42988513062a14d43c780bd0176007c3d982ef03f21e4c3ba87771a890c5605e80bb003e20fc42187d90f660bbc3f682db03f235120f3c1170fea02f40068085003e020c13f82c503ce0c5428983430f421e140fc8d3286871fd4289800d003e079c08b8535017a007c0fc87730ee2075c6994315801a007c042808304fe0b140f386eb017a02c441d87bd0f46075c1378d36822f0c5453a83430a1a1fd40438347022e35cc22687810a82205a08bc567010a020c08b8d20868f1e2c2a0883c862b1f1c04380830a620d1c1d583ad062a18a42e485d30a560a4c1ac83c9903a20d4227880a87571f2c1a3c087010614c41a34343817e02ec04380830a620d0c53a84bd068f125c1d485c90ba614921a1c3430f8e14c42fc829b0a590d0e28687f5010e008400680830a62342468c8d1508f60fec186834307561b8c7ac835106ca0dac1a28d10868734640438d150106342423d808119d2008400683c307920f2c68b8d1114f20d0c1a3882494f3021c68a808119d202fc0588021001a0f0c1e58d11068610f421647c78f8e1f723f2cf5906a11f2e05f80bb09791f1e041808518f214c43d9800d003e079454287c70eee1f643ba87a90f9215140ea87cb087a1f5c0d38d248eef003400f81e5010a020c16d87ed0f5629e43bb47c7801a007c0f280850106210c3f287930f8e29e60ea8a78950b02f405882771a9d29e668f82b51a6928e6042808305960b0a08bc0ed022e352a3eec7dd107d0d1e0438083075a02fc0588021001a125c24c842d068e0e7a3fac7f51472214253ac0bf017612fa51cc0851a92021c2b38d6c8feb020405e80b1001a021400f85310f6607943fa827704891fd63fa8d528d83160436045438a8628e20a6c2cb029a085c689414d805205346704a6d81be028a52fc5e514bd22be037830489f322bc2da84f88cef2df4293404b809619dc1a24a659e4e241a52fc23b03c1270e2da828891f317942f1855a8e1b297c31786310c4a178c090812b025a1c34236847318aa30446348b97055a0a54181806f01c6312403a88f90732136247cc5e515e623e40ea89c28e1b04b409580fd14ca18bc318870d02ed29965368a648e1b11e45cb44fd8aea13f4386859719be3b2a266c57d099929b62f1846d020a040c43649638ade258a452c8a5020e2bda334c5e50cd129962f189cb0202223a531c88f020a21b252fc5e50bc6297c487853d1211297e2f285e30a9215045914a538bf20aa2527c6131d45121e1928487042113360eb84cc9477085c1624a3983aa133251ac5830779288e6ad8e4903f638f24fcc027003e006400882cd1a25054624b849f02a127de319863704950d8e2c083628543172415049ef82fe036c33849eb8a7a258a4f4c5371b0124be00980708a6f36f40ae8dc28a6714dc4f489290a6624ba45fc92911a2075c45f4927839e07444f745378a9214f429b892693d3150429d8b6293cf15e436a49e3825e049468649dd85a205ca4dcc155033526ae1c48fcc885702d4064842a91970e844658cfe93530fcc1fe8daa933b00f40f281df0b060db24ccc4e70a9a0ef24c5c0e31f8d1c7607a871c900f00ec0874741880e0c7c01b468386de1a0a2ccc3ff0b3113363a085a709991d0640385fc8c771d0431d48098bb62f3a400c643076110962128e5c8ff30fec5ba46a187de111c5ba434f87ea0c341a743a18252048c6d842f985f21fe435088010952113c1d0880890031fe423388008d431a843fc498797261c6a41bc2cd0581) (ReplayFast.packedGroup 6 0x1ec03581851f4a3c1c16a802302d62dec6c140ad87fa0fe429a400f8bf2143407a8d7b030a0b542408d8100a601ec07c80f700d603a4012800f00462f0c5df85d909ce083c6c182c703620ad410e864d042608942b38d8f04b202b417e86790282078c23b8d7f1d8207446c9863f145909660128017003a01941f583f307fa0eec6c88d8d084619ca10ec07b00d603a434e8f6d0cf23fcc0a083fd07f211dc6c68ed11b1d083e1118b77043901ae035820e84a32ddc19382c6841f096c6c041ef871e19ca0e2c3f304ba3d820d6c3fd0a320d42026c4c7030236341f7804d0b1a0bfa026c4c70302128c6c683ef081e16746ca84d708860bfc2c88811035900ae6c58d8d06120fbc02a808706ca032403284091afa00ac02b80e30a122df41a682631b02360c6c4851902fe1f941e0402b810e10246be8d8d1b160d94207806517862efc673839f0056143428c8d810e6e09845be804d03f2008c2b08487053235e2015c30907de01541a881230dbe361c6bc802b0e3a360414a8d7b04b6362403d89ee83830e640738074835b032402a868b1afa362c0c083671eb9063612b820e826b019412885091b0902be0fe8d7f05be3612032c0651b2202bc1f88d93032e00ba057cd7d015e36240ca8134815f35f40928d79032e02bc6c940c981b635f2032c0311b02063467380651b2a36142378d7d019204d60928d78819336140c68ce7019201946ca80311b0202d40ca806f1b1235fc7918259035a004c09a81ee81931a5436f80c900ca36540c68ce7006236041b28391072a36346c5851306a6110c22381c11b2504d628685131d523632064c18d19ce02d40388013001e04d40328d951dee0bbc6c580c1017610ac360837f11d101960c68ce717862efc6c28399019202d406382730d0e10bc032842a8383065c6bc40d781ae35f20cec1c5044505e60c68ce6815f35f40928d791b0e10640c68ce71afa04946bc818f1af601ec05780b51e4600f46bf803f02f209640d681c11b2a0bbc0fe830d0ca6067442e8ab510bd0c360c68ce7016a3c8c6be81251af2063c6bd82590382365400980c90a1a144c01b8d8c85ff110c3fc84af053b125436d41c1825e339c3448d8b00ea0e4c1cc8d8d1b22036c17f418d825e35f206cc23104e501ae12e830d1b1100c6240802f9af204946be402b89960fbc13080d906e60634035802b005e00c46bf8d8b036e1c1a0c6c05517862efc32e865f1e320d44286873903f2360c01181c105360a742ec8d89078205e40c681851b2635ec244833313f23bca035c37301b20fbc02a806b0e3a35ec03d84ed0a1a0d447ac829b1b1209740c28f6089db1cdc2768d7e8cab0e444978ea88c8316746c8461b8b3a36522b0cd7d01c6048c67345359b1e1d046c6452d852a361a284c05701c603321e0c07d04aa3d8218fc31f078113b60fd8d8708330a5c6c0431d863a1c0a1a7c36f1b0a0d3c6c9868b0e32362c07180db07da3c8c00786830dde3d643508bf51af10d3e345871901b60fb426384190dde3d64221834e89770e6403a406b81b201aa240c2971b0d0c361498d8686170c341858d8d1b160e3410442fd80fa0bf2049c0931b2a11be0fe806f1afd024e0f383650d16362c1c983991b1a26a428c830901261902189c02d0b3a36446c2826306250fd635c82b887930bcc3788cb4875711b42398af2874304ac0928db286f3049c096812f1b590d0e1a18865020a218a1a1c101020624fa16bc4470e1901160228668840308047208e4b03f6358a100c20103fe07f469c42019c6208046a1426f8e52349a08bc4bb022e0332105ca2304de082c69b42b7918622dc470426f944608040fe8d408473038c104c03f00e1079e071807483070b6c527415f8ae213b2016c02d0a921df4229878082bb041c66c40d1833e12442848162805b00b406883c8822f02fc05d808701061c82016c5310f6600b406880810106003400e810f015e208c0438239022e079c0c1827d04121f5c0af87de822f08e4006801d021e020404180af1046057408b826f04fa1ee43ab81a30ec60adc6dc426f8fa211543e7415d8102020c057861317ca2f045f5815d0eb108e63f584550fcd079e0408083001a007408780af1046060c14586b10d561424364820903ce201422a881284131d8422a875e83cf021c0d187631772373417a8561056a1f7a0c1c081010602bc04387b90eae1efc0afc1a30ec615846e641178102020c006801d021e02bc4118cd90f6a1ee422787b0805b00b4298852b017e0084315861a81a300b405f802101a219d421e803681db161475040d190a2162c42b40778af23a8a027c27d128d00b608b80bd0162079c16b802d009e09dc3a4404f87560b5c05880bd04de08040278087010201dc0068085003e020c0ef83431c6a38ec7078e391b4238cc0fc829705260fd4186837901a214346fa8e3706a2060c12a8654805b0eac10085f705ae02f4058800d010a007c04185310c560d6401680ed04de077c1a18e0f1c660a4c15a8e3681db17dc298862b06b207fc040801d001a020c169810b01da08e41d082090eae067c6e38d9f02be3832104c5310412003400e810b033e04046e343a1801a0074085808101061eac3ad810113d2371c14b83a081db003400e810b0402020404180ed0f561d6c080844d909636ea076c00d003a))) (q (q (ReplayFast.packedGroup 6 0x2dc395838d005910c627381e4885f22044438453110503c6078865a84bb1a1c065825c8847010c0f244198c1a184c51b43ff8bc2041c10d43ef8a9e1a4a1f2c8c111a607440ea894a85b3275c22989cc84bb039c217425984ba09620e9cfbb040903fe1698897111e03fc228887c81ff0b4c07f8887059621dc309886d112e074c2f988ad0b6622a42ba841883a70b4c44b888f086621b4165887704fa184c2f081d3115215d41f785b883a70b4c44b888f086621b4165887704fa184c2f081d307ca16e20e9c2d301fe221c2d988ad09c222c207fc2d3112e223c219886d059621dc13e86130bc21da43b682cf10f20ffc45685f30aee124c24685b90b7a165c32c84e309ca218417b853b03a604d42cf8cd901b6163c1f982d901fd0ffe169888f112e0b2c43b861310da15dc228887d07fe22a420cc3eb10c10ffe16582d310ee184c4368635119e0f021f8c5770e75078e0f1852e87df0b4c26f88b087d715040fa43e58ada22c21ecc5dd12c50f562ed8bca8783153c5de40af89ce02ba1cfc3790256049467a439585ea3f147d543738aea07d20b1c1630d0219f476f86f7175d0dae07284ba86b7298c081810113950d5e6e788331be500762ea801c864309f40ea832086a715b4557435182b61c6a1a7c5cb0b8617442eb819c869315cc433411589e2045214ec647053900860408516802b008400a42678bf6099a053c643099d020e0c78f00804b3bd4079862302aa18843ca8083004a14540bb8263014d0d165da855a866718442d0428385061a9a190c56f0fed06162ef855c81d706140754015801a005218fc4990dd9099e2f4826686271274451431185c23f341f2430f8bb617844ef430d8b921fa2185c30b06ee0dbc1b48d6686170c2c1c0837b1add0c2e73983851ac90bfe24e858108420ce41ef42fd87320e5c28e42ef8b0a2b020fbc551116507260fb81c8830315dc0c042dd8be20b6c7eb8b931dc90b1e4e4845513a50abe07e8a00853b127c26942998b0a1aea134c57908f9097e2f2864484bb162c2c68b6c84b32dc42c48b7284a7022c746822e843b11c41ec8a7b08be2b6a03ec07d1f19084e24f84d8842331341a4420f83aa31343d2401d85460a94134801c83ff38746fb81231a8507e62ed8fbe83eb07542f0848d0926140c2cb89c309ed07ce0ea88ba83e317844da41ef85b610c20f5c04918420d120f1c3210ce907163238a1c838705cc0208170838311f42d684f483630cc42d1418d8af615c45b44181882607aa0bcce171a4e07ec70d4073807a01ca0b5c577101105062bd856f157904d62f08ea281f3276446489430dc2276a07bc5ad1d2903d60cf810112f103a6169817081bf15d42a140d7888a035c236847315b5035e22280d7163903662108eb881af11142338ae2819f15d45aa40c98c6e0c02018c05b006102be2c1835e815b075449240ab833212f2049c6110bbe347203dc5850c1101ae1ea8cb080cb0b44181404d81be08cc393403f87aa1cca018c1b7063900ae2c48934803b070c0fc4007800e05e2007c03f1e45001e0158d95000e14342878d8d0c8200260728654800f00246c880071b1a0ff40158d951dee362c1b5830906a21b74783800f1b02096c072802b1b2a07cc0b581fd1b0636146bf825f01b1003e00e87391b0a1cdc007402d8bf2149200ec02b000e00c4294400f805636540048d911dee35fc0038d8d07fa362c1b5830906a21b5c7b680e5005a01946c18d85035e2df413084011b1e09cc112818c800f001c2018d91001300ac30d40079b0a001c0158d95005a04d46be805700ca038c1a6850916fa360c1318d8100fa06c46c48053015e05fc1c88d9103ea03247bf81c4800f00ac6ca802d00ca001c6c08d8501c62df2003cd85000e364c0048d890c7e35f40c083ff00563654016813500ae0194071834d1b06094c17e8695019212b46c885990ace0c7c6c740098056365401680651b0a098c2844007805636546be8065000e05fc1898d88800f36140158d95005a04d402b806501c60d342848d8304c6362412986911f621a341ad80e3001e0194003801d00120134171401d85e2094c3468f6d03620b6c00e4007801e019400382dd009b35ec1578ef308ee122c6c783f90616192a015c02b1b0900be1c985210dfa0c3a015c1e70d16362c0178d911afa0e4c6c6804d069e364c0158d8e805f07046c2401d8d320894138400f805e02ac00780f51af601ec07c80f700d62f0c5df8d8504be09846c18d81003a1a34056850d04a6024c67381ff1b2a033c28d8d8c819f360402983fd01ae3fca056c01d0d1a003c6c282611b02014c07a8d7b04be360c0d880ab00f601ac0568ff3019e36340f8809301ae339a067c00f0196009401b401d81ea35ec0078d8504c6362412f8d83056a09846c081b10156032c03580e9004a3db479082130282159c00e40ab81ea35ec0bd8d7c801f003c2968d88803b11dc1088d8e801f03d46bd84811b02005c00e8065001e033c06480cd1b22100c20284011b1a364c6c7847b08860d5c14e84b0801f003c07a8d7b00f601ac0c284811b02014c056867101563e94783802503c6364c10785190a2236346ca8741062207bc6c7838b1b2211ec2088d8a841f0b542408d8101ee03d4011820f02d6360a0f1c0ad004a19fc6c684811b02146402980f51af6) (ReplayFast.packedGroup 6 0x185420e41e98bba30a20cdc589092905f62ad852282f705ec0be819b03d23eca291c0d502d9147604586c286af0d5c09481231b6d0dfe28e838706fe0e0c6b3451d8a3a0e041bd8d768a3b35ac1c28e768a3738b46b581231c09145e4198d1a8a2b101426945138b161624595426584ca2a1c53f844f152509961328bd708a22c6a132c26515e9144630a849b04bd08b655b8453155507ee380822d03f50d4640683511f4507062fe872d0e5e1c140e0450f810a02043a542ff9602114c59240d98b0216cc19c82ff084203643a08f630739142606e868b049d13d61d383ce89db1d041ce44e58ada123a271c56d03f10c7e2c08337063d13861268c23049d137606e8a0502ed136e45b82b703a224e2267c5dd099d03de2d280f689ab191c10944d1893e0f5a036c17b187205f4036413f8c46187c127813f049907062ee81c0836315ec0d844cf8ade27aa07bc61901ed078e30987ba829b28e40a6409d8b92078a024c013013a0124612405780ae11742348ae48997136406b44c78c1e158c2298b2e8977127c34d80f313b912c6313862b048d09e611d8278895f191c18944958b162d92245c4651909108e211846518b9121e21a8826800f0434003448185a6097a1a9c57706a5011e021804702ed116624f86471db511362c18a06888b15b42bc8996885b1524216439b8672108417f8ed1073510b6236846111e90e265de86330c4e2ad426c83890c7910ae05b80cb0859108e57c845915c9107624b863887ef290c46443a5800601821cfc2eb05da03321bac2470846092a129c57f04a50dce22586f11fad0d3638e82a8868f02741f4431d8c1a183c5b442e985d2033217cc8ab0ca10a961698285813e12840b940658c8e019213bc575101106f612581bd084509be60982a8848b067c660423d9de6277202ec2d300b908d638e817083c7174c2eb81e2805f17b40fc400b801600ba116c00b04590806005831c829b002c0a641fb80161a8a0efc00b0d7d045e00581168267002c099417980160a120adc00b19c10546005834c829f002c38440cd80160332089c00b1d0900a60058028818715f4061410f83460bda062c19f05ed030e0eb83fe8183067c08087b6816715041b940a388561352031c2d500ed01762c2809f0499016e30680599516115454140579516114c541401b9502107454c401981ce2df2005c00b1dce044a005c00b0901005e32382d10609002e17c814f00b2006c00c800b03be030c0598273002e043c02d805700c605e202cc49f0ed611b43ae401b82260544323879500ba016c02c805702b6006c50385c30b7616fc2f282a905f62ecc105406380b2015c465401b8226053c00b800b0ad6160c00d823f00c6043c34d40638ed61d9c2a187548037006c2c280c50776160c2b581130c8e056c16780c100ba016c02b8017041614c42aa85f90146019416a82e50a5e174c26d83231de60e94251806310aa162c427406386ea207c3e288410bda018a051c58300b6015c10585550bf2161408980c10166005c00580a3048a31fc5f6415b82260b3c3ca800b00321a7c3c141518226191c3ca805b00ae002c00c815b03f60b3c10086390b0605442224201893e09da0fdc0c30166016c02b800b003209cc0ef85aa82b7016c02c85c30b760a920a8c82d00ba016c02b823d04022f142aa414f84de0e7c1fb815b0016005c0ac810b00b2015c517814f1b5e33ec0918dc0829f002c089801702b2042c3ca80b300b6015c0a8814f014616145038b8d03f62fca0a7c00b0226005c0ac810b02a2030402d805900ae11341a3814f0dd609fc172823514a6122a1a3c00b002e0564085800700b6015c1a3444d82260b3c3ca805b00b2281c12785c30b763fa20a8c159018202cc02d8057002e002c0a8849d01460d1c003415b8016005c0ac810b02261e5406080b300b6015c2f28583140e28c40a8849d0146056c003434793d207ec1a343f78016044c00b826f0f2a030400c81cb0d3e07942c18a0702a2127461b83f70fc211b43e643f787ee1f0423687ae87ef184c3dd85770ffe11b43fd439f82b209de02b8059002e002c085884884df0564518826e82b70d1c29b81fb02b509be06180b304e6016c02b8017001600640ef810b1baa33fc0fd8dd08227044c137844d00b2015c00c83f704ee0e7c25743f7971e121c02d805900ae278c0bc427787ee154c1564113971e044c02e805900ae09dc6868ba51aa509de093812f00b237aa137c05b00ae121c06180b304ee01641378b99119512261668bcc890f122408984870f0e12543c685510ef11226244805d00b614a2257c05900ae0de4685812119f112b62fb8800892b11342fd82ac8917155410544898f0e121e2c6879089031e343bd84530efd11fe38286ab13861e92237c2d30b0611fa226c05900ae005c005810f109111160f285aa8877012426844158bba13720c2c185051616c42db86d286c3154c69785530762171c1b0415b889a10540b0815b1b2d035606a853d0a8d035606a85470a8223aa016c02d00e50fbe1b383ee88630b2c15f43ef86120fba015c58d00550fbe02a83fd1eb500f62b68808805f18542ec843b087200a2016c03d005e00b201ec03d1e4602dc39581b707de0792016c03d1e4602dc395802d036e148c4ce402d807a3c8c05b872b036e10c41cb803d1e46)) (q (ReplayFast.packedGroup 6 0x1e403f808d056e0bdc365872f1f5617f42d28cc10af22652046c271055a04ac09781251bb235340788df880ff10b403c407d8b4622a203cc27103c2129c1568e3480e316342c5892c80db02dc33b406b9c3a01ac0978d4300da37dc08e86631bad01b6036812b1bad01b60978d430c0e01ae0358e1d00da04a46eb406d80be02d415381fe80d7350c0718e4480cf3034605863880ab0b3413f814909123b3c16a82070451014e2f2815680a305d410386b2806b27cc144403381360cf41f3400390b6040446240018b9a214c1428583000228d41b683390006028406e80608007188c0018071047202dc002c1890495000e30a85cd0b8a05b400183a31da20f4418382b106e214943894003800a0e941498138800318842c18035000208c4280823707fa0fa2000c617006a06fc14286230ba217342e285cf0786160c11283d506720cdc28489b903b207b40298051049e0694001803307a20004158818700f101461198060806b173442986230c2a0a142c18225006a0934054808d00d60f6c34580050006080c11081d9035605ec14d81af07f23ecc2b3825700a201f201ac6230c4218542e685c5050a160c280893b006a0154125868f07d23b4420080e70566087c06680191372080c13181ed0a5e05bc28c82b51e6501561428583041a01b405080670c2a188428083df1da2055403f8061195632bc6298ca91e86329c016805506120d9c4f78c810dbe06b2036c6150c4214041ef8ed10142055403f8ca5035232ac6578c5300da32a4640851901b60fba0bdc17b0365083605083fc806b17344298285041a00d21fec2b300c1083605080b51e46018201ac5010c420a141e185830d1e0fa41d182b3034a0c1c10689b9040601541fe803504ae193c0d9428589d60b4c3748797050913ae37482d3050a03cc04f84a10b06147c27784eb029217ca326c2d502622de2325c2170229090e37480fd1f461aac12142b985b6027c7eb86c90d561adc7d1870b057106162ef81848c8b073c73d45cb923a242422788fa87ab17941af861f0bb1011e401804707aa172c0f243d587aa07822d3c5dd0b4d18de0f08c7d094f18dc45f41638342129c0b146378c6e249c64b89488c83191c06b463d81ce132a31bc929124e264a30dc5f5198d180e2498c5f03f10d662fa835883df261c0f745b584fe14e41a6459b80ee1bd4747452b83aa39ec3528edf0c0a32d42da87a486932a1c2c58a8a82a7073c1a481530d5100c6018899886a316f42cb859b06a1141e0ee81db0051136e2fb82ac85bb12a416e4411882205da15bc4db056e268c0e78956882305cc079880682a318ac31382711fb6054412643ed8a9a28d20fdc6170a5607ea1e2c6470bca180a10dc5e104350de61bc850708210de61f683c506f904861bc861b024204ac685461b86f22f1a30cc0cb201118261b583d68c07160474444958bee12521acc54d06b105ae10b816a8bf70b4c2c2809f09421d3a2f9c58309c113ae2c184eb03b60d7a2f4c5b3138d172e1f1832282af12840ab45b98b1a2da22d3c5df0bc227122d1c54110c1168645881071611166608389008b2317bc2f8890a87ef0fdc52181d1128508d615382348a9f189c31a830486230b8418883e6819318a406441fb84fe07ea26dc4f109b5150e2c582c6877f0efc1f0451f813e0b4c25086e90a3e05ca19dc4a101360cea29ac1451d9d122e24585348a3f03cc28f44ef9842147c61244cf8b8a2fda217c02717f50abe7d182af05710f5612088848147064c051438983c2037a13bc5dd0aea11f2116c5dd0cd5070613b8281038208b213bc389085a15dc017827687130704140831c84ef10b42bb880903820a0459241c1838210b42fd8277085e0e242a1818d020e23b21c4c56f155e114c55c42779362114c4d941e9887e06320e0c42d03d215ec2a1857b085a07041988809120507a62bd880903d207062ed81c10b4e16943e941c98c1a11f20c6c3d50b4a16c4391416b89de072209ec61d0c42185425b84d9084204f4002841f1f11037e216818d04ee037c4798903126a0cc426740df82d6037c0c6c277050224ac1408acf031a0c743a1884484ef0a042f4860d0f3e07e20b5c16b05b107a619889cc82d70a042fd86e704ee0a04372828102d626da07bc0f703d207e2140c2810712160c1e080568a230b4c288438980ae0a042a789670bf210b4404838908450d3613f834d0581163e263845306a514562bc857712a113ee28a84d8815712f405584fa8aff18343078b2e850310b413385fd0e5a15fc1a982808aff099c21685fd0e5a114c14084c78ada15dc55c42818bb6123c40484c6803b174c2e6801c80af015c2c5872483930a040e4457388262b4a18cc319000908f624f84bb0479096e2a7838880f3096c03c456183260332137c26f16ed14e639c8538883b191c20e442b88561a1a114c2290c060bca2aeca251426113c50c42799202150457f4043808609e22a3c577158514f646d8541145514de4b9897b089e263229acc1715e90e9e5968b5b089e2c22195c56d1759006e195801a86670e9c199452d95fe119c5a94517965e114c58541e98b4e07a2276c4ed07bd0cb6196851a86af0d5c28b8d068a5314a42c58b028a532f9c585432b8a522bfc195832f159914a6196832f1561148e2bb857515991256321834a883b) (ReplayFast.packedGroup 6 0x73c65a8645066208bc10d827b040e022407e82bf02ee21ba02ac6330c6a187c18381f30c4e097c4b0858114ee2a842f0856b00b608840e7836704a609fc43f828900aa16dc01a8e9102be086c0758076851318d42b583c905120b543578717057d0c1e02d830686db15041904367954226bc501815312c10c667738269805e0d9a021c0010c8e1444134806500860c6215cc2d305710d8e2b98a9c863709c471a429383aa337c0fa409b88aa026a12bc553100107762898b2682d73b9c0abc02f04b1002e29486f904fe0fec30b85830bca17e4273816b0dfe00bc0ee89cb136215340ab831b001626fc21e8339058e223469141dd805e178414981dd04ae0d4c4e88b08852709fc0b584e70bf20fec2f2800b17c217841a9848e84a30dc4115c36d149208ac21e83631a4500c6273854d0bf2149c2738c8304fe185c2f285f90526094438f80fb0c6a00c413a43a1859a30721b8c02f14990db62c48a4a86c7116c523426f8af209ba0edc7a510ea0d8a0b5c1db02d5000624e800101b50d9e551858b153d061e0c38220848b15d42ee824486c702cc0ea8cde8633160c0008318867717842a5841713cd0cc60e7851c834306840cf8a588537117c588423388be24120fecb39044e298209fcb1308aa2bb2072cb1508aa2bba064c8ef066223da03ac465141d01be59e843d166500d601a8075169a17dc0378a910aa620045788467167501d65788453162d00d601a8b4280df2bc42288b16806b278448d80b30b5a16c448d81d50069015e2bc822680230c8c086400f80ea038c72e40038f660b3c0018641115d000e037800308f21ecc167805704da0d9c0078f23002600ec00886330b0a05dc06f835b000e379c6e98ddd01ca1b9c0ea85af159a0f2c6f0401188f2015c1368f230076004409f836700de000c3d980c904661b9c08281fc846704ac71541fd8a9209e2064c7b31bce37246e98bfd0dce07f40ea83a100d60a6c0648a07046503961b18de680af0b3c02b406f88f20b3c0f3807300af153c12740038f660db402b826d00de0d9c0078f2300761b9c0728371020a0cec374800286e3374c6ee84f31252037c239846d0842026a072c0e506c716746f140e5820a039419dc0df120103962c2833b0005015e1b682cf0a9e015c072836286db38ac1b6826d1cb90db6791803b0256379a1b3c26d00de003c5c143638b3a39621a7c2c703aa2d9a1a1c59911a10ce647b8ad90672116c69143398bee20042a9833913810d0647b833995d22f840594309880a1582154c8b10b1622d211ec49f0c8e2774051823c8447027c34d405181fa01420dfc5e1197612220c8c5e10305020e2ef84928047020c0df8223069e008c0c882a8860b17741a042ff819a085464342e98bee16d216cc9cb08aa2752133c2e705d106f60de8246843f00a40bc8a3a83ff124c66c859704fa0a3c46d81cf129d07e61958945050a32e20e8c8690686074400141e99fce0c120e0cbfd17fe18e20c6c10d02cb11e420840d989fe155a02bc47907ba093a01ec8031f9500be01e84530ac6015c2ba802e80af00f4229856300ae2bf42b6802e807b015c216803d164215d4184403d807a0b6417f8ae50ade07a41ec405782ca15fc0e084690692015c06c858f0bb6123c39681ff0afe275c0c688988383059402b80d90382072c2c7842d0ac6087c4df416588a6158c06c858f005d036606c845308ba059453f85b30a51059606c856d0c1e00ba06cc05701b22b9402b893d01b316041b1842d08d20d2421084af067216cc06c8eb904ce15fc04485fd0e5a1cd430086ab0b7a138c163889514aa0bcc0b2896905aa04c45bc8a1680af015c0fc82c70b160b6202bc0570b1e0a142d984450b1a32da0fcc05706c610b40fc8309885a202428b41f98c1e07e410f85e704ce072c12d418d885a07e410f802f031a17ac0e5810706122b7a1b1c48b085a00f421143098b660a02183c0b304410ade2278528856b16cc12c42b38f5a2d5a158c6430aa60ec426d8eb28523183c272426f839e078a081c70503aa13e2001c0030206041442c4269893e120204ec5c1013900ce2508032803b171c00e425789ce0fb204ec5cf013900762df801c846f0a4429c4233875614b2118c101193508a62a68ab48443239c22a8348843f176c3014219820e0ffc0c281cb06520d8a107c5e108fa061476f83291a560a3a106c5e104d2080e0e78c0283ff10b47d541f38692115453e41ed8a1a26b416341d98ae220820e9c4551a4506ce2ba854682c306cc2be81d7045e1784763828f02c233020d9c1d70afa20a20d7c1cf03a632d20d6c1051a4506ae6918455142906a610785ad016506962a2806903130754102847f0d2d061e53989fd12b2054c4d3417b8daa103c1eb416f893a0a620b6c107030905a6577846b151d055e1dc83bc82ab09fc137410b89d20d7a07bc219190d03ce1f2892b132a073c4f840e7894e31c2003c35b000d036e2f2844c80bb0b545bc4041808203cc0b4810a80a31284169809f00a20172054c48b074d028630680b281373b9c57a860f15ee10b404d856d15e9026e0fc85ed15b500be216802e811b15d40ea83eb0b622e1a03fc38b1df501e604d808d00fe01e42ba80f681370284046807900fe026c26681f28143118403c409b918e07444a0408d83c209c40468e170cf6)))) (q (q (ReplayFast.packedGroup 6 0x154c256405780aa00c4008804f087a00d402b807d8b1a227202bc01100aa00c421e803500ae16344ed405780b2004402a8031056200d4260805700df1634037407380aa00d4306803100b2296c2a9807c80af15d4001801100aa00c40808643006a18342fb88010a620ce40c286fb03ea03240b788d6809f00d43068059061e228453089df033e04040278a2100ae2d04039857500eb067c333864d01a101ce02b8b4113be228401a860d130a030c577405780aa015c15a803080af00d402c8a611142067c187860d157e073419a405580aa0d9423a816880ab015422f889280ab08cc02a81010022190c02c846b04a2067c07a82f70a96283c36481810d562a9c1478067039e25b202ac46b13810046039801100b2116c528401180e6004422d89ce8023015c039801110e600d416e88928023020401a81a30bc2183404280750022015203ac075144100462b682db009e03041ca8010818310b45a44085834602142b5856d143e07bc13e82db0b1a013c32b810703962c444cc8aea810b178430682268103068c2f08575006a20c402a80b311ad01ce3a2805900ae06ac52c889b006a0b6c060405780ae227c2c5803480af00d402b80591379015e01a8a0b00e617840178057006a183402c8081010a039416a80e7169215b40fe40e7800609fc218821716ee304c2c183fb0596185c2fb8155054608dc4cc86ff04ea03ec10040e58346183417a8c350d8e15b47418c9c810b068c17b86c90522260a040c0350c1a02044bf80b3117902060d185e1006a183413f80810aea0c14333856505aa2ddc09882308103178459f82910d92043a039c05913421d140d180350c1a0b1c2b68cc10e8a12dc6758c6280af00d4306805900e61d144d080570bbe2702039c0590c1a178404280730102039452c8a5b0aa600c419d88dc81cb183402b858d19862cca042ca6100ae2ce2040c5790bc2123c364805900fa068417b407d80b2296c115821907fe05b40e5832906c228f2039c0590166058446e4067800605ba02fc1d508fd0166773803d805e0392008c10715dd000e008862f0c62063400186250bc6132a001c00300b2004431785e50c6218942f1862d07320e4462c853319ba30bc16b8066800700442df8059007a0e4c2dd85e30bca000c31683990aaa14bc016805f0c5e18c423c83e9049e0e2414b80e6807b000c2f285e3007a18bc3188011031a11e4001862d0bca16fc2dd85270e3a00b40ba8bf9052e31c412781d080bf016400880030bca178c1cb838d18b200f202cc02f0022000c31785e50c62178c316807301ba1374127835b021a060a022c37b006100f62998cb2803f10fc37d40118022000c0978c5080232e8c001c011003e000c2f285e303ce03545dd401f808a000c00f88f9006226ac01e401f80060114170862f0c5a016400f831080b30044001805f0062179419f837e808b000c47c8003006201141bb8cdc808b000c1c38030807b0e1c1c08cd4803f01141ef4011800623e2006c3690061000e001800d010a007c04087d50e79000e3178631007a059401e805900062e6c62480110459000e001803d0bc614c408c807d023e0b642f181d51202243c4788105086606c4499411f8bca178c08ecb2308aa2bfa08cc05901be01f631285e30626035a02cc62f0c62297c442403d800600f408685e300b201b6017835a80b318bc31285e3171a0dac265403d807a043431786310c4a18b402c8be90382048c14b8bde80b3047c094805918a900f62f180d70c5e189426c80030bca16fc2dd85e30689000e0178002802331243178631025200f45f7818f02320042001c269023a3f6c13986310c4a01b403e800306020654110407d9fb618bc31882fb00fa09e40c6827b1822049c5cb427b824a04bc5c842798bca178c13c86e7020a2fa40928bde80fb178c2f282790dce041431785bb0c62170414b818f032e04641a68323075e14f4086807d17c604dc072411d8bc618bc31886250c5a31a408e8c2f031e0464191810d06b6019a134c27304f609a406685e30c5e189427d80d684d3178c130826b055a09a213dc06d04e7178c31786250c7908b601e8129054e2fba03ec5e50bc601f20daca370b1628ca036c5e50b7e16ec2f19041036a09cc116806d0a6500f62f2812902462f7c01e8c148443088460f411d8c5e18c4312862d024604745dd8fc100cd039e2f285e303c2039a134c5bb0b8631ba116c5e50bc618da110cba7024631520f9c5890b71066e0cd8b608307129c5f74059852e304202ac2db0ccd00c61348ee7069201540c18455043a00c4134887b00b627fa02ac71303e6088402c8055045a0dca0f9c2690e2617d410e864307621c4c02a822104d214c42a681f3064228fa0c1c22100aa1c4c116818302020a3a0c1c27b1dbe016402a85e10306072213dc0550e260884080819f045a1ab4147422d806209a40e581d5133207ca02dc49f00b5061e17b822d0d91060e2b68a3e81d70a44163405b8c2e0e82018c03100ab0b1c2c589ae80630c640188a41063200c42c58a3e80630154319863504d2187c18381f30c4e097c2c085e10ad6016c24985bd0442060c17982d504f616340758a710fe6061c018835884f709a42fb86350c4e187c319825f0f36257c4a689890b2600c44ae40eb8bc215ac31a863300b611f476f848d01de) (q (ReplayFast.packedGroup 6 0x14da0f7c02f069d07ae01782a883d300bc1a141e7805e07fa0f2c02f0b41075e017855c803700bc00d41d1805e148a0e6c02f083103fe01780fe838f00bc0e341c9805e31ca0e2c02f197107060178c94837b00bc19541bb805e215a0d8c02f15c506960178ab0834300bc4dd419d805e29120cac02f10c1064601788b0831f00bc4d2418d805e272a0c4c02f14d5060e0178b08830300bc428417d805e2cb20bdc02f124505d6017893682df00bc4b9416b805e266a0b4c02f133d05960178a6e82c700bc56b4161805e28da0aac02f166105060178b5e827f00bc586413d805e28ca09cc02f1411047e0178a12823700bc4fd4115805e21da086c02f11b5042e01788b481cf00bc48740cd805e2dca051c02f11c9008e0178896800f00bc4804001805e2c2401780a3019a2d6c00080071466039c4588b730bbe072476f8022819b00bc0664001805e0354000832a81ab00bc4a24007805e0b1c2f0861701aa00440518b7318e61bac61b82e50262039c458810102162d6c323811f128a2b545c4804d0e76336400386f70b6e2c2424283cb02d9042e080816281cf00bc0518017074d0356163802f01a9037e0178b09116231cc1ff40d581be028c167858301ce02a2028c47d0e763b7c35a8050814700bc163899b01aa028c51940d5805e03545ad82c90c2e266c63982c70bc224340e7810b078a2b5412985951161042e01782c701bf243463980b30239036e01781150ad2047206ac02f186e04c426080971162266c1638101046224cc1018680819b116c59640c192b60332051c26f1265019601781f880c700bc20c81f90269018601782d880b3160419b810a808f0a34008404383e6066a01ec61704fe0162011c969058d005e24f8647002e160c06d82850a220304023823d01ba00f424f801701b617342c1835f050a011c06086470a2208f406e804305a2133c09c82fb048e0b9c011897102e1011e00b82850b063b9c02383c105020962023c017093e036c0868479007b08ec0304017807a0194023801710e2018c26a406f90e2099a031c405084e099a023c017007a0194438897d084e107c133403d802e00f409e829c807b09ac1368871093e0b44037823f02e61354184829c802f127c16884dd008e005c155849f05a213740238017006200f432380a300ca07a414a817d00c603542ad80df04160d5c08e88f103d60cb2051c047093e0b4426e823f02fa039200bc49f002e04e411f806e808f3b9c01e82d1093e191c02380df067e05cc05184bb09ba03542ad801b0236146a094c4510061049e2f0873a8247041c1fa411f8b0a1274037411986160e74018410d85a6221207dc9e514ad01462258fa303960142001c0030379011e001804681f3000c0fd40ed800617ea073c00308390396001845881a3000c0ce40c980060a62061c00305dd030600181c4814f000c076409b80060a0a042c003107101ce001873080df000c50340638006090202cc0030bb10126188840319a100f6001849f0c8e0b3c2c28067044603b404f82a5083a01241f181e509c1004601e8ee700b20044018803d08d608aa02cc059007a3b9c008843d1ee2297202cc011007a016452882ab03ee05aa02cc01100b2116c52c4059807a0ce4227809a8023004440c40358a82017c471401180b2004403180350bc215f430684628023016403180350c1a15f40eb801100de07c401a858d15d501be01e84f1087a00c423583408023018c0eb803500220dcc0d582cd04fe244c295805f040e1b2461982be80c701bc03180731666244c0ea80850a82017c14781890d9204a417b40858d5e140c031806f1666301459b407d8a820622039c06300b20d04227810503522412037c06f006a01cc2c6898080e7018c037897f007a10f401881a5117901be037803100b200d40d2858b123101be01e8495087a0044169803500de0b5416d82e90b16287a037c03d0c86004402c806f028210f424f80350c1a1784059859105f101be04f8585014e10841d9406389e2016601e85f700b2018c4f68257006201bc235896c80df018c4f6803d002211bc30b85f704ae00d4018806f00e606442288a0e80e715b409f406f93da004414284c700c6004401e80350c1a17dc321849f0bc20ec4298817a80c7289c238803d08ce0ce202cc05900c615e401a860d002224540e7837314360b3413f805680c715e401a806f00c600c403984e7007a183419c8105041d01ce2f085790c1a124c2de858d1a5a2cd2031c0630a96244c22b890480c700d430685e100c601bc01a860d044a0bc400882711cbe0b6c04b807c80df00d43068225007a14c42a9854d006201bc03982db00fb06ac19d88d680e7025c008406f8376105c2c68b3480b300f401a85f700b2095c018806f0a621534039858d122d01ce2f081cf00d2081434b858d05222d12037c4ad0079016601e84c1006a0a6c037803080af073c2f0859a80ab104c018404f865e00c2008c02f00aa00c40088059009e015c03e80851342030452d85530736145403940c180fa016404289a10202015c4a9805500620044027843d14ba075c1084085810a15d4278805500fa067c02b80310022013c21e85f710020fdc29882f70d921c1435584f7138603e2042c055006a013c0188011098212b42a9806e80fb013c02a80350062004421e807c8103) (ReplayFast.packedGroup 6 0x3b9c00dc01b0392047409082770c0a000426f80610f4a05d200dc061003607ac0e481f900da0ffc07f816c80db15b4000405982ea016410640658af217840e4848d01de0004322805d8b1605d202cc06d027d014e0298e6d0322357a029c03103f6358201fc115020e047a019c4a101aa014c06f861102761cec37b803f00b2014c09d803f0c66004406f811f04a204fc16d803280b3121c000405381be184409d84930b7a18cc00884a1027206747eb8162806719442d48032807f127c0a080de80673a740004029805204dc008801b012e01e404386330c4e01ea014c2cd0036004404b873f00f2021c313827f192203dc0898212802b060402a859e80230b3413f80151d9e081c16082d5186e00440fc85df0c2201cc03b86110af21234077809c802b04c401f80150036016402e4015828a050c09881f90bbe0044308801b002a01741668617012a014c2ca864900ca024c60d84a3074600cc01480f70266135a04ec18f0c8a028a04ac131007f006c30b809701ca000400881f9086a177c03982cd02be067401f81a080bb01740234087816a050c46c407b80f6134a02ec05d00f2006c2c3405d8c2e039402e407b89f605f203cc6270036036a039c01b0c75016677c805880af0b0415f8131026e081c199403f84fe177c308857900ee015c16a82c10262024c31f8174802304dc00840158c2e005407280968023185c06f8011010e02c405d80bd017e005408580e5022d004600d82cd0022174c2ea85c700e5004602380df0022042c0a6801b0c2e039403c801b013a055a008c04700f6185c07282cd01be006c01f80110ab205cc0e180951d9e05bc0bc80b70292029204ac2cd16fe3b740a4814f02b500fe023807b01be006c16685d702463b3c3058c910776192c76e811d02e600fc1af407b859a037c00d81470022042c2eb814b1d9e2dfc0b9405d803601e2023c09700370004030807b008e0b5400d81370262035c00b805d0e1e059202ec04700ba04742b7801b05aa04dc308813480f7017408e856f008e0b5400d81370c22035c00b813501f5011e13f8431040e085402e811d01ae005c00d8137037a071c0008143026200542ee815f09be177436783a3038204cc03d401b96f20a9400d805d023a000426f84a3008e02a42eb82c5040e025438a81f90abe121c0e040a981ae03a402e811d0002137c0de8047018202a40308207012a12e4308812681d3127c16681c281830b3407c815680370a9406b849f059a05cc07480fd0036022402e81d1008e047413f82c50002081c26f80950e221c54379850b088213d40d2409583b2070200dc0d705da005c00a805d00360bac08984d6808f035c24f82cd02e6035c00b8015093e0b3404c8095008e051c0aa813d0181055606b849f002e005404c8047028e02541cf4047808e0044091821e8243162c000405d8002162c000860f02420a1403281c100c21784248855f00ba04c4743843702a90176032800102d6183c03085e1092616f40b2805d05e505be1668ecf0586066415e412182d600541668617026e037c090825f0c9204f40a38173012a0bfa0b5c16b026e30da0b5c6eb186e0a1400080650382081c09883328243037c09b82cd0216011c00880870ba60c942c1821f0a0e10ec1af409d859a04dc2eb8ecf0b92025c3058327028e096c04e410b826e037c0b540e182f6113c0734091879a0244332837c80db046c083810a804b0094773806c80df07a40ca4025853a03f40124039831a05bc0e78006804b0b44323806f06061a6c26a849f05a205c40c9864709f60094072824900721c74090406f8d3613540708647093e13ec03741c18b16058a0a0c1c1028212940aa403186de00c20fdc377006107be1c0803083cb0e0c018406980d200c20e2c46b006106fe20b803083230e14018418988be00c20c1c457006106062a5803082fb11dc25f4011875e00420b5c3ad002105361d4801082970ed40084149876e00420a3c4b3002104f625a8010826f052400841238872004206fc49b0021033625082b88067160401940a9859a02a2064c53f006102a6143853480c7051c008400180c6071403180a9002200040c480cd01be03540de80650c92126409180c905b604f206fc06300ca018c06a80a90022125c2b5818101be04f413f81bd02460b545bc843102960854099831f029a0cf41a34123830604dc76f86f3058e0794618828f01ff0ca40e5812281bf0b1c066800103120b6c0c8806301aa060c1a8875102fa17c42288ee50e8e00c2031c0ff02d6060c0318191058e037c0b681cb065224340f78123815e055a07fc063058e037c0e7890c80c703fc16380cd0002062409e82db00c503fe00080a900220b1c0c481c9037d02a605480ff038a0b1c0e480cd000206240c180ff02d6048c16d813d04fe07ec0f2820d121907ee16a8837026218fc0494123800206240c185df039201dc0b540ff830603fc06a8123037904de0008eeb0311048e0be81570b6604a207fc0ff027a09fc16581830bbe03340e482c7024e1bdc0be84ab184e1b1418a40ff8306177c0008189019a072416d8123032203fc24f81370e76124c35a8597055e0b1a09bc0cd0002062416d80d504860b1a091c183019a00040c482db026e048c163402f805e22920fcc02f17910476017811c836b00bc0da41f7805e))) (q (q (ReplayFast.packedGroup 6 0x5e023801b002e02343a289d7089e273200bc047002a01e406a4015808e005400480b7037e0142004c009012602640418075001b0254007400980660104024800d1caa0d7400b80dd0012019c1f0836300a10036018800d03f601447298ef71a9901260208531006627d400d807916ca15d465181f4808300cc04e8b5903ba113c5834033819e010401980d28083024403c801b00660104065839300de16aa019c73900aa011c03a800f0c56189c03c80870065010602080490e56015402380771c6a03cc05cc079001d0106067806b008202441c980b881ab2d54592844f16010246023800e8083006c2d5842501a6353400b8079071e0e2c21780511ca60fcc01b8033044a102c2038e5b1cae130c1bc809108f604b46d48e150082376200bc0db002e100c33640d380d602e628c8e54816310a402280b11caa146405c844303b900ce0f080f3006502f60ee82b7056502e60c58e5a8097012c72b8e5b081212f47108197024a37e2025ce55001e011422181dd1c4213142c68b1e80931ce43958055096201d2022c0830131003e024804b085201440f28031001e01140338e54808b012c2148051008a394a025c04901ba012c05e80b91ca902f617083be81730034729404b9dee082402880b900620c5c06a84c901a602f4025874514ca38fa024c04901a607742c482648093024c03a86290c4e038402480da81c339540fd8d4c8057038c16f80dd0055037e02281911ab9035e31f8e68817b082411c80bd017219b406b805081b701440c88d4c81af00c472a40d580623892069c1290306348a067c05500ed03260c880311abd0316005888a80b7119c047400180b60002015c02b02a103060158618817f00ac7ed40bd8c36000205dc609000102de015825c816b00ac28740b1805610aa057c02b1fb902b6015898a81530f5c00040a590020002051c02b0d0d02761e9800081330f1c00040978bfe000204ac6430001024e2fa8000811f00ac128408b8056299a044c54d0001020e2a88000810300ac138407b8056237a03cc553000101de1aa800080eb0d2c000407380562552037c42f006d01b6256800080cf1a2405c831680c7018c6914065850a0d4a031c4d10001018601a803880bb002c444403f805609442f0803f05ed016601580fa80af07b44fa40558bee0002028c0511ac204bc71340519c4e04940958e0101e2378a023c495000100ce015831a8037244422a8902802b00540198d230e8a178400d8ac9008e001c492401b808e00ac5348285131e0f0c02881590bc2124c03b85bd05ee322400d40518af215dc4c78285159100ce691874516aa013c06480ad09f900563a288a70016041c00a80cf16aa013c0c24015820e00540c280510652072c019405187fe011e3078b5c806700041148c0116b900562b68b5c8017002c00a8010800f06042bb8006802b002c0c48001002a0204019848315662aac05088ec806700ac0808251033e17842bb86fb1932059c04580331206235445c860d00e900ce01585e104a20bdc0d486c90da22c0200ac02b0002094400588c5018a00cc36689b10cb215dc00a8011087a27342c689c6806700ac1288033138a2e2c1224033918a00cc0c0853b0bd100ce000802b04a20314364819f001606242a98c6701d5002e01988f515ba00040158251137e011c691864315ca183408080f5018a083450686c912d6019c005404780561784128810f007f1b241488ae0806700fc69189bf005600041288ae50c1a190c47a81d50202067c490821b006628342bd896b00ce2a9201fc02b007e09440d1802b04a22734481805f175100fe015860d04a2068c0c340398b1623fa019c975175100be2f785f103b900ae7738000805306b43a24025888e0772011c071005624c200bcd4d03de394a008c45b03a5001e02a86d48003018400b8001000e00fc01180288003004403d8001004607da000c1c90002089401c8017023e1784008806d08910006000860f004a008c00385e1002201b424680ef005e01bc0e78c571cf500be10d81cf01c100961128017000e1784036803f03cd008e008802302ae009400b800700da01ec08a811f021a05b40d481cd0652047410d81cb015d008e0e4801100461bac10380650c75008e00880250065005e2f0806d0c2609f400b84930b2e0a2c0038011004a00ba00bc06d000e184c13e8017089e0574011401788b606c2003c011000e005c06b402980da1bec0eb4007802201b40288047005201cc0e48025000e073c1478597010607e2003c0070252039a028c0010b1605a40ba826f02c100ce09d806d03cd006e2f084930b2e112c03c401180da00440fc801b00c2177c000860f0926165c0f5858b12d2058200dc0010c1e004400d858b0c76016408d401180da00440908165027e058c2ef803302d200040e4807705aa01440b082cd04fe015a028c03302d2023c0ba40338036058408d86fb01fa078c0e582d3006607342ef83f10dee1b6428281bb02ee05c4044809902620aec0008ce500c6014408e858303be0d7c1948567079d01461b68174802304ec008806d00ba0144030405d8002004402e808f0b1605a2047c00102a60182008c011036901e60bf848d01de086c747822f02120954069808f05c61af433040518c260142008c0790021021e1ba81b709610126024842880f7) (ReplayFast.packedGroup 5 0x8340394017801e005c008860d003a023a00bc56d0115003e0368019002e0044306801f08aa003c00e8976803f01b400c801708aa15b458d401d83e211540c281cb14ca0ca45c1400f801e073c0f84019802e01b46914017834e13040094011802e2b9402a80a50021005e036845508ce2c7a001c09700050056660808e80270044233803f137d003e0e98906801b023c22a80588017002c4484009809e13f2001c0030012024c04c808300ea02040064009801e000c02a807700f2259429880090c1a169c23e80710086150c76f82928007015403a8013018201dc00780450c52189c00184a3002a106c028801909da01fc01040158006128c00980c1008e005c035801500960e8c058840c802b000c009800f008a011c004840300a2130c2c682b280070154004800f008a00bc00182d51dca1d3403b80790a6201c402185430a520754081843f176d000e02a8075002603040658077001e01e4315861d0c4e005c40d82a101a2000a009c00f008a01540238077002e01ac00a801d00260e3c00f8b950179007e02a801f002e007400980a304c601dc007838f00120114035802701ad007e02a8077001e0074009838f1caa005c035800f008a00540138e5a803b0054007805500ee0e640288019801e015403b8393008a01d430e8047002e01ac00c801d061a026c01e801f172a39bc0128e02803f0e5c1c9807909861d1469181ab005a10fc00f802b036600ec17e8110805b009c7354019801e015403b8393008a005c035804701e200643a28d23020a00ae6f28ddf004f110c28c81dc802b011c00b80aa8027004c00a8021801e0114023801701a602f200ac00f008a005c0048037004201c2009c05500ee003c03c804500ea18ac314861d0c4e005c05f80150e8219bc01b808507be009c009842f04fe13840578a6d046a0a7a00ac047017e12f40048119065200542c6805500ee003c03c8045008e07740158b4f089e2bea015c0090142150a00ac05500ee003c03c8045008e002430685cb002a10540ee4015808e003c022801700d6002400a84a9089e2e5447e40158b1a247a007c05500ea011c00a800e804310942d58079085d006626484c31c51005606080b7002a014406f83170191005e00b8019017e03040104019802e006402a80750c56189c03b80470172021a00cc05500ee011c39c804d0106003a00bc055008e01d403b86270c5602d400b87390106148400780bf018202b400c8052802f02d4126824b005a02fc060826100321cdc5a380510106032200ac0c1005500260678009002a030405f8045003601e402384bd002e27d45b28b590aea02cc01a84c3197d)) (q (ReplayFast.packedGroup 4 0x5c006805f0d9204bc17b40078002000c00880170032005403e819a800b11540ee4003802600060018017002201a410e800f011214c400c81c5018a127c05d8005010225bc0d781cf04fa34dc50880d900010016001800f01120064583860d018a005c00885e1050a001c5564003802e004400185ad03b60c72001c003003a041400b4003803e00440048017001a1784003820d00420b4c00d8acf0016000c2c2809f018e02fc002401b8b162b2c00d80cd145100864ca858b1321007e00b80b30021007600480170022007400f858b15f9007e00b80a1002100765808575006a103c0df80628007000c076401b8006030a005c003014d002600580090021002e0e2805c8013005c00480a10015002600b81d5001e14c40044019803600640f9401b802616340dc40038006003a00cc017011a004200bc543001e005c0418056802f07144e640158106003a009c079001d004600981c50021004e00780830045004601c801a801f0154052800f002604140478029034e004430685e1002a00e40598cc10ada2bf200ac015001e004c082808f0052069c008860d0bc233042b6806510d500560078013020a023c01481a7002218342f0879d0029003e007801380aa02943a2805b0e8a069c009400f80da003c0478467001e0044306807b002e) (ReplayFast.packedGroup 1 0x8015000e006400480050006031457d8575093e005c030840f0151001600c80048013006405e40078032000c5b280070022))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok26489 : (runProg 6 (evenMask 217) (s26489,get4 s26489 0) p26489).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1_H1_R1_H1_R1.H4 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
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
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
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
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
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
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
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
  have Z599 := (m.sepC 12 (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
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
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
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
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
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
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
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
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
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
  have Z1553 := (m.sepC 30 (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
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
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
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
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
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
  have Z2295 := (m.sepC 44 (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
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
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2682 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2685 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2732 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2774 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2783 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2786 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2787 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2881 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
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
  have Z2950 := (m.upC 56 1 [57, 60] (by decide))
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
  have Z2952 := (m.upC 56 1 [57, 40] (by decide))
  have Z2953 := (m.upC 56 1 [57, 24] (by decide))
  have Z2954 := (m.upC 56 1 [58, 60] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2958 := (m.upC 56 1 [60, 48] (by decide))
  have Z2959 := (m.upC 56 1 [60, 40] (by decide))
  have Z2960 := (m.upC 56 1 [60, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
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
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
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
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4113 := (m.poolC true [13, 59] [2] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4140 := (m.poolC true [19, 31] [4] 0 1 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4152 := (m.poolC true [19, 41] [4] 0 1 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4156 := (m.poolC true [19, 42] [4] 0 1 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4186 := (m.poolC true [19, 62] [2] 1 0 (by decide))
  have Z4188 := (m.poolC true [19, 62] [4] 0 1 (by decide))
  have Z4190 := (m.poolC true [21, 25] [2] 1 0 (by decide))
  have Z4198 := (m.poolC true [21, 28] [2] 1 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4238 := (m.poolC true [21, 52] [2] 1 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4280 := (m.poolC true [25, 42] [4] 0 1 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [4] 0 1 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4382 := (m.poolC true [28, 41] [2] 1 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4388 := (m.poolC true [28, 42] [4] 0 1 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4405 := (m.poolC true [28, 52] [2] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4436 := (m.poolC true [31, 42] [4] 0 1 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4514 := (m.poolC true [37, 41] [2] 1 0 (by decide))
  have Z4536 := (m.poolC true [37, 50] [4] 0 1 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [4] 0 1 (by decide))
  have Z4606 := (m.poolC true [42, 52] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4633 := (m.poolC true [44, 52] [2] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [4] 0 1 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [4] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [2] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [4] 0 1 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4718 := (m.poolC true [52, 62] [2] 1 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [19, 42, 52] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5878 := (m.poolC false [5] [57, 60] 0 1 (by decide))
  have Z5886 := (m.poolC false [10] [57, 60] 0 1 (by decide))
  have Z5890 := (m.poolC false [12] [57, 60] 0 1 (by decide))
  have Z5894 := (m.poolC false [15] [57, 60] 0 1 (by decide))
  have Z5898 := (m.poolC false [17] [57, 60] 0 1 (by decide))
  have Z5902 := (m.poolC false [18] [57, 60] 0 1 (by decide))
  have Z5906 := (m.poolC false [20] [57, 60] 0 1 (by decide))
  have Z5910 := (m.poolC false [23] [57, 60] 0 1 (by decide))
  have Z5918 := (m.poolC false [30] [57, 60] 0 1 (by decide))
  have Z5930 := (m.poolC false [36] [57, 60] 0 1 (by decide))
  have Z5942 := (m.poolC false [46] [57, 60] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 12] [57] 1 0 (by decide))
  have Z6107 := (m.poolC false [9, 12] [60] 0 0 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6111 := (m.poolC false [9, 15] [60] 0 0 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6337 := (m.poolC false [15, 46] [57] 0 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6341 := (m.poolC false [15, 51] [57] 0 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6359 := (m.poolC false [17, 23] [60] 0 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6495 := (m.poolC false [23, 27] [60] 0 0 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6559 := (m.poolC false [27, 46] [60] 0 0 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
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
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  intro h12 h24 h28 h30 h44 h46 h55 h56 h64 h80 h84 h90 h91 h106 h107 h117 h120 h127
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := posOk (f:=f) (i:=55) ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mpr h55)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u76 := (R u12 Z546 12)
  have u27 := (R u91 Z1341 91)
  have u108 := (R u44 Z2242 44)
  have u119 := (R u55 Z2825 55)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have good : Claims4 f s26489 := ⟨⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R Z4554 u106 106) u107 107),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z986,Z5527,Z986,Z986⟩,⟨(R u71 Z2007 71),Z6136,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R Z3118 u108 108),(R Z7252 u28 28),(R Z3118 u108 108),(R Z3118 u108 108)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R Z5002 u106 106),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u121 (R u91 Z1276 91) 121),(R Z5670 u106 106),(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩,⟨(R Z2318 u46 46),(R Z6408 u24 24),(R Z2318 u46 46),(R Z2318 u46 46)⟩,Z3454⟩,⟨⟨(R u12 Z452 12),(R (R Z5155 u84 84) u106 106),(R u12 Z452 12),(R u12 Z452 12)⟩,⟨(R Z1655 u80 80),(R (R Z5778 u106 106) u127 127),(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨Z2602,(R Z6738 u28 28),Z2602,Z2602⟩,Z3756⟩,⟨⟨(R u7 Z714 7),Z5287,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u44 Z1833 44),Z5906,(R u44 Z1833 44),(R u44 Z1833 44)⟩,⟨(R u126 Z2815 126),Z6888,(R u126 Z2815 126),(R u126 Z2815 126)⟩,(R (R Z4156 u84 84) u107 107)⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4633 u117 117),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z1074 u117 117),Z5564,(R Z1074 u117 117),(R Z1074 u117 117)⟩,⟨Z2067,(R Z6196 u28 28),Z2067,Z2067⟩,⟨(R u126 Z3198 126),(R (R (R Z7434 u24 24) u28 28) u80 80),(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨Z294,Z5034,Z294,Z294⟩,⟨(R u91 Z1389 91),(R (R Z5704 u117 117) u127 127),(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R u126 Z2394 126),Z6488,(R u126 Z2394 126),(R u126 Z2394 126)⟩,Z3527⟩,⟨⟨(R u44 (R u12 Z550 12) 44),(R (R Z5174 u84 84) u117 117),(R u44 (R u12 Z550 12) 44),(R u44 (R u12 Z550 12) 44)⟩,⟨(R u65 Z1700 65),(R (R Z5803 u107 107) u117 117),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2649,Z6767,Z2649,Z2649⟩,Z3829⟩,⟨⟨(R u12 Z771 12),(R Z5344 u90 90),(R u12 Z771 12),(R u12 Z771 12)⟩,⟨(R Z1869 u108 108),Z5984,(R Z1869 u108 108),(R Z1869 u108 108)⟩,⟨(R u57 Z2935 57),(R Z6948 u24 24),(R u57 Z2935 57),(R u57 Z2935 57)⟩,Z4232⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4690 u127 127),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1119,(R Z5597 u127 127),Z1119,Z1119⟩,⟨(R Z2161 u46 46),Z6268,(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨(R Z3234 u64 64),(R Z7529 u28 28),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R u71 Z327 71),(R (R Z5072 u84 84) u127 127),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1496,(R Z5731 u127 127),Z1496,Z1496⟩,⟨Z2454,(R Z6560 u28 28),Z2454,Z2454⟩,Z3610⟩,⟨⟨Z625,(R (R Z5199 u90 90) u107 107),Z625,Z625⟩,⟨(R Z1760 u106 106),Z5826,(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R u56 Z2679 56),(R Z6807 u24 24),(R u56 Z2679 56),(R u56 Z2679 56)⟩,Z3876⟩,⟨⟨(R u65 Z851 65),(R (R Z5374 u90 90) u106 106),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R Z1923 u117 117),Z6031,(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨(R u121 Z2952 121),(R Z7068 u80 80),(R u121 Z2952 121),(R u121 Z2952 121)⟩,(R Z4306 u90 90)⟩⟩,⟨⟨⟨(R u12 Z155 12),(R Z4919 u84 84),(R u12 Z155 12),(R u12 Z155 12)⟩,⟨(R u71 Z1161 71),Z5630,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u44 (R u12 Z2252 12) 44),(R Z6332 u80 80),(R u44 (R u12 Z2252 12) 44),(R u44 (R u12 Z2252 12) 44)⟩,⟨Z3372,(R Z7705 u24 24),Z3372,Z3372⟩⟩,⟨⟨(R u71 Z364 71),(R Z5121 u84 84),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R Z1578 u27 27),(R (R (R Z5757 u106 106) u107 107) u117 117),(R Z1578 u27 27),(R Z1578 u27 27)⟩,⟨(R u57 Z2518 57),Z6664,(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3663⟩,⟨⟨Z663,(R Z5257 u127 127),Z663,Z663⟩,⟨(R Z1816 u107 107),(R Z5853 u117 117),(R Z1816 u107 107),(R Z1816 u107 107)⟩,⟨Z2729,(R Z6843 u28 28),Z2729,Z2729⟩,(R Z4088 u107 107)⟩,⟨⟨(R (R Z912 u84 84) u90 90),(R (R Z5396 u90 90) u127 127),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨Z1972,Z6104,Z1972,Z1972⟩,⟨(R u62 (R u57 Z2972 57) 62),(R Z7131 u28 28),(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩,Z4414⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4582 u106 106),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1030,Z5540,Z1030,Z1030⟩,⟨(R u71 Z2018 71),Z6160,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R Z3123 u108 108),(R Z7293 u80 80),(R Z3123 u108 108),(R Z3123 u108 108)⟩⟩,⟨⟨Z247,(R Z5015 u106 106),Z247,Z247⟩,⟨(R (R Z1310 u28 28) u30 30),(R Z5678 u107 107),(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨Z2334,Z6424,Z2334,Z2334⟩,Z3488⟩,⟨⟨Z460,(R (R Z5159 u84 84) u107 107),Z460,Z460⟩,⟨(R u1 Z1663 1),(R (R Z5784 u106 106) u117 117),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2611,Z6748,Z2611,Z2611⟩,Z3780⟩,⟨⟨(R u7 Z722 7),Z5293,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1845,Z5942,Z1845,Z1845⟩,⟨(R u56 (R u55 Z2826 55) 56),Z6892,(R u56 (R u55 Z2826 55) 56),(R u56 (R u55 Z2826 55) 56)⟩,(R Z4172 u84 84)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4648 u127 127),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R (R Z1098 u24 24) u30 30),(R Z5573 u117 117),(R (R Z1098 u24 24) u30 30),(R (R Z1098 u24 24) u30 30)⟩,⟨(R Z2077 u120 120),Z6212,(R Z2077 u120 120),(R Z2077 u120 120)⟩,⟨(R u126 Z3202 126),(R (R Z7450 u28 28) u80 80),(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨Z298,Z5045,Z298,Z298⟩,⟨(R u91 Z1393 91),(R Z5710 u106 106),(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨Z2407,(R Z6504 u24 24),Z2407,Z2407⟩,Z3534⟩,⟨⟨(R u12 Z557 12),(R Z5181 u84 84),(R u12 Z557 12),(R u12 Z557 12)⟩,⟨Z1712,(R Z5809 u107 107),Z1712,Z1712⟩,⟨(R Z2662 u119 119),(R (R Z6783 u28 28) u80 80),(R Z2662 u119 119),(R Z2662 u119 119)⟩,Z3854⟩,⟨⟨Z782,(R (R Z5354 u90 90) u107 107),Z782,Z782⟩,⟨Z1888,(R Z5992 u28 28),Z1888,Z1888⟩,⟨(R u57 Z2940 57),(R (R Z6982 u24 24) u28 28),(R u57 Z2940 57),(R u57 Z2940 57)⟩,(R Z4260 u90 90)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4706 u127 127),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1125,(R Z5612 u106 106),Z1125,Z1125⟩,⟨Z2200,(R Z6294 u80 80),Z2200,Z2200⟩,⟨(R (R Z3315 u120 120) u127 127),(R Z7586 u24 24),(R (R Z3315 u120 120) u127 127),(R (R Z3315 u120 120) u127 127)⟩⟩,⟨⟨(R u71 Z331 71),(R (R Z5080 u84 84) u90 90),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u126 Z1530 126),(R Z5737 u127 127),(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨(R u44 Z2472 44),Z6584,(R u44 Z2472 44),(R u44 Z2472 44)⟩,Z3615⟩,⟨⟨Z635,(R Z5206 u90 90),Z635,Z635⟩,⟨(R Z1764 u106 106),(R Z5833 u117 117),(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨(R u56 Z2684 56),Z6822,(R u56 Z2684 56),(R u56 Z2684 56)⟩,Z3880⟩,⟨⟨Z859,(R (R (R Z5378 u90 90) u106 106) u117 117),Z859,Z859⟩,⟨Z1928,(R Z6044 u80 80),Z1928,Z1928⟩,⟨(R u121 Z2956 121),(R (R Z7072 u28 28) u80 80),(R u121 Z2956 121),(R u121 Z2956 121)⟩,Z4372⟩⟩,⟨⟨⟨(R u12 Z161 12),(R Z4946 u90 90),(R u12 Z161 12),(R u12 Z161 12)⟩,⟨(R u71 Z1172 71),(R Z5637 u127 127),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u44 Z2256 44),(R Z6342 u80 80),(R u44 Z2256 44),(R u44 Z2256 44)⟩,⟨Z3384,(R Z7734 u28 28),Z3384,Z3384⟩⟩,⟨⟨Z387,(R Z5132 u84 84),Z387,Z387⟩,⟨(R u91 Z1585 91),(R Z5762 u106 106),(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨(R u121 Z2541 121),Z6714,(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3677⟩,⟨⟨Z683,Z5266,Z683,Z683⟩,⟨(R u44 Z1820 44),(R (R Z5859 u117 117) u127 127),(R u44 Z1820 44),(R u44 Z1820 44)⟩,⟨Z2744,Z6860,Z2744,Z2744⟩,Z4113⟩,⟨⟨(R (R Z916 u84 84) u90 90),(R Z5401 u90 90),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨Z1976,(R Z6110 u80 80),Z1976,Z1976⟩,⟨(R u57 Z3019 57),Z7145,(R u57 Z3019 57),(R u57 Z3019 57)⟩,(R Z4434 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4595 u107 107),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1047,(R Z5546 u106 106),Z1047,Z1047⟩,⟨Z2041,(R Z6174 u80 80),Z2041,Z2041⟩,⟨(R u62 (R u57 Z3130 57) 62),Z7320,(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨Z270,(R (R Z5020 u106 106) u127 127),Z270,Z270⟩,⟨(R u91 Z1369 91),(R Z5686 u127 127),(R u91 Z1369 91),(R u91 Z1369 91)⟩,⟨Z2345,(R Z6452 u24 24),Z2345,Z2345⟩,Z3503⟩,⟨⟨(R (R Z491 u90 90) u106 106),(R (R (R Z5164 u84 84) u107 107) u127 127),(R (R Z491 u90 90) u106 106),(R (R Z491 u90 90) u106 106)⟩,⟨(R u1 Z1675 1),(R Z5790 u107 107),(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨(R u55 Z2620 55),Z6756,(R u55 Z2620 55),(R u55 Z2620 55)⟩,Z3805⟩,⟨⟨(R u71 Z745 71),(R Z5299 u117 117),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1851,Z5962,Z1851,Z1851⟩,⟨(R u56 (R u55 Z2834 55) 56),Z6896,(R u56 (R u55 Z2834 55) 56),(R u56 (R u55 Z2834 55) 56)⟩,(R (R Z4186 u84 84) u127 127)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4658 u117 117),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1103,(R Z5580 u127 127),Z1103,Z1103⟩,⟨(R Z2082 u120 120),(R Z6236 u80 80),(R Z2082 u120 120),(R Z2082 u120 120)⟩,⟨(R u126 Z3206 126),(R Z7491 u28 28),(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨(R u71 Z318 71),(R Z5052 u117 117),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1458,(R Z5715 u106 106),Z1458,Z1458⟩,⟨Z2427,(R Z6524 u24 24),Z2427,Z2427⟩,Z3569⟩,⟨⟨Z599,(R (R Z5186 u84 84) u127 127),Z599,Z599⟩,⟨Z1729,(R (R Z5816 u107 107) u127 127),Z1729,Z1729⟩,⟨Z2666,(R Z6791 u80 80),Z2666,Z2666⟩,Z3861⟩,⟨⟨(R u1 Z823 1),(R (R Z5363 u90 90) u106 106),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1897,Z6002,Z1897,Z1897⟩,⟨(R u57 Z2944 57),(R Z7042 u24 24),(R u57 Z2944 57),(R u57 Z2944 57)⟩,(R (R Z4276 u90 90) u106 106)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4716 u117 117),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1129,(R Z5617 u107 107),Z1129,Z1129⟩,⟨(R u44 Z2244 44),(R (R Z6306 u24 24) u80 80),(R u44 Z2244 44),(R u44 Z2244 44)⟩,⟨Z3325,(R Z7637 u24 24),Z3325,Z3325⟩⟩,⟨⟨(R u7 Z335 7),(R (R Z5086 u84 84) u90 90),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u126 Z1542 126),Z5745,(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨(R (R Z2502 u80 80) u108 108),Z6604,(R (R Z2502 u80 80) u108 108),(R (R Z2502 u80 80) u108 108)⟩,Z3620⟩,⟨⟨Z647,Z5236,Z647,Z647⟩,⟨Z1788,(R Z5839 u117 117),Z1788,Z1788⟩,⟨Z2700,(R Z6831 u24 24),Z2700,Z2700⟩,Z3886⟩,⟨⟨Z877,(R (R Z5383 u90 90) u107 107),Z877,Z877⟩,⟨Z1951,(R Z6060 u24 24),Z1951,Z1951⟩,⟨(R u121 Z2960 121),(R Z7084 u24 24),(R u121 Z2960 121),(R u121 Z2960 121)⟩,(R Z4388 u107 107)⟩⟩,⟨⟨⟨(R Z190 u84 84),Z4968,(R Z190 u84 84),(R Z190 u84 84)⟩,⟨(R (R Z1230 u84 84) u120 120),Z5658,(R (R Z1230 u84 84) u120 120),(R (R Z1230 u84 84) u120 120)⟩,⟨(R u44 (R u12 Z2260 12) 44),(R Z6362 u28 28),(R u44 (R u12 Z2260 12) 44),(R u44 (R u12 Z2260 12) 44)⟩,⟨Z3390,(R Z7760 u28 28),Z3390,Z3390⟩⟩,⟨⟨(R u65 Z415 65),(R Z5146 u84 84),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1606,(R (R Z5767 u106 106) u127 127),Z1606,Z1606⟩,⟨Z2560,(R Z6720 u24 24),Z2560,Z2560⟩,Z3696⟩,⟨⟨(R Z701 u80 80),(R (R Z5273 u106 106) u117 117),(R Z701 u80 80),(R Z701 u80 80)⟩,⟨Z1824,(R Z5868 u127 127),Z1824,Z1824⟩,⟨(R u62 Z2780 62),Z6866,(R u62 Z2780 62),(R u62 Z2780 62)⟩,(R Z4124 u84 84)⟩,⟨⟨(R Z941 u27 27),(R (R Z5407 u90 90) u127 127),(R Z941 u27 27),(R Z941 u27 27)⟩,⟨(R u7 Z1986 7),Z6116,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u57 Z3030 57),(R Z7199 u80 80),(R u57 Z3030 57),(R u57 Z3030 57)⟩,Z4464⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z4606 u107 107) u117 117),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1060,(R Z5557 u107 107),Z1060,Z1060⟩,⟨Z2052,Z6184,Z2052,Z2052⟩,⟨(R u62 Z3181 62),(R Z7411 u80 80),(R u62 Z3181 62),(R u62 Z3181 62)⟩⟩,⟨⟨Z290,(R (R Z5028 u107 107) u127 127),Z290,Z290⟩,⟨(R u91 Z1381 91),Z5696,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R u126 Z2382 126),Z6468,(R u126 Z2382 126),(R u126 Z2382 126)⟩,Z3512⟩,⟨⟨(R u91 Z531 91),(R (R Z5168 u84 84) u117 117),(R u91 Z531 91),(R u91 Z531 91)⟩,⟨(R u65 Z1692 65),(R Z5796 u107 107),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u55 Z2632 55),Z6761,(R u55 Z2632 55),(R u55 Z2632 55)⟩,Z3823⟩,⟨⟨(R u71 Z751 71),(R Z5306 u127 127),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1863,(R Z5972 u80 80),Z1863,Z1863⟩,⟨(R u55 Z2851 55),Z6920,(R u55 Z2851 55),(R u55 Z2851 55)⟩,Z4200⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4672 u127 127),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1113,(R Z5588 u106 106),Z1113,Z1113⟩,⟨(R u121 Z2126 121),(R Z6252 u24 24),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u126 Z3210 126),(R Z7515 u24 24),(R u126 Z3210 126),(R u126 Z3210 126)⟩⟩,⟨⟨(R u71 Z322 71),(R (R Z5063 u84 84) u106 106),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R Z1470 u30 30),(R (R Z5721 u107 107) u117 117),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R (R Z2450 u107 107) u127 127),(R Z6544 u28 28),(R (R Z2450 u107 107) u127 127),(R (R Z2450 u107 107) u127 127)⟩,Z3593⟩,⟨⟨Z615,(R Z5195 u90 90),Z615,Z615⟩,⟨Z1750,Z5821,Z1750,Z1750⟩,⟨(R u56 Z2672 56),(R Z6796 u28 28),(R u56 Z2672 56),(R u56 Z2672 56)⟩,Z3868⟩,⟨⟨(R u65 Z843 65),(R (R Z5369 u90 90) u117 117),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1919,Z6020,Z1919,Z1919⟩,⟨(R u57 Z2948 57),(R Z7053 u80 80),(R u57 Z2948 57),(R u57 Z2948 57)⟩,(R Z4288 u90 90)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R Z4905 u84 84) u90 90),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u7 Z1146 7),Z5625,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u44 Z2248 44),(R Z6316 u80 80),(R u44 Z2248 44),(R u44 Z2248 44)⟩,⟨Z3335,(R (R Z7692 u24 24) u28 28),Z3335,Z3335⟩⟩,⟨⟨(R u7 Z341 7),(R (R Z5111 u84 84) u117 117),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1556,(R (R Z5753 u106 106) u107 107),Z1556,Z1556⟩,⟨(R (R Z2506 u80 80) u108 108),Z6636,(R (R Z2506 u80 80) u108 108),(R (R Z2506 u80 80) u108 108)⟩,Z3645⟩,⟨⟨Z652,Z5247,Z652,Z652⟩,⟨Z1797,(R Z5846 u127 127),Z1797,Z1797⟩,⟨(R (R Z2717 u84 84) u120 120),(R Z6836 u24 24),(R (R Z2717 u84 84) u120 120),(R (R Z2717 u84 84) u120 120)⟩,Z4068⟩,⟨⟨Z885,(R Z5391 u90 90),Z885,Z885⟩,⟨Z1962,Z6080,Z1962,Z1962⟩,⟨(R u121 Z2964 121),(R (R Z7118 u24 24) u28 28),(R u121 Z2964 121),(R u121 Z2964 121)⟩,Z4400⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4989,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R (R Z1234 u84 84) u120 120),(R (R Z5663 u106 106) u107 107),(R (R Z1234 u84 84) u120 120),(R (R Z1234 u84 84) u120 120)⟩,⟨Z2308,Z6384,Z2308,Z2308⟩,⟨Z3446,Z7824,Z3446,Z3446⟩⟩,⟨⟨(R u65 Z428 65),(R (R Z5150 u84 84) u106 106),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1633,(R (R Z5773 u106 106) u127 127),Z1633,Z1633⟩,⟨Z2584,(R Z6733 u80 80),Z2584,Z2584⟩,Z3735⟩,⟨⟨Z705,(R (R Z5281 u107 107) u117 117),Z705,Z705⟩,⟨Z1828,Z5890,Z1828,Z1828⟩,⟨(R u62 (R u56 Z2787 56) 62),Z6884,(R u62 (R u56 Z2787 56) 62),(R u62 (R u56 Z2787 56) 62)⟩,(R Z4142 u84 84)⟩,⟨⟨(R Z966 u84 84),(R (R (R Z5414 u90 90) u117 117) u127 127),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u55 (R u7 Z1993 7) 55),(R Z6126 u24 24),(R u55 (R u7 Z1993 7) 55),(R u55 (R u7 Z1993 7) 55)⟩,⟨(R u121 (R u91 Z3059 91) 121),(R (R Z7238 u24 24) u28 28),(R u121 (R u91 Z3059 91) 121),(R u121 (R u91 Z3059 91) 121)⟩,Z4486⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),(R Z4562 u106 106),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R (R Z992 u24 24) u28 28),(R Z5531 u127 127),(R (R Z992 u24 24) u28 28),(R (R Z992 u24 24) u28 28)⟩,⟨(R u71 Z2010 71),Z6144,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨Z3119,(R Z7254 u28 28),Z3119,Z3119⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R Z5003 u107 107),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u121 (R u91 Z1277 91) 121),(R (R Z5671 u106 106) u127 127),(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩,⟨(R Z2319 u46 46),(R Z6412 u28 28),(R Z2319 u46 46),(R Z2319 u46 46)⟩,Z3456⟩,⟨⟨(R u12 Z453 12),(R (R (R Z5156 u84 84) u106 106) u127 127),(R u12 Z453 12),(R u12 Z453 12)⟩,⟨(R Z1656 u80 80),(R (R Z5779 u106 106) u117 117),(R Z1656 u80 80),(R Z1656 u80 80)⟩,⟨Z2607,Z6740,Z2607,Z2607⟩,Z3763⟩,⟨⟨(R u7 Z716 7),(R Z5288 u117 117),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u44 Z1835 44),(R Z5910 u24 24),(R u44 Z1835 44),(R u44 Z1835 44)⟩,⟨(R u126 Z2816 126),Z6889,(R u126 Z2816 126),(R u126 Z2816 126)⟩,(R Z4162 u84 84)⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4636 u117 117),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z1075 u117 117),(R Z5565 u127 127),(R Z1075 u117 117),(R Z1075 u117 117)⟩,⟨Z2069,Z6200,Z2069,Z2069⟩,⟨(R u126 Z3199 126),(R (R Z7442 u24 24) u80 80),(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨Z295,(R Z5035 u127 127),Z295,Z295⟩,⟨(R u91 Z1390 91),(R Z5707 u127 127),(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2401,(R (R Z6495 u24 24) u28 28),Z2401,Z2401⟩,Z3528⟩,⟨⟨(R u12 Z551 12),(R Z5176 u84 84),(R u12 Z551 12),(R u12 Z551 12)⟩,⟨(R u65 Z1701 65),(R Z5805 u107 107),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2655,(R Z6768 u24 24),Z2655,Z2655⟩,Z3830⟩,⟨⟨Z774,(R Z5346 u90 90),Z774,Z774⟩,⟨Z1871,(R Z5986 u24 24),Z1871,Z1871⟩,⟨(R u57 Z2936 57),Z6959,(R u57 Z2936 57),(R u57 Z2936 57)⟩,Z4236⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4692 u127 127),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1121,Z5600,Z1121,Z1121⟩,⟨(R u44 Z2194 44),Z6272,(R u44 Z2194 44),(R u44 Z2194 44)⟩,⟨(R u126 Z3302 126),(R Z7567 u24 24),(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨(R u71 Z328 71),(R (R Z5075 u84 84) u90 90),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1497,Z5732,Z1497,Z1497⟩,⟨(R u44 Z2459 44),Z6572,(R u44 Z2459 44),(R u44 Z2459 44)⟩,Z3611⟩,⟨⟨Z628,(R Z5200 u90 90),Z628,Z628⟩,⟨Z1761,(R Z5827 u127 127),Z1761,Z1761⟩,⟨Z2681,(R Z6808 u28 28),Z2681,Z2681⟩,Z3877⟩,⟨⟨(R u65 Z853 65),(R (R Z5375 u90 90) u106 106),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1924,Z6032,Z1924,Z1924⟩,⟨(R u121 Z2953 121),(R Z7069 u80 80),(R u121 Z2953 121),(R u121 Z2953 121)⟩,(R Z4308 u90 90)⟩⟩,⟨⟨⟨Z157,(R Z4921 u90 90),Z157,Z157⟩,⟨(R u71 Z1163 71),(R Z5631 u127 127),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u44 Z2253 44),(R Z6337 u80 80),(R u44 Z2253 44),(R u44 Z2253 44)⟩,⟨Z3373,(R Z7713 u24 24),Z3373,Z3373⟩⟩,⟨⟨(R u71 Z366 71),(R (R Z5123 u84 84) u117 117),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R Z1579 u27 27),(R (R Z5759 u106 106) u107 107),(R Z1579 u27 27),(R Z1579 u27 27)⟩,⟨(R u57 Z2521 57),Z6668,(R u57 Z2521 57),(R u57 Z2521 57)⟩,Z3665⟩,⟨⟨(R (R Z675 u30 30) u46 46),(R Z5258 u106 106),(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨(R Z1817 u107 107),Z5855,(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨(R u55 Z2731 55),(R Z6846 u28 28),(R u55 Z2731 55),(R u55 Z2731 55)⟩,Z4092⟩,⟨⟨(R Z913 u84 84),(R Z5397 u90 90),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1973,Z6106,Z1973,Z1973⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z7132 u28 28),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩,Z4416⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4584 u106 106),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1032,(R Z5541 u127 127),Z1032,Z1032⟩,⟨(R u71 Z2021 71),Z6162,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨Z3124,(R Z7295 u80 80),Z3124,Z3124⟩⟩,⟨⟨Z267,(R Z5016 u106 106),Z267,Z267⟩,⟨(R (R Z1311 u28 28) u30 30),(R (R Z5679 u107 107) u127 127),(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨Z2336,Z6428,Z2336,Z2336⟩,Z3498⟩,⟨⟨(R (R Z487 u76 76) u90 90),(R (R Z5160 u84 84) u107 107),(R (R Z487 u76 76) u90 90),(R (R Z487 u76 76) u90 90)⟩,⟨(R u1 Z1666 1),(R (R (R Z5785 u106 106) u117 117) u127 127),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2612,(R Z6749 u80 80),Z2612,Z2612⟩,Z3782⟩,⟨⟨(R u7 Z723 7),(R Z5294 u117 117),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1847,Z5956,Z1847,Z1847⟩,⟨(R u56 (R u55 Z2827 55) 56),Z6893,(R u56 (R u55 Z2827 55) 56),(R u56 (R u55 Z2827 55) 56)⟩,(R (R Z4176 u84 84) u117 117)⟩⟩,⟨⟨⟨Z35,Z4650,Z35,Z35⟩,⟨(R (R Z1100 u24 24) u30 30),Z5575,(R (R Z1100 u24 24) u30 30),(R (R Z1100 u24 24) u30 30)⟩,⟨(R Z2079 u120 120),Z6216,(R Z2079 u120 120),(R Z2079 u120 120)⟩,⟨(R u126 Z3203 126),(R (R Z7451 u28 28) u80 80),(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨(R u7 Z305 7),(R Z5047 u117 117),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u91 Z1427 91),(R Z5711 u106 106),(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2413,(R Z6508 u24 24),Z2413,Z2413⟩,Z3564⟩,⟨⟨(R u44 (R u12 Z559 12) 44),(R (R Z5182 u84 84) u127 127),(R u44 (R u12 Z559 12) 44),(R u44 (R u12 Z559 12) 44)⟩,⟨Z1723,(R (R Z5810 u107 107) u127 127),Z1723,Z1723⟩,⟨Z2663,(R Z6786 u80 80),Z2663,Z2663⟩,Z3858⟩,⟨⟨Z811,(R Z5355 u90 90),Z811,Z811⟩,⟨Z1893,Z5996,Z1893,Z1893⟩,⟨(R u57 Z2941 57),Z7017,(R u57 Z2941 57),(R u57 Z2941 57)⟩,(R Z4264 u90 90)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4707 u127 127),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1126,(R (R Z5613 u106 106) u117 117),Z1126,Z1126⟩,⟨Z2206,(R Z6296 u80 80),Z2206,Z2206⟩,⟨Z3318,(R Z7595 u28 28),Z3318,Z3318⟩⟩,⟨⟨(R u71 Z332 71),(R (R Z5081 u84 84) u90 90),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u126 Z1535 126),(R Z5739 u117 117),(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨Z2482,Z6592,Z2482,Z2482⟩,Z3616⟩,⟨⟨Z641,(R (R Z5207 u90 90) u127 127),Z641,Z641⟩,⟨Z1765,(R (R Z5834 u117 117) u127 127),Z1765,Z1765⟩,⟨(R u56 Z2685 56),Z6826,(R u56 Z2685 56),(R u56 Z2685 56)⟩,Z3881⟩,⟨⟨Z864,(R (R Z5380 u90 90) u106 106),Z864,Z864⟩,⟨Z1931,Z6048,Z1931,Z1931⟩,⟨(R u121 Z2957 121),(R Z7075 u80 80),(R u121 Z2957 121),(R u121 Z2957 121)⟩,Z4376⟩⟩,⟨⟨⟨Z164,(R (R Z4948 u90 90) u117 117),Z164,Z164⟩,⟨Z1210,(R Z5648 u117 117),Z1210,Z1210⟩,⟨(R u44 (R u12 Z2257 12) 44),Z6356,(R u44 (R u12 Z2257 12) 44),(R u44 (R u12 Z2257 12) 44)⟩,⟨Z3385,(R Z7741 u28 28),Z3385,Z3385⟩⟩,⟨⟨(R u1 Z392 1),(R Z5136 u84 84),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u91 Z1590 91),(R Z5763 u106 106),(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R u121 Z2542 121),Z6715,(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3689⟩,⟨⟨Z684,(R (R Z5268 u106 106) u107 107),Z684,Z684⟩,⟨Z1821,(R Z5862 u127 127),Z1821,Z1821⟩,⟨Z2772,Z6861,Z2772,Z2772⟩,Z4114⟩,⟨⟨Z917,(R (R Z5402 u90 90) u127 127),Z917,Z917⟩,⟨Z1977,(R Z6111 u80 80),Z1977,Z1977⟩,⟨(R u57 Z3020 57),(R (R Z7191 u24 24) u80 80),(R u57 Z3020 57),(R u57 Z3020 57)⟩,(R Z4436 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4596 u107 107),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1049,(R Z5549 u106 106),Z1049,Z1049⟩,⟨(R u56 Z2042 56),(R Z6176 u80 80),(R u56 Z2042 56),(R u56 Z2042 56)⟩,⟨(R u62 (R u57 Z3131 57) 62),Z7326,(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨Z271,(R Z5021 u107 107),Z271,Z271⟩,⟨(R u91 Z1372 91),(R Z5689 u117 117),(R u91 Z1372 91),(R u91 Z1372 91)⟩,⟨Z2346,(R Z6456 u28 28),Z2346,Z2346⟩,Z3505⟩,⟨⟨(R (R (R Z492 u76 76) u90 90) u106 106),(R Z5165 u84 84),(R (R (R Z492 u76 76) u90 90) u106 106),(R (R (R Z492 u76 76) u90 90) u106 106)⟩,⟨(R u1 Z1677 1),(R (R Z5792 u107 107) u117 117),(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨Z2623,Z6757,Z2623,Z2623⟩,Z3806⟩,⟨⟨(R u71 Z746 71),Z5301,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1854,Z5964,Z1854,Z1854⟩,⟨(R u55 Z2836 55),Z6898,(R u55 Z2836 55),(R u55 Z2836 55)⟩,(R (R Z4188 u84 84) u127 127)⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4666,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1105,(R Z5582 u117 117),Z1105,Z1105⟩,⟨(R u57 Z2086 57),Z6240,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u126 Z3207 126),(R Z7501 u24 24),(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R u71 Z319 71),(R (R Z5053 u117 117) u127 127),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1459,(R (R Z5716 u106 106) u127 127),Z1459,Z1459⟩,⟨Z2429,(R Z6526 u24 24),Z2429,Z2429⟩,Z3570⟩,⟨⟨Z605,(R (R Z5188 u84 84) u117 117),Z605,Z605⟩,⟨Z1735,Z5817,Z1735,Z1735⟩,⟨(R u56 Z2667 56),Z6793,(R u56 Z2667 56),(R u56 Z2667 56)⟩,Z3862⟩,⟨⟨(R u1 Z828 1),(R (R Z5364 u90 90) u107 107),(R u1 Z828 1),(R u1 Z828 1)⟩,⟨Z1898,Z6004,Z1898,Z1898⟩,⟨(R u57 Z2945 57),(R Z7043 u28 28),(R u57 Z2945 57),(R u57 Z2945 57)⟩,(R (R Z4278 u90 90) u107 107)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z4718 u117 117) u127 127),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u7 Z1141 7),(R Z5618 u107 107),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u44 Z2245 44),(R (R Z6308 u24 24) u80 80),(R u44 Z2245 44),(R u44 Z2245 44)⟩,⟨Z3326,(R (R Z7689 u24 24) u28 28),Z3326,Z3326⟩⟩,⟨⟨(R u7 Z336 7),(R (R (R Z5087 u84 84) u90 90) u127 127),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u126 Z1546 126),(R Z5746 u127 127),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R (R Z2503 u80 80) u108 108),Z6620,(R (R Z2503 u80 80) u108 108),(R (R Z2503 u80 80) u108 108)⟩,Z3632⟩,⟨⟨Z649,Z5239,Z649,Z649⟩,⟨Z1789,Z5841,Z1789,Z1789⟩,⟨Z2706,(R Z6832 u24 24),Z2706,Z2706⟩,Z4056⟩,⟨⟨Z878,(R (R (R Z5386 u90 90) u107 107) u117 117),Z878,Z878⟩,⟨Z1954,Z6068,Z1954,Z1954⟩,⟨(R u121 Z2961 121),(R Z7085 u28 28),(R u121 Z2961 121),(R u121 Z2961 121)⟩,Z4390⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u84 84),Z4971,(R (R Z191 u76 76) u84 84),(R (R Z191 u76 76) u84 84)⟩,⟨(R (R Z1231 u84 84) u120 120),(R Z5659 u117 117),(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,⟨(R u44 (R u12 Z2261 12) 44),Z6368,(R u44 (R u12 Z2261 12) 44),(R u44 (R u12 Z2261 12) 44)⟩,⟨Z3425,Z7798,Z3425,Z3425⟩⟩,⟨⟨(R u65 Z418 65),(R (R Z5147 u84 84) u127 127),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R (R (R (R Z1628 u24 24) u28 28) u30 30) u64 64),(R Z5768 u106 106),(R (R (R (R Z1628 u24 24) u28 28) u30 30) u64 64),(R (R (R (R Z1628 u24 24) u28 28) u30 30) u64 64)⟩,⟨Z2576,Z6724,Z2576,Z2576⟩,Z3710⟩,⟨⟨(R Z702 u80 80),(R Z5275 u106 106),(R Z702 u80 80),(R Z702 u80 80)⟩,⟨Z1825,(R (R Z5871 u117 117) u127 127),Z1825,Z1825⟩,⟨(R u62 Z2781 62),Z6871,(R u62 Z2781 62),(R u62 Z2781 62)⟩,(R (R Z4128 u84 84) u90 90)⟩,⟨⟨(R Z942 u27 27),(R (R Z5408 u90 90) u117 117),(R Z942 u27 27),(R Z942 u27 27)⟩,⟨(R u55 (R u7 Z1987 7) 55),Z6118,(R u55 (R u7 Z1987 7) 55),(R u55 (R u7 Z1987 7) 55)⟩,⟨(R u57 Z3032 57),(R Z7200 u80 80),(R u57 Z3032 57),(R u57 Z3032 57)⟩,Z4472⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4614 u107 107),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1070,Z5560,Z1070,Z1070⟩,⟨Z2057,Z6188,Z2057,Z2057⟩,⟨(R (R u62 (R (R Z3194 u30 30) u46 46) 62) u64 64),(R (R Z7412 u24 24) u80 80),(R (R u62 (R (R Z3194 u30 30) u46 46) 62) u64 64),(R (R u62 (R (R Z3194 u30 30) u46 46) 62) u64 64)⟩⟩,⟨⟨Z291,Z5029,Z291,Z291⟩,⟨(R u91 Z1384 91),(R Z5698 u117 117),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R u126 Z2384 126),Z6472,(R u126 Z2384 126),(R u126 Z2384 126)⟩,Z3519⟩,⟨⟨(R (R Z541 u76 76) u107 107),(R (R Z5171 u84 84) u127 127),(R (R Z541 u76 76) u107 107),(R (R Z541 u76 76) u107 107)⟩,⟨(R u65 Z1694 65),(R (R Z5798 u107 107) u117 117),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2642,Z6762,Z2642,Z2642⟩,Z3824⟩,⟨⟨(R Z754 u80 80),(R Z5308 u117 117),(R Z754 u80 80),(R Z754 u80 80)⟩,⟨(R Z1865 u108 108),Z5974,(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨(R u56 (R u55 Z2881 55) 56),(R Z6932 u80 80),(R u56 (R u55 Z2881 55) 56),(R u56 (R u55 Z2881 55) 56)⟩,Z4208⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4676,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1114,(R Z5589 u107 107),Z1114,Z1114⟩,⟨(R u121 Z2128 121),(R Z6256 u28 28),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u55 Z3228 55),(R Z7516 u24 24),(R u55 Z3228 55),(R u55 Z3228 55)⟩⟩,⟨⟨(R u71 Z324 71),(R (R Z5064 u84 84) u107 107),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R Z1472 u30 30),(R Z5723 u107 107),(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨(R Z2451 u127 127),(R Z6548 u28 28),(R Z2451 u127 127),(R Z2451 u127 127)⟩,Z3596⟩,⟨⟨Z620,(R Z5196 u90 90),Z620,Z620⟩,⟨Z1751,(R Z5822 u127 127),Z1751,Z1751⟩,⟨(R u56 Z2673 56),Z6797,(R u56 Z2673 56),(R u56 Z2673 56)⟩,Z3873⟩,⟨⟨(R u65 Z845 65),(R Z5371 u90 90),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R Z1920 u117 117),Z6022,(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨(R u121 Z2949 121),Z7054,(R u121 Z2949 121),(R u121 Z2949 121)⟩,(R Z4292 u90 90)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z4911 u84 84) u106 106),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u55 (R u7 Z1148 7) 55),Z5626,(R u55 (R u7 Z1148 7) 55),(R u55 (R u7 Z1148 7) 55)⟩,⟨(R u44 (R u12 Z2249 12) 44),(R Z6320 u80 80),(R u44 (R u12 Z2249 12) 44),(R u44 (R u12 Z2249 12) 44)⟩,⟨Z3341,(R (R Z7694 u24 24) u28 28),Z3341,Z3341⟩⟩,⟨⟨(R u7 Z343 7),(R Z5113 u84 84),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1557,(R (R Z5754 u106 106) u107 107),Z1557,Z1557⟩,⟨Z2507,Z6644,Z2507,Z2507⟩,Z3647⟩,⟨⟨Z653,(R Z5249 u107 107),Z653,Z653⟩,⟨(R Z1813 u107 107),(R Z5848 u117 117),(R Z1813 u107 107),(R Z1813 u107 107)⟩,⟨(R (R Z2718 u84 84) u120 120),(R Z6837 u24 24),(R (R Z2718 u84 84) u120 120),(R (R Z2718 u84 84) u120 120)⟩,Z4072⟩,⟨⟨Z897,(R Z5392 u90 90),Z897,Z897⟩,⟨Z1963,Z6084,Z1963,Z1963⟩,⟨(R u62 (R u57 Z2966 57) 62),(R Z7121 u24 24),(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩,Z4404⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4992 u106 106),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1235,(R Z5665 u106 106),Z1235,Z1235⟩,⟨Z2310,Z6392,Z2310,Z2310⟩,Z3447⟩,⟨⟨(R u65 Z431 65),(R (R Z5151 u84 84) u106 106),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1637,(R Z5774 u106 106),Z1637,Z1637⟩,⟨Z2585,Z6734,Z2585,Z2585⟩,Z3738⟩,⟨⟨(R u7 Z707 7),(R Z5283 u107 107),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u44 Z1829 44),(R Z5894 u80 80),(R u44 Z1829 44),(R u44 Z1829 44)⟩,⟨(R u62 Z2789 62),Z6885,(R u62 Z2789 62),(R u62 Z2789 62)⟩,(R (R Z4150 u84 84) u106 106)⟩,⟨⟨Z973,(R (R Z5417 u90 90) u127 127),Z973,Z973⟩,⟨(R u7 Z1995 7),(R Z6128 u24 24),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z3071,(R Z7241 u24 24),Z3071,Z3071⟩,(R Z4514 u106 106)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),(R Z4564 u106 106),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R (R Z996 u24 24) u28 28),Z5537,(R (R Z996 u24 24) u28 28),(R (R Z996 u24 24) u28 28)⟩,⟨(R u71 Z2012 71),Z6148,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R Z3120 u108 108),Z7270,(R Z3120 u108 108),(R Z3120 u108 108)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z5008 u117 117),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u121 Z1279 121),(R Z5673 u107 107),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R Z2320 u46 46),Z6416,(R Z2320 u46 46),(R Z2320 u46 46)⟩,Z3458⟩,⟨⟨(R u12 Z456 12),(R (R Z5157 u84 84) u107 107),(R u12 Z456 12),(R u12 Z456 12)⟩,⟨(R Z1658 u80 80),(R Z5781 u106 106),(R Z1658 u80 80),(R Z1658 u80 80)⟩,⟨Z2608,Z6741,Z2608,Z2608⟩,Z3776⟩,⟨⟨(R u7 Z719 7),Z5290,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u44 Z1836 44),Z5918,(R u44 Z1836 44),(R u44 Z1836 44)⟩,⟨(R u126 Z2818 126),(R Z6890 u24 24),(R u126 Z2818 126),(R u126 Z2818 126)⟩,(R Z4168 u84 84)⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4644,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1076,Z5570,Z1076,Z1076⟩,⟨Z2071,Z6204,Z2071,Z2071⟩,⟨(R u126 Z3200 126),(R (R Z7446 u28 28) u80 80),(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨Z296,Z5040,Z296,Z296⟩,⟨(R u91 Z1391 91),(R (R Z5708 u106 106) u107 107),(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2402,(R (R Z6496 u24 24) u28 28),Z2402,Z2402⟩,Z3530⟩,⟨⟨(R u44 (R u12 Z553 12) 44),(R (R Z5177 u84 84) u127 127),(R u44 (R u12 Z553 12) 44),(R u44 (R u12 Z553 12) 44)⟩,⟨(R u65 Z1703 65),(R (R Z5806 u107 107) u127 127),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R Z2660 u119 119),(R Z6779 u80 80),(R Z2660 u119 119),(R Z2660 u119 119)⟩,Z3832⟩,⟨⟨(R u12 Z775 12),(R Z5350 u90 90),(R u12 Z775 12),(R u12 Z775 12)⟩,⟨Z1876,(R Z5988 u24 24),Z1876,Z1876⟩,⟨(R u57 Z2938 57),Z6965,(R u57 Z2938 57),(R u57 Z2938 57)⟩,(R Z4238 u117 117)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4695 u117 117),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1123,Z5606,Z1123,Z1123⟩,⟨(R u44 Z2196 44),Z6276,(R u44 Z2196 44),(R u44 Z2196 44)⟩,⟨(R u126 Z3303 126),(R (R Z7578 u24 24) u28 28),(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨(R u71 Z329 71),(R (R (R Z5078 u84 84) u90 90) u106 106),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1498,(R Z5734 u117 117),Z1498,Z1498⟩,⟨(R u44 Z2461 44),Z6576,(R u44 Z2461 44),(R u44 Z2461 44)⟩,Z3613⟩,⟨⟨Z631,(R Z5201 u90 90),Z631,Z631⟩,⟨(R Z1762 u106 106),(R Z5828 u117 117),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨Z2682,Z6809,Z2682,Z2682⟩,Z3878⟩,⟨⟨(R u65 Z854 65),(R (R Z5376 u90 90) u106 106),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1925,Z6036,Z1925,Z1925⟩,⟨(R u121 Z2954 121),(R Z7070 u80 80),(R u121 Z2954 121),(R u121 Z2954 121)⟩,(R (R Z4310 u90 90) u127 127)⟩⟩,⟨⟨⟨(R u12 Z158 12),(R Z4927 u106 106),(R u12 Z158 12),(R u12 Z158 12)⟩,⟨(R u71 Z1167 71),Z5632,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u44 Z2254 44),(R Z6340 u80 80),(R u44 Z2254 44),(R u44 Z2254 44)⟩,⟨Z3380,(R Z7715 u24 24),Z3380,Z3380⟩⟩,⟨⟨(R u71 Z367 71),(R Z5125 u84 84),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u91 Z1580 91),(R (R (R Z5760 u106 106) u107 107) u127 127),(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨(R u57 Z2522 57),Z6680,(R u57 Z2522 57),(R u57 Z2522 57)⟩,Z3670⟩,⟨⟨(R (R Z677 u30 30) u46 46),Z5261,(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨Z1818,(R Z5856 u127 127),Z1818,Z1818⟩,⟨(R u55 Z2732 55),Z6856,(R u55 Z2732 55),(R u55 Z2732 55)⟩,Z4096⟩,⟨⟨(R (R Z914 u84 84) u90 90),(R Z5398 u90 90),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨Z1974,Z6107,Z1974,Z1974⟩,⟨(R u126 (R u121 Z2996 121) 126),(R Z7134 u28 28),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩,(R Z4420 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4586 u106 106) u127 127),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1044,(R (R Z5542 u106 106) u107 107),Z1044,Z1044⟩,⟨(R Z2024 u119 119),Z6164,(R Z2024 u119 119),(R Z2024 u119 119)⟩,⟨(R u62 (R u57 Z3125 57) 62),(R (R Z7296 u24 24) u80 80),(R u62 (R u57 Z3125 57) 62),(R u62 (R u57 Z3125 57) 62)⟩⟩,⟨⟨Z268,(R (R Z5017 u106 106) u117 117),Z268,Z268⟩,⟨(R Z1312 u28 28),(R Z5683 u117 117),(R Z1312 u28 28),(R Z1312 u28 28)⟩,⟨Z2342,Z6432,Z2342,Z2342⟩,Z3500⟩,⟨⟨(R (R (R Z489 u76 76) u90 90) u106 106),(R (R (R Z5161 u84 84) u107 107) u117 117),(R (R (R Z489 u76 76) u90 90) u106 106),(R (R (R Z489 u76 76) u90 90) u106 106)⟩,⟨(R u1 Z1672 1),(R (R Z5788 u106 106) u127 127),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2613,(R Z6753 u24 24),Z2613,Z2613⟩,Z3783⟩,⟨⟨(R u7 Z725 7),Z5296,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1848,Z5958,Z1848,Z1848⟩,⟨(R u56 (R u55 Z2830 55) 56),Z6894,(R u56 (R u55 Z2830 55) 56),(R u56 (R u55 Z2830 55) 56)⟩,(R Z4182 u84 84)⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4654,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z1101 u30 30),(R Z5576 u127 127),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨(R Z2080 u120 120),Z6224,(R Z2080 u120 120),(R Z2080 u120 120)⟩,⟨(R u126 Z3204 126),(R Z7466 u80 80),(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R u7 Z306 7),Z5049,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R (R (R Z1446 u76 76) u84 84) u90 90),(R Z5712 u106 106),(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90)⟩,⟨Z2425,(R Z6512 u24 24),Z2425,Z2425⟩,Z3566⟩,⟨⟨(R u44 (R u12 Z561 12) 44),(R (R Z5183 u84 84) u117 117),(R u44 (R u12 Z561 12) 44),(R u44 (R u12 Z561 12) 44)⟩,⟨Z1724,(R (R Z5812 u107 107) u117 117),Z1724,Z1724⟩,⟨(R Z2664 u119 119),(R Z6788 u80 80),(R Z2664 u119 119),(R Z2664 u119 119)⟩,Z3859⟩,⟨⟨(R u1 Z814 1),(R (R Z5359 u90 90) u117 117),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1894,Z5998,Z1894,Z1894⟩,⟨(R u57 Z2942 57),(R Z7038 u80 80),(R u57 Z2942 57),(R u57 Z2942 57)⟩,(R Z4266 u90 90)⟩⟩,⟨⟨⟨Z87,(R Z4708 u127 127),Z87,Z87⟩,⟨Z1127,(R Z5615 u106 106),Z1127,Z1127⟩,⟨Z2207,(R Z6300 u80 80),Z2207,Z2207⟩,⟨Z3319,(R Z7634 u24 24),Z3319,Z3319⟩⟩,⟨⟨(R u71 Z333 71),(R (R Z5082 u84 84) u90 90),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u126 Z1536 126),Z5741,(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨Z2488,Z6596,Z2488,Z2488⟩,Z3617⟩,⟨⟨Z644,Z5223,Z644,Z644⟩,⟨Z1779,(R Z5837 u127 127),Z1779,Z1779⟩,⟨Z2694,(R (R Z6829 u24 24) u28 28),Z2694,Z2694⟩,Z3882⟩,⟨⟨Z868,(R (R (R Z5381 u90 90) u106 106) u127 127),Z868,Z868⟩,⟨Z1937,Z6052,Z1937,Z1937⟩,⟨(R u121 Z2958 121),(R Z7076 u80 80),(R u121 Z2958 121),(R u121 Z2958 121)⟩,(R Z4382 u106 106)⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),(R Z4950 u90 90),(R (R Z188 u76 76) u84 84),(R (R Z188 u76 76) u84 84)⟩,⟨Z1222,(R (R Z5649 u117 117) u127 127),Z1222,Z1222⟩,⟨(R u44 (R u12 Z2258 12) 44),(R Z6359 u24 24),(R u44 (R u12 Z2258 12) 44),(R u44 (R u12 Z2258 12) 44)⟩,⟨Z3386,(R Z7749 u28 28),Z3386,Z3386⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z5138 u84 84) u106 106),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u91 Z1591 91),(R (R Z5764 u106 106) u117 117),(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨(R u121 Z2547 121),(R Z6716 u80 80),(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3690⟩,⟨⟨(R Z699 u80 80),(R Z5269 u106 106),(R Z699 u80 80),(R Z699 u80 80)⟩,⟨Z1822,(R Z5864 u117 117),Z1822,Z1822⟩,⟨(R u62 (R u56 Z2774 56) 62),Z6863,(R u62 (R u56 Z2774 56) 62),(R u62 (R u56 Z2774 56) 62)⟩,Z4115⟩,⟨⟨(R Z938 u27 27),(R (R Z5404 u90 90) u117 117),(R Z938 u27 27),(R Z938 u27 27)⟩,⟨(R u7 Z1981 7),(R Z6112 u80 80),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u57 Z3021 57),(R (R Z7192 u28 28) u80 80),(R u57 Z3021 57),(R u57 Z3021 57)⟩,Z4448⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4598 u107 107),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1051,(R Z5552 u107 107),Z1051,Z1051⟩,⟨(R u56 Z2044 56),Z6178,(R u56 Z2044 56),(R u56 Z2044 56)⟩,⟨(R u126 (R u121 Z3156 121) 126),(R (R Z7343 u24 24) u28 28),(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨Z287,(R (R Z5025 u107 107) u117 117),Z287,Z287⟩,⟨(R u91 Z1373 91),Z5691,(R u91 Z1373 91),(R u91 Z1373 91)⟩,⟨Z2347,Z6460,Z2347,Z2347⟩,Z3506⟩,⟨⟨Z493,(R Z5166 u84 84),Z493,Z493⟩,⟨(R u1 Z1678 1),(R Z5794 u107 107),(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨(R u55 Z2625 55),Z6758,(R u55 Z2625 55),(R u55 Z2625 55)⟩,Z3808⟩,⟨⟨(R u71 Z748 71),(R Z5302 u127 127),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1857,Z5968,Z1857,Z1857⟩,⟨(R u55 Z2839 55),Z6899,(R u55 Z2839 55),(R u55 Z2839 55)⟩,(R Z4190 u90 90)⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4668,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1106,(R (R Z5583 u117 117) u127 127),Z1106,Z1106⟩,⟨(R u57 Z2089 57),Z6244,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u126 Z3208 126),(R (R Z7512 u24 24) u28 28),(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨(R u71 Z320 71),(R Z5056 u127 127),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1461,(R Z5718 u107 107),Z1461,Z1461⟩,⟨Z2431,(R Z6528 u24 24),Z2431,Z2431⟩,Z3589⟩,⟨⟨Z606,(R (R (R Z5189 u84 84) u117 117) u127 127),Z606,Z606⟩,⟨Z1741,Z5818,Z1741,Z1741⟩,⟨Z2670,Z6794,Z2670,Z2670⟩,Z3864⟩,⟨⟨(R u1 Z830 1),(R Z5366 u90 90),(R u1 Z830 1),(R u1 Z830 1)⟩,⟨Z1899,Z6008,Z1899,Z1899⟩,⟨(R u57 Z2946 57),Z7046,(R u57 Z2946 57),(R u57 Z2946 57)⟩,(R (R Z4280 u90 90) u107 107)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4730 u127 127),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u7 Z1143 7),(R (R Z5621 u107 107) u117 117),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u44 (R u12 Z2246 12) 44),(R (R Z6310 u28 28) u80 80),(R u44 (R u12 Z2246 12) 44),(R u44 (R u12 Z2246 12) 44)⟩,⟨Z3328,(R (R Z7690 u24 24) u28 28),Z3328,Z3328⟩⟩,⟨⟨(R u7 Z338 7),(R (R Z5105 u84 84) u106 106),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1553,(R Z5748 u117 117),Z1553,Z1553⟩,⟨(R Z2504 u80 80),Z6622,(R Z2504 u80 80),(R Z2504 u80 80)⟩,Z3642⟩,⟨⟨Z650,Z5240,Z650,Z650⟩,⟨Z1790,(R Z5842 u127 127),Z1790,Z1790⟩,⟨(R (R Z2714 u84 84) u120 120),(R Z6833 u24 24),(R (R Z2714 u84 84) u120 120),(R (R Z2714 u84 84) u120 120)⟩,(R Z4058 u90 90)⟩,⟨⟨Z879,(R (R Z5388 u90 90) u107 107),Z879,Z879⟩,⟨Z1957,Z6072,Z1957,Z1957⟩,⟨(R u121 Z2962 121),(R Z7096 u24 24),(R u121 Z2962 121),(R u121 Z2962 121)⟩,Z4392⟩⟩,⟨⟨⟨(R (R Z192 u76 76) u84 84),(R Z4975 u117 117),(R (R Z192 u76 76) u84 84),(R (R Z192 u76 76) u84 84)⟩,⟨(R Z1232 u120 120),Z5661,(R Z1232 u120 120),(R Z1232 u120 120)⟩,⟨(R u44 (R u12 Z2262 12) 44),Z6376,(R u44 (R u12 Z2262 12) 44),(R u44 (R u12 Z2262 12) 44)⟩,⟨Z3427,Z7800,Z3427,Z3427⟩⟩,⟨⟨(R u65 Z424 65),(R (R (R Z5148 u84 84) u106 106) u107 107),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R Z5770 u106 106) u117 117),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨Z2581,Z6731,Z2581,Z2581⟩,Z3713⟩,⟨⟨Z703,(R (R Z5276 u106 106) u127 127),Z703,Z703⟩,⟨(R u44 Z1826 44),Z5878,(R u44 Z1826 44),(R u44 Z1826 44)⟩,⟨(R u62 (R u56 Z2783 56) 62),Z6875,(R u62 (R u56 Z2783 56) 62),(R u62 (R u56 Z2783 56) 62)⟩,(R Z4136 u84 84)⟩,⟨⟨(R Z943 u27 27),(R (R Z5411 u90 90) u127 127),(R Z943 u27 27),(R Z943 u27 27)⟩,⟨(R u7 Z1990 7),Z6120,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u121 Z3046 121),(R Z7204 u24 24),(R u121 Z3046 121),(R u121 Z3046 121)⟩,(R Z4474 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4616 u107 107),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z1072 u117 117),Z5561,(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨Z2058,(R Z6192 u24 24),Z2058,Z2058⟩,⟨(R u126 Z3195 126),(R (R Z7413 u28 28) u80 80),(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨Z292,Z5031,Z292,Z292⟩,⟨(R u91 Z1387 91),(R Z5701 u127 127),(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R u126 Z2388 126),Z6476,(R u126 Z2388 126),(R u126 Z2388 126)⟩,Z3522⟩,⟨⟨(R u12 Z547 12),(R Z5172 u84 84),(R u12 Z547 12),(R u12 Z547 12)⟩,⟨(R u65 Z1695 65),(R Z5800 u107 107),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2643,(R Z6764 u80 80),Z2643,Z2643⟩,Z3825⟩,⟨⟨(R u12 Z769 12),(R (R Z5309 u117 117) u127 127),(R u12 Z769 12),(R u12 Z769 12)⟩,⟨(R Z1866 u108 108),Z5976,(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨(R u56 (R u55 Z2884 55) 56),(R Z6934 u80 80),(R u56 (R u55 Z2884 55) 56),(R u56 (R u55 Z2884 55) 56)⟩,(R Z4214 u106 106)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4680 u117 117),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1115,Z5590,Z1115,Z1115⟩,⟨(R (R Z2131 u106 106) u107 107),Z6260,(R (R Z2131 u106 106) u107 107),(R (R Z2131 u106 106) u107 107)⟩,⟨(R u55 Z3229 55),(R Z7520 u24 24),(R u55 Z3229 55),(R u55 Z3229 55)⟩⟩,⟨⟨(R u71 Z325 71),(R Z5065 u84 84),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1485,(R Z5728 u117 117),Z1485,Z1485⟩,⟨(R (R Z2452 u107 107) u127 127),(R Z6552 u28 28),(R (R Z2452 u107 107) u127 127),(R (R Z2452 u107 107) u127 127)⟩,Z3606⟩,⟨⟨Z621,(R Z5197 u90 90),Z621,Z621⟩,⟨Z1757,Z5823,Z1757,Z1757⟩,⟨(R u56 Z2677 56),Z6799,(R u56 Z2677 56),(R u56 Z2677 56)⟩,Z3874⟩,⟨⟨(R u65 Z847 65),(R (R Z5372 u90 90) u127 127),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R Z1921 u117 117),Z6024,(R Z1921 u117 117),(R Z1921 u117 117)⟩,⟨(R u121 Z2950 121),Z7055,(R u121 Z2950 121),(R u121 Z2950 121)⟩,(R Z4296 u90 90)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4915 u84 84),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u55 (R u7 Z1149 7) 55),Z5627,(R u55 (R u7 Z1149 7) 55),(R u55 (R u7 Z1149 7) 55)⟩,⟨(R u44 Z2250 44),(R Z6324 u80 80),(R u44 Z2250 44),(R u44 Z2250 44)⟩,⟨Z3351,(R (R Z7695 u24 24) u28 28),Z3351,Z3351⟩⟩,⟨⟨(R u71 Z361 71),(R Z5119 u84 84),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R Z1574 u27 27),(R (R Z5755 u106 106) u107 107),(R Z1574 u27 27),(R Z1574 u27 27)⟩,⟨(R u57 Z2509 57),Z6646,(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3649⟩,⟨⟨Z654,Z5253,Z654,Z654⟩,⟨Z1814,(R (R Z5849 u117 117) u127 127),Z1814,Z1814⟩,⟨(R u55 Z2722 55),(R Z6840 u28 28),(R u55 Z2722 55),(R u55 Z2722 55)⟩,(R Z4082 u106 106)⟩,⟨⟨Z909,(R (R Z5393 u90 90) u117 117),Z909,Z909⟩,⟨Z1966,Z6092,Z1966,Z1966⟩,⟨(R u62 (R u57 Z2970 57) 62),(R Z7129 u28 28),(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩,(R Z4405 u117 117)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z5000,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u57 Z1242 57),(R Z5666 u106 106),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2313,Z6394,Z2313,Z2313⟩,Z3451⟩,⟨⟨Z440,(R (R Z5152 u84 84) u106 106),Z440,Z440⟩,⟨Z1643,(R (R Z5775 u106 106) u117 117),Z1643,Z1643⟩,⟨Z2586,Z6735,Z2586,Z2586⟩,Z3739⟩,⟨⟨(R u7 Z710 7),(R (R Z5284 u107 107) u127 127),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1831,Z5898,Z1831,Z1831⟩,⟨(R u62 Z2790 62),(R Z6886 u80 80),(R u62 Z2790 62),(R u62 Z2790 62)⟩,(R (R Z4152 u84 84) u106 106)⟩,⟨⟨Z974,Z5521,Z974,Z974⟩,⟨(R u55 (R u7 Z1996 7) 55),(R Z6130 u28 28),(R u55 (R u7 Z1996 7) 55),(R u55 (R u7 Z1996 7) 55)⟩,⟨(R (R Z3093 u28 28) u64 64),(R Z7245 u24 24),(R (R Z3093 u28 28) u64 64),(R (R Z3093 u28 28) u64 64)⟩,Z4536⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),(R Z4566 u106 106),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z1023,(R Z5538 u117 117),Z1023,Z1023⟩,⟨(R u71 Z2016 71),Z6152,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R Z3121 u108 108),Z7284,(R Z3121 u108 108),(R Z3121 u108 108)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z5010,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u121 Z1280 121),(R (R Z5676 u107 107) u117 117),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2332,Z6420,Z2332,Z2332⟩,Z3469⟩,⟨⟨Z459,(R (R Z5158 u84 84) u107 107),Z459,Z459⟩,⟨Z1659,(R (R Z5782 u106 106) u127 127),Z1659,Z1659⟩,⟨Z2610,Z6746,Z2610,Z2610⟩,Z3778⟩,⟨⟨(R u7 Z720 7),Z5292,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u44 Z1838 44),Z5930,(R u44 Z1838 44),(R u44 Z1838 44)⟩,⟨(R (R Z2821 u117 117) u120 120),(R Z6891 u28 28),(R (R Z2821 u117 117) u120 120),(R (R Z2821 u117 117) u120 120)⟩,(R Z4170 u84 84)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4646 u127 127),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1082,(R Z5571 u127 127),Z1082,Z1082⟩,⟨Z2074,Z6208,Z2074,Z2074⟩,⟨(R u126 Z3201 126),(R (R Z7448 u28 28) u80 80),(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨Z297,(R Z5041 u127 127),Z297,Z297⟩,⟨(R u91 Z1392 91),(R Z5709 u106 106),(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨Z2404,(R Z6500 u24 24),Z2404,Z2404⟩,Z3531⟩,⟨⟨(R u44 (R u12 Z555 12) 44),(R Z5178 u84 84),(R u44 (R u12 Z555 12) 44),(R u44 (R u12 Z555 12) 44)⟩,⟨(R u65 Z1704 65),(R (R Z5807 u107 107) u117 117),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R Z2661 u119 119),(R (R Z6782 u24 24) u80 80),(R Z2661 u119 119),(R Z2661 u119 119)⟩,Z3833⟩,⟨⟨(R u12 Z777 12),(R Z5352 u90 90),(R u12 Z777 12),(R u12 Z777 12)⟩,⟨Z1879,(R Z5990 u28 28),Z1879,Z1879⟩,⟨(R u57 Z2939 57),(R Z6971 u24 24),(R u57 Z2939 57),(R u57 Z2939 57)⟩,Z4248⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4704,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1124,(R (R Z5608 u106 106) u107 107),Z1124,Z1124⟩,⟨(R u44 Z2198 44),Z6284,(R u44 Z2198 44),(R u44 Z2198 44)⟩,⟨(R u126 Z3306 126),(R Z7581 u24 24),(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨(R u71 Z330 71),(R (R (R Z5079 u84 84) u90 90) u107 107),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1499,Z5736,Z1499,Z1499⟩,⟨Z2463,Z6580,Z2463,Z2463⟩,Z3614⟩,⟨⟨Z632,(R (R Z5204 u90 90) u117 117),Z632,Z632⟩,⟨(R Z1763 u106 106),(R Z5831 u127 127),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R u56 Z2683 56),(R Z6818 u24 24),(R u56 Z2683 56),(R u56 Z2683 56)⟩,Z3879⟩,⟨⟨(R u65 Z856 65),(R (R Z5377 u90 90) u106 106),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1927,Z6040,Z1927,Z1927⟩,⟨(R u121 Z2955 121),(R (R Z7071 u24 24) u80 80),(R u121 Z2955 121),(R u121 Z2955 121)⟩,(R (R Z4312 u90 90) u127 127)⟩⟩,⟨⟨⟨Z160,(R Z4936 u127 127),Z160,Z160⟩,⟨(R u71 Z1169 71),(R Z5634 u117 117),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u44 (R u12 Z2255 12) 44),(R Z6341 u80 80),(R u44 (R u12 Z2255 12) 44),(R u44 (R u12 Z2255 12) 44)⟩,⟨Z3382,(R Z7716 u24 24),Z3382,Z3382⟩⟩,⟨⟨(R u71 Z370 71),(R (R Z5128 u84 84) u106 106),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u91 Z1584 91),(R Z5761 u106 106),(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨(R u121 Z2535 121),Z6713,(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3675⟩,⟨⟨(R (R Z678 u30 30) u46 46),(R Z5264 u117 117),(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨Z1819,(R Z5858 u117 117),Z1819,Z1819⟩,⟨(R u55 Z2735 55),Z6858,(R u55 Z2735 55),(R u55 Z2735 55)⟩,Z4098⟩,⟨⟨(R Z915 u90 90),(R (R Z5399 u90 90) u117 117),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨Z1975,Z6108,Z1975,Z1975⟩,⟨Z3018,(R Z7135 u28 28),Z3018,Z3018⟩,(R Z4432 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4594 u107 107),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1046,(R Z5543 u106 106),Z1046,Z1046⟩,⟨Z2030,Z6172,Z2030,Z2030⟩,⟨(R u62 (R u57 Z3129 57) 62),(R Z7309 u24 24),(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩⟩,⟨⟨Z269,(R Z5019 u106 106),Z269,Z269⟩,⟨(R (R Z1314 u28 28) u30 30),Z5685,(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,⟨Z2344,Z6440,Z2344,Z2344⟩,Z3501⟩,⟨⟨(R (R (R Z490 u76 76) u90 90) u106 106),(R (R Z5163 u84 84) u107 107),(R (R (R Z490 u76 76) u90 90) u106 106),(R (R (R Z490 u76 76) u90 90) u106 106)⟩,⟨(R u1 Z1674 1),(R Z5789 u107 107),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R u55 Z2619 55),(R Z6754 u28 28),(R u55 Z2619 55),(R u55 Z2619 55)⟩,Z3801⟩,⟨⟨(R u71 Z742 71),(R Z5297 u127 127),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1850,Z5960,Z1850,Z1850⟩,⟨(R u56 (R u55 Z2832 55) 56),Z6895,(R u56 (R u55 Z2832 55) 56),(R u56 (R u55 Z2832 55) 56)⟩,(R Z4184 u84 84)⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4656,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R (R Z1102 u24 24) u30 30),(R Z5577 u117 117),(R (R Z1102 u24 24) u30 30),(R (R Z1102 u24 24) u30 30)⟩,⟨(R Z2081 u120 120),Z6226,(R Z2081 u120 120),(R Z2081 u120 120)⟩,⟨(R u126 Z3205 126),(R Z7490 u24 24),(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R u7 Z317 7),(R Z5050 u127 127),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1447,(R (R Z5713 u106 106) u117 117),Z1447,Z1447⟩,⟨Z2426,(R Z6516 u24 24),Z2426,Z2426⟩,Z3568⟩,⟨⟨(R u44 (R u12 Z564 12) 44),(R Z5185 u84 84),(R u44 (R u12 Z564 12) 44),(R u44 (R u12 Z564 12) 44)⟩,⟨Z1726,(R (R (R Z5813 u107 107) u117 117) u127 127),Z1726,Z1726⟩,⟨(R Z2665 u119 119),(R Z6790 u80 80),(R Z2665 u119 119),(R Z2665 u119 119)⟩,Z3860⟩,⟨⟨(R u1 Z817 1),(R (R Z5362 u90 90) u127 127),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1895,Z6000,Z1895,Z1895⟩,⟨(R u57 Z2943 57),Z7039,(R u57 Z2943 57),(R u57 Z2943 57)⟩,(R (R Z4274 u90 90) u106 106)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4714 u117 117),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1128,(R (R Z5616 u106 106) u127 127),Z1128,Z1128⟩,⟨(R u44 Z2243 44),(R Z6304 u80 80),(R u44 Z2243 44),(R u44 Z2243 44)⟩,⟨Z3322,(R Z7636 u24 24),Z3322,Z3322⟩⟩,⟨⟨Z334,(R (R (R Z5084 u84 84) u90 90) u117 117),Z334,Z334⟩,⟨(R u126 Z1541 126),(R Z5742 u127 127),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R Z2501 u108 108),Z6602,(R Z2501 u108 108),(R Z2501 u108 108)⟩,Z3619⟩,⟨⟨Z646,Z5233,Z646,Z646⟩,⟨Z1787,Z5838,Z1787,Z1787⟩,⟨Z2695,(R Z6830 u24 24),Z2695,Z2695⟩,Z3885⟩,⟨⟨Z875,(R (R Z5382 u90 90) u107 107),Z875,Z875⟩,⟨(R Z1949 u46 46),Z6056,(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨(R u121 Z2959 121),(R Z7080 u80 80),(R u121 Z2959 121),(R u121 Z2959 121)⟩,(R Z4384 u106 106)⟩⟩,⟨⟨⟨(R Z189 u76 76),Z4967,(R Z189 u76 76),(R Z189 u76 76)⟩,⟨(R Z1229 u84 84),(R Z5652 u127 127),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨(R u44 Z2259 44),(R Z6360 u24 24),(R u44 Z2259 44),(R u44 Z2259 44)⟩,⟨Z3388,(R Z7751 u28 28),Z3388,Z3388⟩⟩,⟨⟨(R u1 Z405 1),(R Z5140 u84 84),(R u1 Z405 1),(R u1 Z405 1)⟩,⟨(R Z1603 u127 127),(R Z5766 u106 106),(R Z1603 u127 127),(R Z1603 u127 127)⟩,⟨(R u121 Z2548 121),Z6718,(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3691⟩,⟨⟨(R Z700 u80 80),(R Z5272 u106 106),(R Z700 u80 80),(R Z700 u80 80)⟩,⟨(R u44 Z1823 44),(R (R Z5865 u117 117) u127 127),(R u44 Z1823 44),(R u44 Z1823 44)⟩,⟨(R u62 Z2777 62),Z6864,(R u62 Z2777 62),(R u62 Z2777 62)⟩,Z4116⟩,⟨⟨Z940,(R Z5406 u90 90),Z940,Z940⟩,⟨(R u7 Z1984 7),Z6114,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u57 Z3029 57),(R Z7195 u80 80),(R u57 Z3029 57),(R u57 Z3029 57)⟩,Z4452⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4600 u107 107),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1054,(R (R Z5555 u107 107) u117 117),Z1054,Z1054⟩,⟨(R u56 Z2047 56),Z6180,(R u56 Z2047 56),(R u56 Z2047 56)⟩,⟨(R u126 (R u121 Z3157 121) 126),(R (R Z7400 u24 24) u80 80),(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨Z288,(R Z5027 u107 107),Z288,Z288⟩,⟨(R u91 Z1375 91),(R Z5692 u127 127),(R u91 Z1375 91),(R u91 Z1375 91)⟩,⟨(R u126 Z2377 126),Z6464,(R u126 Z2377 126),(R u126 Z2377 126)⟩,Z3509⟩,⟨⟨(R Z519 u27 27),(R Z5167 u84 84),(R Z519 u27 27),(R Z519 u27 27)⟩,⟨(R u65 Z1689 65),(R (R Z5795 u107 107) u127 127),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u55 Z2630 55),Z6759,(R u55 Z2630 55),(R u55 Z2630 55)⟩,Z3809⟩,⟨⟨(R u71 Z749 71),(R Z5303 u117 117),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1860,(R Z5970 u80 80),Z1860,Z1860⟩,⟨(R u55 Z2840 55),Z6918,(R u55 Z2840 55),(R u55 Z2840 55)⟩,Z4198⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4670 u127 127),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1108,(R Z5586 u127 127),Z1108,Z1108⟩,⟨(R u57 Z2095 57),Z6248,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u126 Z3209 126),(R Z7513 u24 24),(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨(R u71 Z321 71),(R Z5060 u84 84),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1464,(R Z5719 u107 107),Z1464,Z1464⟩,⟨(R (R Z2448 u107 107) u127 127),(R Z6536 u28 28),(R (R Z2448 u107 107) u127 127),(R (R Z2448 u107 107) u127 127)⟩,Z3591⟩,⟨⟨Z609,(R (R Z5192 u84 84) u127 127),Z609,Z609⟩,⟨Z1744,(R Z5819 u117 117),Z1744,Z1744⟩,⟨(R u56 Z2671 56),(R Z6795 u24 24),(R u56 Z2671 56),(R u56 Z2671 56)⟩,Z3866⟩,⟨⟨(R u65 Z840 65),(R Z5367 u90 90),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1902,Z6012,Z1902,Z1902⟩,⟨(R u57 Z2947 57),Z7051,(R u57 Z2947 57),(R u57 Z2947 57)⟩,(R Z4286 u90 90)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4732 u127 127),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u55 (R u7 Z1145 7) 55),(R (R Z5624 u107 107) u127 127),(R u55 (R u7 Z1145 7) 55),(R u55 (R u7 Z1145 7) 55)⟩,⟨(R u44 Z2247 44),(R (R Z6312 u28 28) u80 80),(R u44 Z2247 44),(R u44 Z2247 44)⟩,⟨Z3333,(R (R Z7691 u24 24) u28 28),Z3333,Z3333⟩⟩,⟨⟨(R u7 Z339 7),(R Z5107 u84 84),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1555,(R Z5752 u127 127),Z1555,Z1555⟩,⟨(R (R Z2505 u80 80) u108 108),Z6632,(R (R Z2505 u80 80) u108 108),(R (R Z2505 u80 80) u108 108)⟩,Z3644⟩,⟨⟨Z651,Z5241,Z651,Z651⟩,⟨Z1791,(R Z5843 u117 117),Z1791,Z1791⟩,⟨(R (R Z2715 u84 84) u120 120),(R Z6834 u24 24),(R (R Z2715 u84 84) u120 120),(R (R Z2715 u84 84) u120 120)⟩,(R Z4060 u90 90)⟩,⟨⟨Z882,(R (R (R Z5389 u90 90) u107 107) u127 127),Z882,Z882⟩,⟨Z1961,Z6076,Z1961,Z1961⟩,⟨(R u121 Z2963 121),(R Z7097 u28 28),(R u121 Z2963 121),(R u121 Z2963 121)⟩,Z4396⟩⟩,⟨⟨⟨Z194,Z4977,Z194,Z194⟩,⟨(R (R Z1233 u84 84) u120 120),(R Z5662 u127 127),(R (R Z1233 u84 84) u120 120),(R (R Z1233 u84 84) u120 120)⟩,⟨Z2295,Z6380,Z2295,Z2295⟩,⟨Z3443,Z7810,Z3443,Z3443⟩⟩,⟨⟨(R u65 Z427 65),(R (R Z5149 u84 84) u106 106),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R (R (R (R Z1632 u24 24) u28 28) u30 30) u64 64),(R Z5772 u106 106),(R (R (R (R Z1632 u24 24) u28 28) u30 30) u64 64),(R (R (R (R Z1632 u24 24) u28 28) u30 30) u64 64)⟩,⟨Z2582,Z6732,Z2582,Z2582⟩,Z3733⟩,⟨⟨(R Z704 u80 80),(R Z5278 u107 107),(R Z704 u80 80),(R Z704 u80 80)⟩,⟨(R u44 Z1827 44),Z5886,(R u44 Z1827 44),(R u44 Z1827 44)⟩,⟨(R u62 (R u56 Z2786 56) 62),Z6876,(R u62 (R u56 Z2786 56) 62),(R u62 (R u56 Z2786 56) 62)⟩,(R Z4140 u84 84)⟩,⟨⟨(R u91 Z958 91),(R (R Z5413 u90 90) u117 117),(R u91 Z958 91),(R u91 Z958 91)⟩,⟨(R u7 Z1992 7),Z6124,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u121 (R u91 Z3048 91) 121),(R Z7217 u28 28),(R u121 (R u91 Z3048 91) 121),(R u121 (R u91 Z3048 91) 121)⟩,(R Z4478 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R (R Z4618 u107 107) u127 127),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z1073 u117 117),(R Z5562 u117 117),(R Z1073 u117 117),(R Z1073 u117 117)⟩,⟨Z2061,(R Z6194 u28 28),Z2061,Z2061⟩,⟨(R u126 Z3197 126),(R Z7417 u80 80),(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨Z293,(R Z5032 u117 117),Z293,Z293⟩,⟨(R u91 Z1388 91),(R Z5703 u117 117),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R u126 Z2390 126),Z6484,(R u126 Z2390 126),(R u126 Z2390 126)⟩,Z3524⟩,⟨⟨(R u12 Z548 12),(R Z5173 u84 84),(R u12 Z548 12),(R u12 Z548 12)⟩,⟨(R u65 Z1698 65),(R (R Z5801 u107 107) u127 127),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2647,Z6765,Z2647,Z2647⟩,Z3827⟩,⟨⟨(R u12 Z770 12),(R Z5312 u127 127),(R u12 Z770 12),(R u12 Z770 12)⟩,⟨Z1867,Z5980,Z1867,Z1867⟩,⟨(R (R u56 (R Z2904 u24 24) 56) u64 64),(R (R Z6935 u24 24) u80 80),(R (R u56 (R Z2904 u24 24) 56) u64 64),(R (R u56 (R Z2904 u24 24) 56) u64 64)⟩,(R Z4218 u107 107)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4688,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1118,(R Z5594 u117 117),Z1118,Z1118⟩,⟨(R u44 Z2151 44),Z6264,(R u44 Z2151 44),(R u44 Z2151 44)⟩,⟨(R u55 Z3231 55),(R Z7524 u28 28),(R u55 Z3231 55),(R u55 Z3231 55)⟩⟩,⟨⟨(R u71 Z326 71),(R Z5071 u84 84),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1495,Z5730,Z1495,Z1495⟩,⟨(R (R Z2453 u107 107) u127 127),(R Z6559 u28 28),(R (R Z2453 u107 107) u127 127),(R (R Z2453 u107 107) u127 127)⟩,Z3609⟩,⟨⟨Z623,(R (R Z5198 u90 90) u106 106),Z623,Z623⟩,⟨(R Z1759 u106 106),(R Z5824 u117 117),(R Z1759 u106 106),(R Z1759 u106 106)⟩,⟨(R u56 Z2678 56),Z6806,(R u56 Z2678 56),(R u56 Z2678 56)⟩,Z3875⟩,⟨⟨(R u65 Z849 65),(R (R (R Z5373 u90 90) u106 106) u107 107),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R Z1922 u117 117),Z6030,(R Z1922 u117 117),(R Z1922 u117 117)⟩,⟨(R u121 Z2951 121),Z7056,(R u121 Z2951 121),(R u121 Z2951 121)⟩,(R (R Z4300 u90 90) u117 117)⟩⟩,⟨⟨⟨Z141,(R Z4916 u84 84),Z141,Z141⟩,⟨(R u71 Z1158 71),(R Z5628 u117 117),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u44 (R u12 Z2251 12) 44),(R Z6328 u80 80),(R u44 (R u12 Z2251 12) 44),(R u44 (R u12 Z2251 12) 44)⟩,⟨Z3353,(R Z7703 u24 24),Z3353,Z3353⟩⟩,⟨⟨(R u71 Z363 71),(R Z5120 u84 84),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1577,(R (R Z5756 u106 106) u107 107),Z1577,Z1577⟩,⟨(R u57 Z2512 57),Z6656,(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3651⟩,⟨⟨Z657,(R Z5254 u117 117),Z657,Z657⟩,⟨(R Z1815 u107 107),(R Z5852 u127 127),(R Z1815 u107 107),(R Z1815 u107 107)⟩,⟨(R u55 Z2723 55),(R Z6841 u28 28),(R u55 Z2723 55),(R u55 Z2723 55)⟩,(R Z4084 u106 106)⟩,⟨⟨(R (R Z911 u84 84) u90 90),(R Z5395 u90 90),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z1971,Z6102,Z1971,Z1971⟩,⟨(R u62 (R u57 Z2971 57) 62),(R Z7130 u28 28),(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩,(R Z4408 u117 117)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z5001 u127 127),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u121 (R u91 Z1274 91) 121),(R (R Z5668 u106 106) u117 117),(R u121 (R u91 Z1274 91) 121),(R u121 (R u91 Z1274 91) 121)⟩,⟨(R Z2316 u46 46),Z6404,(R Z2316 u46 46),(R Z2316 u46 46)⟩,Z3452⟩,⟨⟨Z450,(R (R (R Z5153 u84 84) u106 106) u117 117),Z450,Z450⟩,⟨Z1650,(R Z5777 u106 106),Z1650,Z1650⟩,⟨Z2599,(R Z6737 u24 24),Z2599,Z2599⟩,Z3754⟩,⟨⟨(R u7 Z713 7),Z5286,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u44 Z1832 44),Z5902,(R u44 Z1832 44),(R u44 Z1832 44)⟩,⟨(R u62 Z2792 62),Z6887,(R u62 Z2792 62),(R u62 Z2792 62)⟩,(R (R Z4154 u84 84) u107 107)⟩,⟨⟨Z980,(R Z5522 u106 106),Z980,Z980⟩,⟨(R u55 (R u7 Z1997 7) 55),(R Z6132 u28 28),(R u55 (R u7 Z1997 7) 55),(R u55 (R u7 Z1997 7) 55)⟩,⟨Z3115,(R Z7250 u28 28),Z3115,Z3115⟩,Z4546⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p26489 ok26489)
