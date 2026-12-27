import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1_H1_R1_H2_R1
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
private def s23294 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1117018060974129252) (lf 57349) (lf 57349)) (node (lf 11476967587) (lf 119860458373196) (lf 11476967587) (lf 11476967587)) (node (lf 120410282221763) (lf 8191237149027105013768) (lf 120410282221763) (lf 120410282221763)) (lf 210014640521278)) (node (node (lf 7379382255801213173892) (lf 85767679016988) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 130304007577741) (lf 1103472077786349576) (lf 130304007577741) (lf 130304007577741)) (node (lf 5704818709) (lf 7674755346455666966554) (lf 5704818709) (lf 5704818709)) (lf 3391797)) (node (node (lf 10134659219) (lf 94563771777068) (lf 10134659219) (lf 10134659219)) (node (lf 9224227824150620029082) (lf 134702523695130) (lf 9224227824150620029082) (lf 9224227824150620029082)) (lf 193520556818512) (lf 3252619)) (node (node (lf 8043492070650799079562) (lf 102260353433658) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 125907840344261) (lf 1130512370872401982) (lf 125907840344261) (lf 125907840344261)) (lf 893009) (lf 1026915279751708683))) (node (node (node (lf 1597575) (lf 83568655499288) (lf 1597575) (lf 1597575)) (node (lf 125905692565667) (lf 15033172052) (lf 125905692565667) (lf 125905692565667)) (node (lf 114912724082885) (lf 7453250294686092181516) (lf 114912724082885) (lf 114912724082885)) (lf 3178761)) (node (node (lf 81000834017446539126980612) (lf 94563637493800) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 106114751766673) (lf 1130517864806744072) (lf 106114751766673) (lf 106114751766673)) (node (lf 6510256201) (lf 855785095410728998) (lf 6510256201) (lf 6510256201)) (lf 3522881)) (node (node (lf 83418980732527781374738436) (lf 981879282807259180) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 106115691405487) (lf 1103503965503078436) (lf 106115691405487) (lf 106115691405487)) (lf 59930162274341) (lf 3383707)) (node (node (lf 12684861589) (lf 8043681241621995257920) (lf 12684861589) (lf 12684861589)) (node (lf 927851487757353094) (lf 1103496271471706186) (lf 927851487757353094) (lf 927851487757353094)) (lf 2023603) (lf 12482723851))) (node (node (node (lf 4630683653) (lf 9150485864056349065240) (lf 4630683653) (lf 4630683653)) (node (lf 22542605918217) (lf 1117018059967332438) (lf 22542605918217) (lf 22542605918217)) (node (lf 8707854107422429315212) (lf 828753600833699860) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 3178773)) (node (node (lf 1187975) (lf 12885426216) (lf 1187975) (lf 1187975)) (node (lf 12819308723) (lf 1103496267310956556) (lf 12819308723) (lf 12819308723)) (node (lf 50033349713947) (lf 891817191635730494) (lf 50033349713947) (lf 50033349713947)) (lf 3375437)) (node (node (lf 10268893331) (lf 12482723892) (lf 10268893331) (lf 10268893331)) (node (lf 12953559217) (lf 138001058709546) (lf 12953559217) (lf 12953559217)) (lf 1108013067185963206) (lf 1026904286984699928)) (node (node (lf 10671579287) (lf 9150611986836148224064) (lf 10671579287) (lf 10671579287)) (node (lf 5436416069) (lf 8191020976244990836744) (lf 5436416069) (lf 5436416069)) (lf 974935) (lf 1026932871938015243))) (node (node (node (lf 1122439) (lf 8412697165899917639704) (lf 1122439) (lf 1122439)) (node (lf 837765199679471754) (lf 136354475212896) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 123709085556937) (lf 891809493309505558) (lf 123709085556937) (lf 123709085556937)) (lf 3490077)) (node (node (lf 5435957261) (lf 119852807929896) (lf 5435957261) (lf 5435957261)) (node (lf 16711688377) (lf 1130493676490096662) (lf 16711688377) (lf 16711688377)) (node (lf 15101304989) (lf 1044946176573243466) (lf 15101304989) (lf 15101304989)) (lf 3244383)) (node (node (lf 12416393353) (lf 125351037157428) (lf 12416393353) (lf 12416393353)) (node (lf 15235326147) (lf 134704134488144) (lf 15235326147) (lf 15235326147)) (lf 136904835915977) (lf 5637472267)) (node (node (lf 15101075613) (lf 119860189937736) (lf 15101075613) (lf 15101075613)) (node (lf 114912455598217) (lf 7305676339897124077576) (lf 114912455598217) (lf 114912455598217)) (lf 2056429) (lf 704523)))) (node (node (node (node (lf 286739) (lf 16643981323) (lf 286739) (lf 286739)) (node (lf 12013854883) (lf 136353133035596) (lf 12013854883) (lf 12013854883)) (node (lf 981897982156300426) (lf 8560181037701221892104) (lf 981897982156300426) (lf 981897982156300426)) (lf 141303889002688)) (node (node (lf 106507) (lf 981870486714236956) (lf 106507) (lf 106507)) (node (lf 8707655931444491223180) (lf 134701986676744) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 5839052823) (lf 101166882258980) (lf 5839052823) (lf 5839052823)) (lf 3391803)) (node (node (lf 10403111059) (lf 102266124582956) (lf 10403111059) (lf 10403111059)) (node (lf 12953559227) (lf 1130525562596212762) (lf 12953559227) (lf 12953559227)) (lf 17248821471) (lf 3473785)) (node (node (lf 1286173) (lf 1008908577555529786) (lf 1286173) (lf 1286173)) (node (lf 1026932878649893058) (lf 1130531062570352702) (lf 1026932878649893058) (lf 1026932878649893058)) (lf 974899) (lf 9060384820))) (node (node (node (lf 1597587) (lf 837753099346460696) (lf 1597587) (lf 1597587)) (node (lf 1026915284114751620) (lf 1117018059967332436) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 121509793849485) (lf 909828289194442764) (lf 121509793849485) (lf 121509793849485)) (lf 3326217)) (node (node (lf 95118293049477) (lf 119852807651368) (lf 95118293049477) (lf 95118293049477)) (node (lf 105564995960976) (lf 1130531058946473992) (lf 105564995960976) (lf 105564995960976)) (node (lf 5704851481) (lf 936849888703545382) (lf 5704851481) (lf 5704851481)) (lf 3227973)) (node (node (lf 702645114753925252) (lf 8265123224305089069100) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 864796144299262110) (lf 134701986922534) (lf 864796144299262110) (lf 864796144299262110)) (lf 125909316706469) (lf 702645113813434392)) (node (node (lf 8117414155484147122316) (lf 8412634137495366893632) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 1035941177349128326) (lf 1103509465611436106) (lf 1035941177349128326) (lf 1035941177349128326)) (lf 1859795) (lf 918839882200645643))) (node (node (node (lf 11074084997) (lf 981868287690965016) (lf 11074084997) (lf 11074084997)) (node (lf 10920940888539839889416) (lf 1035951074228043866) (lf 10920940888539839889416) (lf 10920940888539839889416)) (node (lf 14966989007) (lf 936849887495585812) (lf 14966989007) (lf 14966989007)) (lf 3326229)) (node (node (lf 1302667) (lf 1008916274136809512) (lf 1302667) (lf 1302667)) (node (lf 12416508055) (lf 1103464382010146836) (lf 12416508055) (lf 12416508055)) (node (lf 122610245066955) (lf 936857585956028486) (lf 122610245066955) (lf 122610245066955)) (lf 3211601)) (node (node (lf 1677910037) (lf 1116998268757737524) (lf 1677910037) (lf 1677910037)) (node (lf 17248559281) (lf 1130517867088445482) (lf 17248559281) (lf 17248559281)) (lf 1108013067185733798) (lf 85770967089180)) (node (node (lf 14966579351) (lf 1035940077903642696) (lf 14966579351) (lf 14966579351)) (node (lf 57729259970569) (lf 7231799291609604079624) (lf 57729259970569) (lf 57729259970569)) (lf 2039929) (lf 9060401236))) (node (node (node (lf 1122313) (lf 9150593950447406153752) (lf 1122313) (lf 1122313)) (node (lf 1351139264859291684) (lf 16644882552) (lf 1351139264859291684) (lf 1351139264859291684)) (node (lf 8265082710607389065360) (lf 936849887629803542) (lf 8265082710607389065360) (lf 8265082710607389065360)) (lf 3227943)) (node (node (lf 11879456909) (lf 136347495612456) (lf 11879456909) (lf 11879456909)) (node (lf 1531963) (lf 138001058545686) (lf 1531963) (lf 1531963)) (node (lf 6510338139) (lf 7674728344649111994430) (lf 6510338139) (lf 6510338139)) (lf 3408225)) (node (node (lf 50031738724379) (lf 14630469684) (lf 50031738724379) (lf 50031738724379)) (node (lf 14161633475) (lf 134705745100904) (lf 14161633475) (lf 14161633475)) (lf 136355080093896) (lf 123154362794024)) (node (node (lf 1008893188419813520) (lf 1035953272043372616) (lf 1008893188419813520) (lf 1008893188419813520)) (node (lf 936859236700815496) (lf 909823890879496200) (lf 936859236700815496) (lf 936859236700815496)) (lf 2105581) (lf 14630469643)))) (node (node (node (node (lf 1106053) (lf 85772107743256) (lf 1106053) (lf 1106053)) (node (lf 8338730055520019054755) (lf 704596) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 44535388921925) (lf 828747003226963980) (lf 44535388921925) (lf 44535388921925)) (lf 3227907)) (node (node (lf 1155211) (lf 8265123215508996046876) (lf 1155211) (lf 1155211)) (node (lf 11879702699) (lf 1103486371437723656) (lf 11879702699) (lf 11879702699)) (node (lf 8120885333) (lf 1044931881579905060) (lf 8120885333) (lf 8120885333)) (lf 3211583)) (node (node (lf 14161240211) (lf 109962706092076) (lf 14161240211) (lf 14161240211)) (node (lf 12953559197) (lf 134702523777060) (lf 12953559197) (lf 12953559197)) (lf 15504023779) (lf 3375485)) (node (node (lf 1279038238836817932) (lf 9150566947541339553850) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 1026932878448541828) (lf 1130514570432561222) (lf 1026932878448541828) (lf 1026932878448541828)) (lf 2023669) (lf 425995))) (node (node (node (lf 872488965) (lf 9150422813661565763608) (lf 872488965) (lf 872488965)) (node (lf 1368103) (lf 1026940568519524438) (lf 1368103) (lf 1368103)) (node (lf 114912724033677) (lf 8191264172823892541452) (lf 114912724033677) (lf 114912724033677)) (lf 3260685)) (node (node (lf 6346382602072256233604) (lf 136347495333928) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 1466531) (lf 1130494775330652172) (lf 1466531) (lf 1466531)) (node (lf 8120967193) (lf 855780697632653354) (lf 8120967193) (lf 8120967193)) (lf 3211591)) (node (node (lf 85771907383428) (lf 123156845821996) (lf 85771907383428) (lf 85771907383428)) (node (lf 2621505) (lf 138001058676774) (lf 2621505) (lf 2621505)) (lf 9003074085041039229092) (lf 83571943833624)) (node (node (lf 6375596059) (lf 981890277923536960) (lf 6375596059) (lf 6375596059)) (node (lf 57729259987013) (lf 7305541231908302716936) (lf 57729259987013) (lf 57729259987013)) (lf 991349) (lf 12885426187))) (node (node (node (lf 13221601413) (lf 1116976278525345816) (lf 13221601413) (lf 13221601413)) (node (lf 1342104577746755594) (lf 125358956118106) (lf 1342104577746755594) (lf 1342104577746755594)) (node (lf 1712209) (lf 7674737328758622568468) (lf 1712209) (lf 1712209)) (lf 3277079)) (node (node (lf 1433735) (lf 1117004865827602472) (lf 1433735) (lf 1433735)) (node (lf 16577454231) (lf 1103473178103300116) (lf 16577454231) (lf 16577454231)) (node (lf 9224371956933029675210) (lf 936853188446388286) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 3490133)) (node (node (lf 84122774184073) (lf 1117002666804314164) (lf 84122774184073) (lf 84122774184073)) (node (lf 5033730115) (lf 134702926528574) (lf 5033730115) (lf 5033730115)) (lf 7047258185) (lf 10469212171)) (node (node (lf 15100797085) (lf 126457259655240) (lf 15100797085) (lf 15100797085)) (node (lf 7047028745) (lf 792718205939564552) (lf 7047028745) (lf 7047028745)) (lf 9445854497302812360888) (lf 688139))) (node (node (node (lf 79790579942186610048679940) (lf 85767678656540) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 97318390292645) (lf 138001460928574) (lf 97318390292645) (lf 97318390292645)) (node (lf 1008921229187940496) (lf 792723704705744922) (lf 1008921229187940496) (lf 1008921229187940496)) (lf 3244331)) (node (node (lf 14026940553) (lf 15033172008) (lf 14026940553) (lf 14026940553)) (node (lf 1414164371814563866) (lf 1130512368188047382) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 123160269373646) (lf 8560226106682844512324) (lf 123160269373646) (lf 123160269373646)) (lf 3424613)) (node (node (lf 85232590957989897410068490) (lf 15301640244) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 55531042086981) (lf 134703463465030) (lf 55531042086981) (lf 55531042086981)) (lf 893005) (lf 1138728)) (node (node (lf 1008911880117485712) (lf 1117019164847833160) (lf 1008911880117485712) (lf 1008911880117485712)) (node (lf 1663051) (lf 882806691161735176) (lf 1663051) (lf 1663051)) (lf 2007261) (lf 126458870718560)))) (node (node (node (node (lf 1597573) (lf 83568655400984) (lf 1597573) (lf 1597573)) (node (lf 29140078370853) (lf 126458467663956) (lf 29140078370853) (lf 29140078370853)) (node (lf 44535388872717) (lf 792723703766220812) (lf 44535388872717) (lf 44535388872717)) (lf 3350935)) (node (node (lf 1155085) (lf 123155772080156) (lf 1155085) (lf 1155085)) (node (lf 12819226795) (lf 1103490769484300296) (lf 12819226795) (lf 12819226795)) (node (lf 6510272537) (lf 828755801064947750) (lf 6510272537) (lf 6510272537)) (lf 3375425)) (node (node (lf 46731190542357) (lf 981879282807242796) (lf 46731190542357) (lf 46731190542357)) (node (lf 4362592315) (lf 1103490771363348516) (lf 4362592315) (lf 4362592315)) (lf 15504007331) (lf 3473789)) (node (node (lf 12684861595) (lf 15436562490) (lf 12684861595) (lf 12684861595)) (node (lf 1468213065706651654) (lf 1103503967784779846) (lf 1468213065706651654) (lf 1468213065706651654)) (lf 2007219) (lf 918836583665713163))) (node (node (node (lf 1409392645) (lf 900803493995544600) (lf 1409392645) (lf 1409392645)) (node (lf 11745419427) (lf 126458870366294) (lf 11745419427) (lf 11745419427)) (node (lf 8707854109071898132676) (lf 828744804740546580) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 3244303)) (node (node (lf 139275) (lf 12482723880) (lf 139275) (lf 139275)) (node (lf 1387172460461703204) (lf 134702523580428) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 12691900407449786056728) (lf 108864000622662) (lf 12691900407449786056728) (lf 12691900407449786056728)) (lf 3162443)) (node (node (lf 84023517438318590189256710) (lf 15436447788) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 12953575601) (lf 1130517866820010022) (lf 12953575601) (lf 12953575601)) (lf 128108608643271) (lf 918817895927611416)) (node (node (lf 1302683) (lf 1035947773948280896) (lf 1302683) (lf 1302683)) (node (lf 44535120453641) (lf 828743704423596040) (lf 44535120453641) (lf 44535120453641)) (lf 2040053) (lf 13422878792))) (node (node (node (lf 73735) (lf 126454038446104) (lf 73735) (lf 73735)) (node (lf 102816082649251) (lf 1035953273653985376) (lf 102816082649251) (lf 102816082649251)) (node (lf 12396644407632368042000) (lf 828753600967917590) (lf 12396644407632368042000) (lf 12396644407632368042000)) (lf 3244315)) (node (node (lf 1695919) (lf 125351037141032) (lf 1695919) (lf 1695919)) (node (lf 1107986675349635222) (lf 1103490770289606676) (lf 1107986675349635222) (lf 1107986675349635222)) (node (lf 15101305051) (lf 936857586492899398) (lf 15101305051) (lf 15101305051)) (lf 3391835)) (node (node (lf 101715094462601) (lf 688180) (lf 101715094462601) (lf 101715094462601)) (node (lf 6644392003) (lf 134703463399494) (lf 6644392003) (lf 6644392003)) (lf 8121032745) (lf 102263909990440)) (node (node (lf 12953297049) (lf 1008916274136924232) (lf 12953297049) (lf 12953297049)) (node (lf 128107132035271) (lf 7305649318299359805448) (lf 128107132035271) (lf 128107132035271)) (lf 2056411) (lf 123154362794070))) (node (node (node (lf 79791760605869320014209030) (lf 1116978477548339228) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 103915460059277) (lf 1130484879457419272) (lf 103915460059277) (lf 103915460059277)) (node (lf 6107586579) (lf 891813891624452122) (lf 6107586579) (lf 6107586579)) (lf 3391789)) (node (node (lf 1204243) (lf 1884200) (lf 1204243) (lf 1204243)) (node (lf 105015911276715) (lf 1130493676758532122) (lf 105015911276715) (lf 105015911276715)) (lf 123160269275294) (lf 3457393)) (node (node (lf 120409073885339) (lf 8043645209526441345082) (lf 120409073885339) (lf 120409073885339)) (node (lf 97926681115943859833552900) (lf 138002669437008) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (lf 7315497005) (lf 864785690750451723)) (node (node (lf 2886000675) (lf 13690896460) (lf 2886000675) (lf 2886000675)) (node (lf 1486237360156401674) (lf 1044936277747367944) (lf 1486237360156401674) (lf 1486237360156401674)) (lf 9445858999802391134396) (lf 1117015861950873696))))) (node (node (node (node (node (lf 155653) (lf 1884171) (lf 155653) (lf 155653)) (node (lf 12013838499) (lf 9150566957436944203852) (lf 12013838499) (lf 12013838499)) (node (lf 120410416439491) (lf 8560172030501967134728) (lf 120410416439491) (lf 120410416439491)) (lf 17249018081)) (node (node (lf 900799099506311300) (lf 1008892084881096732) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 103915460010125) (lf 1130493675550572552) (lf 103915460010125) (lf 103915460010125)) (node (lf 12544308434414017740820) (lf 792724804888477732) (lf 12544308434414017740820) (lf 12544308434414017740820)) (lf 3424565)) (node (node (lf 10403094675) (lf 981879282806980652) (lf 10403094675) (lf 10403094675)) (node (lf 9224227824150619963546) (lf 138001058578458) (lf 9224227824150619963546) (lf 9224227824150619963546)) (lf 15101321437) (lf 3408249)) (node (node (lf 8043618172539944263818) (lf 981886979388637242) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 112713432342661) (lf 1130514569895690302) (lf 112713432342661) (lf 112713432342661)) (lf 860241) (lf 11543085067))) (node (node (node (lf 1335435) (lf 10200973336) (lf 1335435) (lf 1335435)) (node (lf 125905692565637) (lf 1117015860944044116) (lf 125905692565637) (lf 125905692565637)) (node (lf 114912724082829) (lf 8191120057635816423436) (lf 114912724082829) (lf 114912724082829)) (lf 3211529)) (node (node (lf 81000834017453136196747268) (lf 981879282806915112) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 864788446912544912) (lf 1103503963624030216) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 8120967253) (lf 882806693175001126) (lf 8120967253) (lf 8120967253)) (lf 3547567)) (node (node (lf 83418980840614172431630340) (lf 1026915279752052780) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 106115691405471) (lf 1130525563267301412) (lf 106115691405471) (lf 106115691405471)) (lf 107598678076773038304280612) (lf 3408255)) (node (node (lf 14832345237) (lf 109964048269376) (lf 14832345237) (lf 14832345237)) (node (lf 8486430125394151096454) (lf 1130517869235929162) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 2056419) (lf 12483387450))) (node (node (node (lf 4630814725) (lf 918817892505059352) (lf 4630814725) (lf 4630814725)) (node (lf 57727112241189) (lf 1884246) (lf 57727112241189) (lf 57727112241189)) (node (lf 8707854109071898083468) (lf 855780696156258324) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 3195157)) (node (node (lf 1302673) (lf 1116998268757737512) (lf 1302673) (lf 1302673)) (node (lf 12416606375) (lf 1130517865075179532) (lf 12416606375) (lf 12416606375)) (node (lf 1558297154224275530) (lf 999903582692819006) (lf 1558297154224275530) (lf 1558297154224275530)) (lf 3457357)) (node (node (lf 711652314142883974) (lf 105558888153140) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 12953526449) (lf 1130507971483648042) (lf 12953526449) (lf 12953526449)) (lf 1108013067185963174) (lf 126454038847512)) (node (node (lf 12819095707) (lf 136352327729216) (lf 12819095707) (lf 12819095707)) (node (lf 44535120437257) (lf 6124994647185017716744) (lf 44535120437257) (lf 44535120437257)) (lf 16712130791) (lf 126457528541260))) (node (node (node (lf 1237127) (lf 119856968712216) (lf 1237127) (lf 1237127)) (node (lf 1417261) (lf 15436906596) (lf 1417261) (lf 1417261)) (node (lf 114912724066449) (lf 999895884366594070) (lf 114912724066449) (lf 114912724066449)) (lf 3522845)) (node (node (lf 5435957257) (lf 123151745466408) (lf 5435957257) (lf 5435957257)) (node (lf 16711622809) (lf 1130496975025029142) (lf 16711622809) (lf 16711622809)) (node (lf 14832738461) (lf 999913478834339920) (lf 14832738461) (lf 14832738461)) (lf 3277151)) (node (node (lf 828746454143238280) (lf 704564) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 13624729795) (lf 138002669371472) (lf 13624729795) (lf 13624729795)) (lf 136904835899593) (lf 9328820264)) (node (node (lf 15100747921) (lf 9150566955237920948296) (lf 15100747921) (lf 15100747921)) (node (lf 128106595131529) (lf 101166882029576) (lf 128106595131529) (lf 128106595131529)) (lf 2056413) (lf 136348502523990)))) (node (node (node (node (lf 548883) (lf 16644137080) (lf 548883) (lf 548883)) (node (lf 15235080355) (lf 119852807929940) (lf 15235080355) (lf 15235080355)) (node (lf 981896882577490058) (lf 8191291192222633558024) (lf 981896882577490058) (lf 981896882577490058)) (lf 3162371)) (node (node (lf 221195) (lf 1026906483659030556) (lf 221195) (lf 221195)) (node (lf 8707709976289488486540) (lf 138000521560072) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 52232641372183) (lf 855780697230000164) (lf 52232641372183) (lf 52232641372183)) (lf 3440955)) (node (node (lf 12013723795) (lf 105564659515436) (lf 12013723795) (lf 12013723795)) (node (lf 12685107373) (lf 1130496975964553252) (lf 12685107373) (lf 12685107373)) (lf 15101305041) (lf 3539321)) (node (node (lf 15944730714125) (lf 12482953274) (lf 15944730714125) (lf 15944730714125)) (node (lf 918844288368394372) (lf 1103490773510832196) (lf 918844288368394372) (lf 918844288368394372)) (lf 811059) (lf 5637570571))) (node (node (node (lf 1597603) (lf 8264979098121896673304) (lf 1597603) (lf 1597603)) (node (lf 125355399856260) (lf 1884244) (lf 125355399856260) (lf 125355399856260)) (node (lf 130305886871693) (lf 936849886958714892) (lf 130305886871693) (lf 130305886871693)) (lf 3178765)) (node (node (lf 112710479093893) (lf 125351036878888) (lf 112710479093893) (lf 112710479093893)) (node (lf 105564995944592) (lf 1130485979237498892) (lf 105564995944592) (lf 105564995944592)) (node (lf 8120868889) (lf 999900283486847014) (lf 8120868889) (lf 8120868889)) (lf 3260741)) (node (node (lf 702645114753925252) (lf 8412697176895033917484) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 1581121) (lf 138000521805862) (lf 1581121) (lf 1581121)) (lf 130307766132901) (lf 83571943735320)) (node (node (lf 1302559) (lf 1035940077366771776) (lf 1302559) (lf 1302559)) (node (lf 1646665) (lf 999913474338046032) (lf 1646665) (lf 1646665)) (lf 1859763) (lf 105562176651328))) (node (node (node (lf 13221568645) (lf 1008889885857841176) (lf 13221568645) (lf 13221568645)) (node (lf 1400875) (lf 123159932829786) (lf 1400875) (lf 1400875)) (node (lf 13893198023) (lf 1044936278552674324) (lf 13893198023) (lf 13893198023)) (lf 3162391)) (node (node (lf 1433739) (lf 1026930672914726952) (lf 1433739) (lf 1433739)) (node (lf 16577405095) (lf 1130488178797658132) (lf 16577405095) (lf 16577405095)) (node (lf 122610245066907) (lf 999907980739330118) (lf 122610245066907) (lf 122610245066907)) (lf 3244369)) (node (node (lf 1677910025) (lf 918844280247222324) (lf 1677910025) (lf 1677910025)) (node (lf 9445602264933595545776) (lf 1130525563669954602) (lf 9445602264933595545776) (lf 9445602264933595545776)) (lf 1108012517094375590) (lf 85770967351324)) (node (node (lf 14966841503) (lf 109956934828104) (lf 14966841503) (lf 14966841503)) (node (lf 7047094345) (lf 7305586267904576503816) (lf 7047094345) (lf 7047094345)) (lf 1693419988264583272) (lf 123154362794068))) (node (node (node (lf 22541666230281) (lf 1035953268822147096) (lf 22541666230281) (lf 22541666230281)) (node (lf 1351139264859291660) (lf 137998105485324) (lf 1351139264859291660) (lf 1351139264859291660)) (node (lf 941365585509941392) (lf 1044936278686892054) (lf 941365585509941392) (lf 941365585509941392)) (lf 3309863)) (node (node (lf 14026940557) (lf 1008926169741606952) (lf 14026940557) (lf 14026940557)) (node (lf 34638576050203) (lf 1130507970141470742) (lf 34638576050203) (lf 34638576050203)) (node (lf 6510338135) (lf 7674737351848366751806) (lf 6510338135) (lf 6510338135)) (lf 3490145)) (node (node (lf 50031738740763) (lf 1117012562409111604) (lf 50031738740763) (lf 50031738740763)) (node (lf 15235375299) (lf 138004279984232) (lf 15235375299) (lf 15235375299)) (lf 136355080077512) (lf 125353386082344)) (node (node (lf 1008911880251736216) (lf 125357748158536) (lf 1008911880251736216) (lf 1008911880251736216)) (node (lf 1044945627757707400) (lf 936845488643768328) (lf 1044945627757707400) (lf 1044945627757707400)) (lf 2105565) (lf 14630871130)))) (node (node (node (node (lf 1138821) (lf 9150287705672744402968) (lf 1138821) (lf 1138821)) (node (lf 1351717) (lf 136347495612500) (lf 1351717) (lf 1351717)) (node (lf 59928820162635) (lf 7010456379322219577356) (lf 59928820162635) (lf 59928820162635)) (lf 3252619)) (node (node (lf 1269899) (lf 1035947771532361756) (lf 1269899) (lf 1269899)) (node (lf 11879702695) (lf 1130507969201946632) (lf 11879702695) (lf 11879702695)) (node (lf 5839167513) (lf 936849888569327652) (lf 5839167513) (lf 5839167513)) (lf 3277119)) (node (node (lf 7748434236364146507923) (lf 9150485875051465343020) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12684992669) (lf 138001058660388) (lf 12684992669) (lf 12684992669)) (lf 15369789635) (lf 3391869)) (node (node (lf 156132597465100) (lf 8412724206189379584058) (lf 156132597465100) (lf 156132597465100)) (node (lf 1026932878649892996) (lf 936857581996605510) (lf 1026932878649892996) (lf 1026932878649892996)) (lf 2056437) (lf 136348502523956))) (node (node (node (lf 1409359877) (lf 7527136356769936703512) (lf 1409359877) (lf 1409359877)) (node (lf 1324080283297005574) (lf 14630469718) (lf 1324080283297005574) (lf 1324080283297005574)) (node (lf 130306155323533) (lf 6051207677487115059220) (lf 130306155323533) (lf 130306155323533)) (lf 3326221)) (node (node (lf 7526974222789667537028) (lf 981886979388424232) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 1466515) (lf 1130496974353940492) (lf 1466515) (lf 1466515)) (node (lf 8120770585) (lf 891809494651682858) (lf 8120770585) (lf 8120770585)) (lf 3227975)) (node (node (lf 85772108734596) (lf 9150593961442522431532) (lf 85772108734596) (lf 85772108734596)) (node (lf 12953575613) (lf 1130507971215212582) (lf 12953575613) (lf 12953575613)) (lf 9003056068993060733092) (lf 837753102634795032)) (node (node (lf 4228112407) (lf 12885606464) (lf 4228112407) (lf 4228112407)) (node (lf 40136939708425) (lf 5534689829625983565832) (lf 40136939708425) (lf 40136939708425)) (lf 958565) (lf 1116998269764829248))) (node (node (node (lf 11074183301) (lf 981868287690981400) (lf 11074183301) (lf 11074183301)) (node (lf 1342104577679573002) (lf 9150612001129799385178) (lf 1342104577679573002) (lf 1342104577679573002)) (node (lf 5436448841) (lf 8191246162823429537812) (lf 5436448841) (lf 5436448841)) (lf 3326231)) (node (node (lf 1695879) (lf 5772050472) (lf 1695879) (lf 1695879)) (node (lf 855785096216887446) (lf 134701986775060) (lf 855785096216887446) (lf 855785096216887446)) (node (lf 9224371956933029675162) (lf 891820490707484740) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 3178841)) (node (node (lf 101715094462613) (lf 5772050484) (lf 101715094462613) (lf 101715094462613)) (node (lf 5570601027) (lf 138001461411902) (lf 5570601027) (lf 5570601027)) (lf 7047258153) (lf 1116978478555529244)) (node (node (lf 12953313433) (lf 13422461000) (lf 12953313433) (lf 12953313433)) (node (lf 114912455614661) (lf 7305604282303086018568) (lf 114912455614661) (lf 114912455614661)) (lf 1153058410315284664) (lf 136348502523988))) (node (node (node (lf 79791760533807327459983364) (lf 10469310492) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 97318390292621) (lf 138003608412254) (lf 97318390292621) (lf 97318390292621)) (node (lf 6107603027) (lf 828753601236353050) (lf 6107603027) (lf 6107603027)) (lf 3260715)) (node (node (lf 1450129) (lf 1117015860944044072) (lf 1450129) (lf 1450129)) (node (lf 1414162721943142426) (lf 1130514567211335702) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 1008928926708908190) (lf 7674755370644922777670) (lf 1008928926708908190) (lf 1008928926708908190)) (lf 3457381)) (node (node (lf 102815008792731) (lf 1117018059967332404) (lf 102815008792731) (lf 102815008792731)) (node (lf 97926090784102505085681668) (lf 138001998348358) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (lf 892973) (lf 136348502523944)) (node (node (lf 1335331) (lf 136352864600136) (lf 1335331) (lf 1335331)) (node (lf 50032947060803) (lf 891813890416492552) (lf 50032947060803) (lf 50032947060803)) (lf 2007229) (lf 15033491552)))) (node (node (node (node (lf 1138823) (lf 1008889885857480728) (lf 1138823) (lf 1138823)) (node (lf 55528357437477) (lf 14630469716) (lf 55528357437477) (lf 55528357437477)) (node (lf 59928551661581) (lf 828753600296828940) (lf 59928551661581) (lf 59928551661581)) (lf 3449251)) (node (node (lf 42334217805837) (lf 9150611967044938924060) (lf 42334217805837) (lf 42334217805837)) (node (lf 12819226791) (lf 1130512367248523272) (lf 12819226791) (lf 12819226791)) (node (lf 8120885321) (lf 101166882275366) (lf 8120885321) (lf 8120885321)) (lf 3408193)) (node (node (lf 46732801155093) (lf 1008900880974118956) (lf 46732801155093) (lf 46732801155093)) (node (lf 4228341791) (lf 1130512369127571492) (lf 4228341791) (lf 4228341791)) (lf 1035953273856082082) (lf 3506557)) (node (node (lf 14832345243) (lf 136351925076026) (lf 14832345243) (lf 14832345243)) (node (lf 1468220762355195910) (lf 1130525565549002822) (lf 1468220762355195910) (lf 1468220762355195910)) (lf 2056439) (lf 102263641767994))) (node (node (node (lf 2483134469) (lf 900803494129762328) (lf 2483134469) (lf 2483134469)) (node (lf 15503515811) (lf 15033172054) (lf 15503515811) (lf 15503515811)) (node (lf 8117504253868195217548) (lf 7674521155976508391444) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 3260687)) (node (node (lf 139271) (lf 1116994970222805032) (lf 139271) (lf 139271)) (node (lf 1387172460461703188) (lf 1130507969470382092) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 12691900407449651839000) (lf 114361558761552) (lf 12691900407449651839000) (lf 12691900407449651839000)) (lf 3195211)) (node (node (lf 10256777027746147745798) (lf 136350985551916) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 17248559295) (lf 1130525563401519142) (lf 17248559295) (lf 17248559295)) (lf 135805324288199) (lf 83571944095768)) (node (node (lf 1302679) (lf 119859653066816) (lf 1302679) (lf 1302679)) (node (lf 7047028807) (lf 7231790284410349322248) (lf 7047028807) (lf 7047028807)) (lf 2007269) (lf 112159246417996))) (node (node (node (lf 188423) (lf 10201251864) (lf 188423) (lf 188423)) (node (lf 783720904639398026) (lf 125359358771296) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 114912858317001) (lf 101166882144278) (lf 114912858317001) (lf 114912858317001)) (lf 3375389)) (node (node (lf 7600842271574581133446) (lf 15435726888) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 1107989974287171734) (lf 1130517865612050452) (lf 1107989974287171734) (lf 1107989974287171734)) (node (lf 14832853197) (lf 999907981276201030) (lf 14832853197) (lf 14832853197)) (lf 3490139)) (node (node (lf 10268876937) (lf 136347495596084) (lf 10268876937) (lf 10268876937)) (node (lf 13356277955) (lf 138001998282822) (lf 13356277955) (lf 13356277955)) (lf 7047028777) (lf 105562444922920)) (node (node (lf 15100780697) (lf 13422477384) (lf 15100780697) (lf 15100780697)) (node (lf 114912455614601) (lf 792724803009429512) (lf 114912455614601) (lf 114912455614601)) (lf 2056379) (lf 125353386082390))) (node (node (node (lf 110511187370117) (lf 8043618171436002656284) (lf 110511187370117) (lf 110511187370117)) (node (lf 97318390243469) (lf 1103464381204840456) (lf 97318390243469) (lf 97318390243469)) (node (lf 14698569923) (lf 936849887898239002) (lf 14698569923) (lf 14698569923)) (lf 3457325)) (node (node (lf 1543675923) (lf 136354877866024) (lf 1543675923) (lf 1543675923)) (node (lf 105015911276699) (lf 1130494776270176282) (lf 105015911276699) (lf 105015911276699)) (lf 122610177917086) (lf 3482023)) (node (node (lf 120409073901723) (lf 900822185693216826) (lf 120409073901723) (lf 120409073901723)) (node (lf 97926681115943860034904068) (lf 138003608961118) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (lf 15906676941) (lf 918828887084204043)) (node (node (lf 3422904355) (lf 1117004865827668044) (lf 3422904355) (lf 3422904355)) (node (lf 1486237360089219082) (lf 7305766411889671651336) (lf 1486237360089219082) (lf 1486237360089219082)) (lf 974943) (lf 1117015862219309152))))) (node (node (node (node (node (lf 548869) (lf 136354878021752) (lf 548869) (lf 548869)) (node (lf 15235063971) (lf 123158993305676) (lf 15235063971) (lf 15235063971)) (node (lf 8043708269824413548682) (lf 7674737322161552801800) (lf 8043708269824413548682) (lf 8043708269824413548682)) (lf 17249018049)) (node (node (lf 900803498022609030) (lf 10469670940) (lf 900803498022609030) (lf 900803498022609030)) (node (lf 6936768500368374268044) (lf 1130494775062216712) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 6376054855) (lf 828753601907441700) (lf 6376054855) (lf 6376054855)) (lf 3522869)) (node (node (lf 12013707411) (lf 11543150636) (lf 12013707411) (lf 12013707411)) (node (lf 9224218816401005428890) (lf 1130507970409906202) (lf 9224218816401005428890) (lf 9224218816401005428890)) (lf 141302345490641) (lf 3424633)) (node (node (lf 8043618171440365453450) (lf 1008908577555513402) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 125907571875973) (lf 1130517868430622782) (lf 125907571875973) (lf 125907571875973)) (lf 7315726417) (lf 102258474123275))) (node (node (node (lf 1597579) (lf 1116976278525083672) (lf 1597579) (lf 1597579)) (node (lf 94569074278532) (lf 126459138834516) (lf 94569074278532) (lf 94569074278532)) (node (lf 121509793849541) (lf 855780695619387404) (lf 121509793849541) (lf 121509793849541)) (lf 3227913)) (node (node (lf 112710479126669) (lf 11543085096) (lf 112710479126669) (lf 112710479126669)) (node (lf 105564995961004) (lf 1130525561388253192) (lf 105564995961004) (lf 105564995961004)) (node (lf 6510256153) (lf 891813892429758502) (lf 6510256153) (lf 6510256153)) (lf 3178821)) (node (node (lf 86321931657363) (lf 11543429164) (lf 86321931657363) (lf 86321931657363)) (node (lf 12819325103) (lf 1103509463061299236) (lf 12819325103) (lf 12819325103)) (lf 107598678076773038304034852) (lf 3506559)) (node (node (lf 12684861581) (lf 918839882737614912) (lf 12684861581) (lf 12684861581)) (node (lf 1035937878814244998) (lf 999910175803162698) (lf 1035937878814244998) (lf 1035937878814244998)) (lf 2056403) (lf 1116994971229945914))) (node (node (node (lf 9463472261) (lf 8043699234030272217112) (lf 9463472261) (lf 9463472261)) (node (lf 57727112241161) (lf 16643981398) (lf 57727112241161) (lf 57727112241161)) (node (lf 14027448523) (lf 891809493175287828) (lf 14027448523) (lf 14027448523)) (lf 3227925)) (node (node (lf 1433745) (lf 109956800512040) (lf 1433745) (lf 1433745)) (node (lf 12819308711) (lf 1130525561656688652) (lf 12819308711) (lf 12819308711)) (node (lf 1558297154224275482) (lf 891820490170613828) (lf 1558297154224275482) (lf 1558297154224275482)) (lf 3490125)) (node (node (lf 1253401) (lf 981890277923356724) (lf 1253401) (lf 1253401)) (node (lf 141300197695665) (lf 1130512369530224682) (lf 141300197695665) (lf 141300197695665)) (lf 1044962122311188646) (lf 1116976279532273688)) (node (node (lf 14966579355) (lf 918844280784126024) (lf 14966579355) (lf 14966579355)) (node (lf 7047028805) (lf 792716006916276232) (lf 7047028805) (lf 7047028805)) (lf 2040055) (lf 13690830859))) (node (node (node (lf 1368199) (lf 9150566928849641881624) (lf 1368199) (lf 1368199)) (node (lf 24741897609229) (lf 1117019166726881380) (lf 24741897609229) (lf 24741897609229)) (node (lf 123709085556881) (lf 1044931880640380950) (lf 123709085556881) (lf 123709085556881)) (lf 3162407)) (node (node (lf 9731940489) (lf 125351037157416) (lf 9731940489) (lf 9731940489)) (node (lf 136902151184537) (lf 134701986791446) (lf 136902151184537) (lf 136902151184537)) (node (lf 1826911) (lf 1044949475108126800) (lf 1826911) (lf 1826911)) (lf 3318163)) (node (node (lf 1269787) (lf 136347495612468) (lf 1269787) (lf 1269787)) (node (lf 14161600707) (lf 134705074012254) (lf 14161600707) (lf 14161600707)) (lf 136355080093924) (lf 9060401192)) (node (node (lf 15101075609) (lf 123158724870216) (lf 15101075609) (lf 15101075609)) (node (lf 128107132035209) (lf 882802293115224072) (lf 128107132035209) (lf 128107132035209)) (lf 2056381) (lf 136348770959446)))) (node (node (node (node (lf 548899) (lf 702645110390882328) (lf 548899) (lf 548899)) (node (lf 12013887651) (lf 123151745466452) (lf 12013887651) (lf 12013887651)) (node (lf 981897982089117834) (lf 8560226073697495678984) (lf 981897982089117834) (lf 981897982089117834)) (lf 3187075)) (node (node (lf 352267) (lf 10469687324) (lf 352267) (lf 352267)) (node (lf 8707709974640019669132) (lf 134702523547656) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 6510272597) (lf 891809494249029668) (lf 6510272597) (lf 6510272597)) (lf 3473723)) (node (node (lf 14161207443) (lf 900814489111822380) (lf 14161207443) (lf 14161207443)) (node (lf 12685107357) (lf 134701986906148) (lf 12685107357) (lf 12685107357)) (lf 17248821457) (lf 3187075)) (node (node (lf 156132597514260) (lf 1035947773545627706) (lf 156132597514260) (lf 156132597514260)) (node (lf 8412634141899923931268) (lf 1130512371275055172) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 679987) (lf 9060401204))) (node (node (node (lf 7158066364012550996100) (lf 1035930179077619736) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1026915284114751620) (lf 16643981396) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 121510062301381) (lf 1044936278015803404) (lf 121510062301381) (lf 121510062301381)) (lf 3195149)) (node (node (lf 112711552835717) (lf 15435464744) (lf 112711552835717) (lf 112711552835717)) (node (lf 3959857203) (lf 1103472078054785036) (lf 3959857203) (lf 3959857203)) (node (lf 8120967241) (lf 1044936279760633894) (lf 8120967241) (lf 8120967241)) (lf 3342661)) (node (node (lf 85772108734610) (lf 119858310889516) (lf 85772108734610) (lf 85772108734610)) (node (lf 21475369022) (lf 101166210785318) (lf 21475369022) (lf 21475369022)) (lf 128108474179749) (lf 83572212170776)) (node (node (lf 2080595991) (lf 12885590080) (lf 2080595991) (lf 2080595991)) (node (lf 44535120453701) (lf 1130525566220091472) (lf 44535120453701) (lf 44535120453701)) (lf 1728691) (lf 105562176667712))) (node (node (node (lf 10000375941) (lf 1026904284635758616) (lf 10000375941) (lf 10000375941)) (node (lf 10994520700901422022666) (lf 9150593986731289870426) (lf 10994520700901422022666) (lf 10994520700901422022666)) (node (lf 14966972619) (lf 7674701299961603538964) (lf 14966972619) (lf 14966972619)) (lf 3211543)) (node (node (lf 1695883) (lf 1117002666804314152) (lf 1695883) (lf 1695883)) (node (lf 12819259543) (lf 1103472078591655956) (lf 12819259543) (lf 12819259543)) (node (lf 122610245001371) (lf 1044943977013116998) (lf 122610245001371) (lf 122610245001371)) (lf 3342673)) (node (node (lf 1677893641) (lf 109956800512052) (lf 1677893641) (lf 1677893641)) (node (lf 1597507) (lf 16443179184) (lf 1597507) (lf 1597507)) (lf 1908841) (lf 85770967367708)) (node (node (lf 10671595673) (lf 981894675970031688) (lf 10671595673) (lf 10671595673)) (node (lf 5436416009) (lf 7674521149379438624776) (lf 5436416009) (lf 5436416009)) (lf 141303956185273) (lf 125353386082388))) (node (node (node (lf 40134926016521) (lf 136349643374616) (lf 40134926016521) (lf 40134926016521)) (node (lf 11068532857727317475340) (lf 137999716098084) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 1008921229322190992) (lf 7674737329858134196246) (lf 1008921229322190992) (lf 1008921229322190992)) (lf 3457321)) (node (node (lf 1187977) (lf 14630469672) (lf 1187977) (lf 1187977)) (node (lf 32439015923739) (lf 1103489670912180246) (lf 32439015923739) (lf 32439015923739)) (node (lf 6376087639) (lf 7674737355146901635140) (lf 6376087639) (lf 6376087639)) (lf 3514795)) (node (node (lf 85231410240267290920763402) (lf 15033172020) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 1613893) (lf 138001461477438) (lf 1613893) (lf 1613893)) (lf 1941613) (lf 15436144680)) (node (node (lf 1008911880251736208) (lf 9150611991234194735176) (lf 1008911880251736208) (lf 1008911880251736208)) (node (lf 1044949476249747592) (lf 999895883427069960) (lf 1044949476249747592) (lf 1044949476249747592)) (lf 2105533) (lf 1026943869403299936)))) (node (node (node (node (lf 1204357) (lf 900803493189976088) (lf 1204357) (lf 1204357)) (node (lf 29139809902627) (lf 1008926169741606996) (lf 29139809902627) (lf 29139809902627)) (node (lf 44535388921869) (lf 7453178237092054122508) (lf 44535388921869) (lf 44535388921869)) (lf 3293443)) (node (node (lf 1400971) (lf 119857237147676) (lf 1400971) (lf 1400971)) (node (lf 12819243183) (lf 1103489669972656136) (lf 12819243183) (lf 12819243183)) (node (lf 6510272585) (lf 1044936279626416164) (lf 6510272585) (lf 6510272585)) (lf 3309887)) (node (node (lf 1220629) (lf 112161729380396) (lf 1220629) (lf 1220629)) (node (lf 864795044787617948) (lf 1130507971080994852) (lf 864795044787617948) (lf 864795044787617948)) (lf 15369789603) (lf 3416479)) (node (node (lf 10537361557) (lf 123157785346106) (lf 10537361557) (lf 10537361557)) (node (lf 1630279) (lf 1130517868967493702) (lf 1630279) (lf 1630279)) (lf 2007267) (lf 864793387331960843))) (node (node (node (lf 2483101701) (lf 8043645190834743672856) (lf 2483101701) (lf 2483101701)) (node (lf 1324080283297005574) (lf 1117012562409111638) (lf 1324080283297005574) (lf 1324080283297005574)) (node (lf 121509793800333) (lf 6124994653782087483412) (lf 121509793800333) (lf 121509793800333)) (lf 3162383)) (node (node (lf 7527046280383705464964) (lf 1008908577555300392) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 12550824099) (lf 134701986709516) (lf 12550824099) (lf 12550824099)) (node (lf 12691792315561036808216) (lf 936849888971980842) (lf 12691792315561036808216) (lf 12691792315561036808216)) (lf 3260743)) (node (node (lf 1237015) (lf 125355869110316) (lf 1237015) (lf 1237015)) (node (lf 106115691389105) (lf 1130512369261789222) (lf 106115691389105) (lf 106115691389105)) (lf 9003074083391570215076) (lf 837753097467133963)) (node (node (lf 6375596055) (lf 8265123235300205346880) (lf 6375596055) (lf 6375596055)) (node (lf 5436416071) (lf 6124985639985762959368) (lf 5436416071) (lf 5436416071)) (lf 958549) (lf 109960223178824))) (node (node (node (lf 13221666949) (lf 1008889885857857560) (lf 13221666949) (lf 13221666949)) (node (lf 102816082665643) (lf 15436824666) (lf 102816082665643) (lf 102816082665643)) (node (lf 6510223437) (lf 792723704437309462) (lf 6510223437) (lf 6510223437)) (lf 3162395)) (node (node (lf 1433759) (lf 119852807913512) (lf 1433759) (lf 1433759)) (node (lf 1107989974287270054) (lf 134702523645972) (lf 1107989974287270054) (lf 1107989974287270054)) (node (lf 9224371956933029609626) (lf 936856486981271620) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 3277145)) (node (node (lf 10268893321) (lf 119852807913524) (lf 10268893321) (lf 10268893321)) (node (lf 5033746499) (lf 134703329181764) (lf 5033746499) (lf 5033746499)) (lf 66527500738601) (lf 94567328481320)) (node (node (lf 15100797081) (lf 1117002666804412488) (lf 15100797081) (lf 15100797081)) (node (lf 128106595147973) (lf 792723703497785352) (lf 128106595147973) (lf 128106595147973)) (lf 1121531563521933496) (lf 136348770959444))) (node (node (node (lf 79791760605864921497911300) (lf 1116978477548240924) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 130304007577771) (lf 1130480481410842632) (lf 130304007577771) (lf 130304007577771)) (node (lf 6107619411) (lf 7674611231267590848538) (lf 6107619411) (lf 6107619411)) (lf 3309867)) (node (node (lf 1712273) (lf 126459138834472) (lf 1712273) (lf 1712273)) (node (lf 105016045559963) (lf 1130517865746268182) (lf 105016045559963) (lf 105016045559963)) (node (lf 123160269373598) (lf 8191291226307494019142) (lf 123160269373598) (lf 123160269373598)) (lf 3539301)) (node (node (lf 102814874558611) (lf 1884212) (lf 102814874558611) (lf 102814874558611)) (node (lf 97926681079912863791333380) (lf 138002266783818) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 7315693645) (lf 94561490010123)) (node (node (lf 2617548835) (lf 981896874993287244) (lf 2617548835) (lf 2617548835)) (node (lf 12175256454401242972170) (lf 936849886690279432) (lf 12175256454401242972170) (lf 12175256454401242972170)) (lf 1941725) (lf 15033171979)))) (node (node (node (node (lf 1204359) (lf 10200875032) (lf 1204359) (lf 1204359)) (node (lf 55528894308389) (lf 1117012562409111636) (lf 55528894308389) (lf 55528894308389)) (node (lf 12249124497688531386380) (lf 828755799320117260) (lf 12249124497688531386380) (lf 12249124497688531386380)) (lf 3482023)) (node (node (lf 80999653353768227677749252) (lf 15436316700) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 855780697969082534) (lf 1130514566271811592) (lf 855780697969082534) (lf 855780697969082534)) (node (lf 5839069209) (lf 891809494383247398) (lf 5839069209) (lf 5839069209)) (lf 3440961)) (node (node (lf 46732801187861) (lf 11543412780) (lf 46732801187861) (lf 46732801187861)) (node (lf 1432179870104240158) (lf 1130514568150859812) (lf 1432179870104240158) (lf 1432179870104240158)) (lf 1876069) (lf 3539325)) (node (node (lf 86322065875085) (lf 7527172407557188288576) (lf 86322065875085) (lf 86322065875085)) (node (lf 1468220762288046086) (lf 1103509465343000646) (lf 1468220762288046086) (lf 1468220762288046086)) (lf 2023651) (lf 102260219002891))) (node (node (node (lf 4630618117) (lf 8265042148516679974936) (lf 4630618117) (lf 4630618117)) (node (lf 15503581351) (lf 1117015860944044118) (lf 15503581351) (lf 15503581351)) (node (lf 8707800064226900869260) (lf 792723704303091732) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 3293455)) (node (node (lf 1215988393138274310) (lf 981890277923356712) (lf 1215988393138274310) (lf 1215988393138274310)) (node (lf 11363716796102272647188) (lf 1130512367516958732) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 1794139) (lf 122058140155998) (lf 1794139) (lf 1794139)) (lf 3244363)) (node (node (lf 10256777031044749778950) (lf 981886979388424244) (lf 10256777031044749778950) (lf 10256777031044749778950)) (node (lf 106115557171377) (lf 134701986955306) (lf 106115557171377) (lf 106115557171377)) (lf 128108608413863) (lf 83571944112152)) (node (node (lf 1564831) (lf 9150566950839874437184) (lf 1564831) (lf 1564831)) (node (lf 4899528713) (lf 7305577260705321746440) (lf 4899528713) (lf 4899528713)) (lf 991351) (lf 112155958018059))) (node (node (node (lf 319495) (lf 1116976278525362200) (lf 319495) (lf 319495)) (node (lf 837765199746654346) (lf 9150612004428334268512) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 123709085573325) (lf 855780696290476054) (lf 123709085573325) (lf 123709085573325)) (lf 3391773)) (node (node (lf 1187857) (lf 688168) (lf 1187857) (lf 1187857)) (node (lf 1107989973884518550) (lf 1103503964429336596) (lf 1107989973884518550) (lf 1107989973884518550)) (node (lf 14832853149) (lf 1044943977549987910) (lf 14832853149) (lf 14832853149)) (lf 3162463)) (node (node (lf 12416393365) (lf 119852807929908) (lf 12416393365) (lf 12416393365)) (node (lf 13624713411) (lf 134703731834954) (lf 13624713411) (lf 13624713411)) (lf 136904835916005) (lf 109960223064104)) (node (node (lf 12953297041) (lf 1117002666804428872) (lf 12953297041) (lf 12953297041)) (node (lf 128106595147913) (lf 828753600028393480) (lf 128106595147913) (lf 128106595147913)) (lf 25502318700) (lf 15436144726))) (node (node (node (lf 110511187435657) (lf 8043645193033766928412) (lf 110511187435657) (lf 110511187435657)) (node (lf 130304007577765) (lf 1130485978969063432) (lf 130304007577765) (lf 130304007577765)) (node (lf 14698569875) (lf 1044936278955327514) (lf 14698569875) (lf 14698569875)) (lf 3522861)) (node (node (lf 1812111379) (lf 16643981352) (lf 1812111379) (lf 1812111379)) (node (lf 105015911211163) (lf 1130496975293464602) (lf 105015911211163) (lf 105015911211163)) (lf 1843297) (lf 3539313)) (node (node (lf 120409073868947) (lf 8265042167208377647162) (lf 120409073868947) (lf 120409073868947)) (node (lf 125907571876035) (lf 134705745166440) (lf 125907571876035) (lf 125907571876035)) (lf 15906676909) (lf 94563637493771)) (node (node (lf 6644129827) (lf 13690912844) (lf 6644129827) (lf 6644129827)) (node (lf 113813212455107) (lf 7305793433487435923464) (lf 113813212455107) (lf 113813212455107)) (lf 974911) (lf 15301640203))))) (node (node (node (node (node (lf 155655) (lf 16644104312) (lf 155655) (lf 155655)) (node (lf 11476983971) (lf 9150611993433217990732) (lf 11476983971) (lf 11476983971)) (node (lf 927853687049044106) (lf 8191246156226359771144) (lf 927853687049044106) (lf 927853687049044106)) (lf 17248821441)) (node (node (lf 1138699) (lf 1116978477548601372) (lf 1138699) (lf 1138699)) (node (lf 8707709976289488486564) (lf 1130496974085505032) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 6376054807) (lf 792727003911766052) (lf 6376054807) (lf 6376054807)) (lf 3359035)) (node (node (lf 14161191059) (lf 1116987273641361452) (lf 14161191059) (lf 14161191059)) (node (lf 9224227823600260169882) (lf 1130514567479771162) (lf 9224227823600260169882) (lf 9224227823600260169882)) (lf 15101321425) (lf 3449251)) (node (node (lf 8043618172539877081226) (lf 1116994970223018042) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 125907840311429) (lf 1130525565012131902) (lf 125907840311429) (lf 125907840311429)) (lf 202317388120144) (lf 105557411659787))) (node (node (node (lf 1335443) (lf 837753099212242968) (lf 1335443) (lf 1335443)) (node (lf 125355869642914) (lf 15301640276) (lf 125355869642914) (lf 125355869642914)) (node (lf 112713566560397) (lf 891809492638416908) (lf 112713566560397) (lf 112713566560397)) (lf 3260681)) (node (node (lf 112711552868493) (lf 1116987273641295912) (lf 112711552868493) (lf 112711552868493)) (node (lf 97318457409680) (lf 1103509461182251016) (lf 97318457409680) (lf 97318457409680)) (node (lf 8120868937) (lf 909828290939273254) (lf 8120868937) (lf 8120868937)) (lf 3195205)) (node (node (lf 86321931657349) (lf 1116987273641639980) (lf 86321931657349) (lf 86321931657349)) (node (lf 12819325087) (lf 1130496976098770982) (lf 12819325087) (lf 12819325087)) (lf 128108474425541) (lf 3539327)) (node (node (lf 14832345229) (lf 8043699256020504772672) (lf 14832345229) (lf 14832345229)) (node (lf 1035941177416278150) (lf 1130525565817438282) (lf 1035941177416278150) (lf 1035941177416278150)) (lf 2056371) (lf 900825487650652224))) (node (node (node (lf 10000343173) (lf 83568655761432) (lf 10000343173) (lf 10000343173)) (node (lf 57727112224777) (lf 8412724223781565628506) (lf 57727112224777) (lf 57727112224777)) (node (lf 14027448519) (lf 891813891221798932) (lf 14027448519) (lf 14027448519)) (lf 3277077)) (node (node (lf 1695889) (lf 109956934729768) (lf 1695889) (lf 1695889)) (node (lf 12819308695) (lf 1103509461450686476) (lf 12819308695) (lf 12819308695)) (node (lf 1558295504352788506) (lf 999906881227702340) (lf 1558295504352788506) (lf 1558295504352788506)) (lf 3178833)) (node (node (lf 13745439023113) (lf 12885426228) (lf 13745439023113) (lf 13745439023113)) (node (lf 17248559289) (lf 1130514568553513002) (lf 17248559289) (lf 17248559289)) (lf 9076843046387410583718) (lf 774704906874748956)) (node (node (lf 12819095703) (lf 8043699260418551283784) (lf 12819095703) (lf 12819095703)) (node (lf 4899512329) (lf 828744803935240200) (lf 4899512329) (lf 4899512329)) (lf 2023655) (lf 1117004866834595916))) (node (node (node (lf 1630343) (lf 123155503644696) (lf 1630343) (lf 1630343)) (node (lf 1351104630041640972) (lf 136354743648356) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 1008921229322191048) (lf 891813891356016662) (lf 1008921229322191048) (lf 1008921229322191048)) (lf 3211559)) (node (node (lf 1187981) (lf 15435743272) (lf 1187981) (lf 1187981)) (node (lf 136352328261784) (lf 134702523662358) (lf 136352328261784) (lf 136352328261784)) (node (lf 53332690034775) (lf 1044957171689521246) (lf 53332690034775) (lf 53332690034775)) (lf 3342687)) (node (node (lf 50029725442067) (lf 126458467663924) (lf 50029725442067) (lf 50029725442067)) (node (lf 15235342531) (lf 138003608895582) (lf 15235342531) (lf 15235342531)) (lf 1117020816129425608) (lf 9328836648)) (node (node (lf 864778000343957648) (lf 9150593976835685220424) (lf 864778000343957648) (lf 864778000343957648)) (node (lf 1044949476249747652) (lf 891809492369981448) (lf 1044949476249747652) (lf 1044949476249747652)) (lf 2105589) (lf 126458468032602)))) (node (node (node (node (lf 77978150488493595035746308) (lf 702645110525100056) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 15235113123) (lf 125351037157460) (lf 15235113123) (lf 15235113123)) (node (lf 1679437) (lf 6272586616372495335436) (lf 1679437) (lf 1679437)) (lf 3195139)) (node (node (lf 614411) (lf 1116978477548617756) (lf 614411) (lf 614411)) (node (lf 8707709976289488437388) (lf 138001058430984) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 5839167561) (lf 909823892758544420) (lf 5839167561) (lf 5839167561)) (lf 3522875)) (node (node (lf 12013756563) (lf 8265042159511796252716) (lf 12013756563) (lf 12013756563)) (node (lf 12953559213) (lf 138000521789476) (lf 12953559213) (lf 12953559213)) (lf 1153045214564942032) (lf 3219847)) (node (node (lf 156132597514252) (lf 119859250413626) (lf 156132597514252) (lf 156132597514252)) (node (lf 1026930679425286276) (lf 1103509465208782916) (lf 1026930679425286276) (lf 1026930679425286276)) (lf 13651122103079349665842) (lf 123154362794036))) (node (node (node (lf 1089541) (lf 102264782405656) (lf 1089541) (lf 1089541)) (node (lf 125355869642884) (lf 1008926169741606998) (lf 125355869642884) (lf 125355869642884)) (node (lf 130306155323589) (lf 7453340366678639755276) (lf 130306155323589) (lf 130306155323589)) (lf 3244301)) (node (node (lf 112711552966797) (lf 426024) (lf 112711552966797) (lf 112711552966797)) (node (lf 1532083) (lf 1130493675819008012) (lf 1532083) (lf 1532083)) (node (lf 6510157849) (lf 7674737338654227218470) (lf 6510157849) (lf 6510157849)) (lf 3162439)) (node (node (lf 83572884127876) (lf 9150566939844758159404) (lf 83572884127876) (lf 83572884127876)) (node (lf 21475369022) (lf 134702523793446) (lf 21475369022) (lf 21475369022)) (lf 9003074085041039229124) (lf 774702701744422923)) (node (node (lf 4228112411) (lf 1116998268757901376) (lf 4228112411) (lf 4228112411)) (node (lf 4899528773) (lf 1103509466014089296) (lf 4899528773) (lf 4899528773)) (lf 9224480056518695862450) (lf 126456723202112))) (node (node (node (lf 11074117765) (lf 10201235480) (lf 11074117765) (lf 11074117765)) (node (lf 1342096881098178570) (lf 1035953273251332186) (lf 1342096881098178570) (lf 1342096881098178570)) (node (lf 14966972615) (lf 7305793440084505690132) (lf 14966972615) (lf 14966972615)) (lf 3227927)) (node (node (lf 1302663) (lf 981896874993221672) (lf 1302663) (lf 1302663)) (node (lf 12819161239) (lf 1130493676355878932) (lf 12819161239) (lf 12819161239)) (node (lf 120410684874907) (lf 1044946176036372554) (lf 120410684874907) (lf 120410684874907)) (lf 3424597)) (node (node (lf 10268893333) (lf 1008916274136809524) (lf 10268893333) (lf 10268893333)) (node (lf 4765294659) (lf 16845832368) (lf 4765294659) (lf 4765294659)) (lf 8121032805) (lf 1026906486007955484)) (node (node (lf 12953313437) (lf 1008916274136907848) (lf 12953313437) (lf 12953313437)) (node (lf 57729796874249) (lf 8191029983444245594120) (lf 57729796874249) (lf 57729796874249)) (lf 1153058410315284712) (lf 15436144724))) (node (node (node (lf 40134926082057) (lf 85767544438812) (lf 40134926082057) (lf 40134926082057)) (node (lf 1351139264859242508) (lf 16845766773) (lf 1351139264859242508) (lf 1351139264859242508)) (node (lf 1008921229322158224) (lf 8191291199919214952470) (lf 1008921229322158224) (lf 1008921229322158224)) (lf 3195179)) (node (node (lf 11879456905) (lf 126458870366248) (lf 11879456905) (lf 11879456905)) (node (lf 1414164371814629402) (lf 1103490770423824406) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 12913153249393756520478) (lf 8191246189211708604484) (lf 12913153249393756520478) (lf 12913153249393756520478)) (lf 3391845)) (node (node (lf 85232590831888008332066826) (lf 1117015860944044084) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 46734412161093) (lf 134703329247300) (lf 46734412161093) (lf 46734412161093)) (lf 893029) (lf 1105960)) (node (node (lf 1008911880251703440) (lf 15436677192) (lf 1008911880251703440) (lf 1008911880251703440)) (node (lf 1044949476249731208) (lf 1044931879700856840) (lf 1044949476249731208) (lf 1044949476249731208)) (lf 2007277) (lf 126458870685792)))) (node (node (node (node (lf 1335429) (lf 83568521183256) (lf 1335429) (lf 1335429)) (node (lf 55528894275619) (lf 1026940568519524436) (lf 55528894275619) (lf 55528894275619)) (node (lf 42336231399437) (lf 8191048000041778364428) (lf 42336231399437) (lf 42336231399437)) (lf 3318163)) (node (node (lf 1663115) (lf 9150566931048665137180) (lf 1663115) (lf 1663115)) (node (lf 11745452199) (lf 1130511267736879112) (lf 11745452199) (lf 11745452199)) (node (lf 8120967255) (lf 7674737337554715590692) (lf 8120967255) (lf 8120967255)) (lf 3350935)) (node (node (lf 29139004497941) (lf 94563772039212) (lf 29139004497941) (lf 29139004497941)) (node (lf 1564735) (lf 1103489671851704356) (lf 1564735) (lf 1564735)) (lf 15504007363) (lf 3441021)) (node (node (lf 10537361549) (lf 9150593969139103825978) (lf 10537361549) (lf 10537361549)) (node (lf 12027664485213765386246) (lf 999907976779907142) (lf 12027664485213765386246) (lf 12027664485213765386246)) (lf 2007251) (lf 900822184887795723))) (node (node (node (lf 4630585349) (lf 105563317338136) (lf 4630585349) (lf 4630585349)) (node (lf 161630826807302) (lf 1026943867054456918) (lf 161630826807302) (lf 161630826807302)) (node (lf 130305886822541) (lf 792716007721582612) (lf 130305886822541) (lf 130305886822541)) (lf 3211535)) (node (node (lf 7527046286980775231620) (lf 126456319918120) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 12550824083) (lf 138000521592844) (lf 12550824083) (lf 12550824083)) (node (lf 12691900401952093700120) (lf 107764488994884) (lf 12691900401952093700120) (lf 12691900401952093700120)) (lf 3342663)) (node (node (lf 10256524826167014998022) (lf 9150611975841031946284) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 12953575609) (lf 1130514568285077542) (lf 12953575609) (lf 12953575609)) (lf 9003074085041038983332) (lf 900803497418096664)) (node (node (lf 6375858207) (lf 8412697187890150195264) (lf 6375858207) (lf 6375858207)) (node (lf 57729796874311) (lf 792714907404632072) (lf 57729796874311) (lf 57729796874311)) (lf 958517) (lf 1008916276754251848))) (node (node (node (lf 13221798021) (lf 1026904284635775000) (lf 13221798021) (lf 13221798021)) (node (lf 102815948431523) (lf 136354072559706) (lf 102815948431523) (lf 102815948431523)) (node (lf 6510223433) (lf 792724803948953622) (lf 6510223433) (lf 6510223433)) (lf 3195163)) (node (node (lf 1695903) (lf 123151745450024) (lf 1695903) (lf 1695903)) (node (lf 1107989974287270038) (lf 138001058529300) (lf 1107989974287270038) (lf 1107989974287270038)) (node (lf 9224362949183415074970) (lf 1044942878038360132) (lf 9224362949183415074970) (lf 9224362949183415074970)) (lf 3359067)) (node (node (lf 12416393367) (lf 123151745450036) (lf 12416393367) (lf 12416393367)) (node (lf 5570650179) (lf 138001864065092) (lf 5570650179) (lf 5570650179)) (lf 8121032777) (lf 102258474024971)) (node (node (lf 10537345169) (lf 981894675970048072) (lf 10537345169) (lf 10537345169)) (node (lf 110514274869385) (lf 828752500516749320) (lf 110514274869385) (lf 110514274869385)) (lf 1153058410180968632) (lf 119855827861590))) (node (node (node (lf 79791760605869319544422404) (lf 981870486713958428) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 95119232770189) (lf 1103463281693196296) (lf 95119232770189) (lf 95119232770189)) (node (lf 6107586627) (lf 936845489851727898) (lf 6107586627) (lf 6107586627)) (lf 3375405)) (node (node (lf 14027202705) (lf 1117018059967332392) (lf 14027202705) (lf 14027202705)) (node (lf 103916399583387) (lf 1130525562327777302) (lf 103916399583387) (lf 103916399583387)) (node (lf 1008928926708908190) (lf 8560226107782356140102) (lf 1008928926708908190) (lf 1008928926708908190)) (lf 3285391)) (node (node (lf 120407060603027) (lf 16643981364) (lf 120407060603027) (lf 120407060603027)) (node (lf 97926681115941660810297348) (lf 134704134553680) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (lf 7315693613) (lf 837764092583575563)) (node (node (lf 2885984291) (lf 1026932871938080844) (lf 2885984291) (lf 2885984291)) (node (lf 1486229663507824650) (lf 999900281473581064) (lf 1486229663507824650) (lf 1486229663507824650)) (lf 1941693) (lf 15033524320)))) (node (node (node (node (lf 1335431) (lf 94568200896536) (lf 1335431) (lf 1335431)) (node (lf 55528894341157) (lf 1026943867054456916) (lf 55528894341157) (lf 55528894341157)) (node (lf 12249124496039062568972) (lf 7010528436916257636364) (lf 12249124496039062568972) (lf 12249124496039062568972)) (lf 3383707)) (node (node (lf 81000833945388945089052676) (lf 136349911810076) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 106114751783085) (lf 1103496267042521096) (lf 106114751783085) (lf 106114751783085)) (node (lf 8120885273) (lf 1044931881714122790) (lf 8120885273) (lf 8120885273)) (lf 3506497)) (node (node (lf 83417800140907063963435012) (lf 1116987273641623596) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 12953575611) (lf 1103496268921569316) (lf 12953575611) (lf 12953575611)) (lf 57731139018789) (lf 3359103)) (node (node (lf 10537312397) (lf 900825484228100160) (lf 10537312397) (lf 10537312397)) (node (lf 127007486189767) (lf 936859781019861066) (lf 127007486189767) (lf 127007486189767)) (lf 2023635) (lf 12482723847))) (node (node (node (lf 2483200005) (lf 109961363914776) (lf 2483200005) (lf 2483200005)) (node (lf 1035923583015338118) (lf 15301640278) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 8707854109071898132620) (lf 792724803814735892) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 3326223)) (node (node (lf 1187979) (lf 126456722620456) (lf 1187979) (lf 1187979)) (node (lf 1387172460461588500) (lf 1130514566540247052) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 52232909840411) (lf 127555698294888) (lf 52232909840411) (lf 52232909840411)) (lf 3293515)) (node (node (lf 10256777031044682629126) (lf 1008908577555300404) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 12953559225) (lf 138000521838634) (lf 12953559225) (lf 12953559225)) (lf 127008828350631) (lf 1008889888475185176)) (node (node (lf 1826975) (lf 123158187999296) (lf 1826975) (lf 1826975)) (node (lf 57729259986953) (lf 7674512142180183867400) (lf 57729259986953) (lf 57729259986953)) (lf 8121147479) (lf 1008918473160097803))) (node (node (node (lf 581639) (lf 8265123213309972791320) (lf 581639) (lf 581639)) (node (lf 837764100167843978) (lf 15436873824) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 123709085573321) (lf 882802294054748182) (lf 123709085573321) (lf 123709085573321)) (lf 3440925)) (node (node (lf 1140957193) (lf 136347495596072) (lf 1140957193) (lf 1140957193)) (node (lf 12953526425) (lf 1130488178931875862) (lf 12953526425) (lf 12953526425)) (node (lf 15101305037) (lf 936859785516154954) (lf 15101305037) (lf 15101305037)) (lf 3211615)) (node (node (lf 101715094446217) (lf 123151745466420) (lf 101715094446217) (lf 101715094446217)) (node (lf 14161584323) (lf 138002266718282) (lf 14161584323) (lf 14161584323)) (lf 128108608659657) (lf 9060384808)) (node (node (lf 15100780689) (lf 8265123239698251857992) (lf 15100780689) (lf 15100780689)) (node (lf 128107132035269) (lf 7305658325498614562824) (lf 128107132035269) (lf 128107132035269)) (lf 2105595) (lf 1106006))) (node (node (node (lf 684626317392527492) (lf 900805693018800156) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 103915728511117) (lf 1130488177992351752) (lf 103915728511117) (lf 103915728511117)) (node (lf 119860928987282) (lf 7674701303260138422298) (lf 119860928987282) (lf 119860928987282)) (lf 3375413)) (node (node (lf 1812127763) (lf 94563637559340) (lf 1812127763) (lf 1812127763)) (node (lf 9224227824150620029098) (lf 138000521707546) (lf 9224227824150620029098) (lf 9224227824150620029098)) (lf 6510338129) (lf 3359091)) (node (node (lf 6862900449933387776138) (lf 109963645616186) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 125907840311491) (lf 1130511271360757822) (lf 125907840311491) (lf 125907840311491)) (lf 15906480301) (lf 94567060389932)) (node (node (lf 11208532131) (lf 8265123241897275113548) (lf 11208532131) (lf 11208532131)) (node (lf 120410416455883) (lf 7674728314962298044424) (lf 120410416455883) (lf 120410416455883)) (lf 778303) (lf 15301959780))))))
set_option maxRecDepth 524288 in
private def p23294 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x204453f4e0995be2ba40a688378bb620bc41b8df5863237a256fcae90cfe176c6fa8b03102229fc1208afb058a0b245828adf028e20bc18c88369023045440880610bca178c0d48d8b1be137d657485db1282251c4118b0306322c14163814915bd2c26103829704c12ba6581834315fd2046408811702362212408c84f023a204253cc4fd09e1185633a800f0dca1852460c5cb0bba1c0c38a87128cdb1bec33648af8b7a172a36cc7150db121ce2ec896909da258a390c2c715bd19fe2ed88b90cfe230418c832f1bea1a6a33fc7210cfe2c1419b8b028cff19fc2ec876f0ee2176c0dc81870306005408181d903ba207403f814b029229e2390c67f026a169c2cd83171c160b5a343c7070e0919fe45785db1172176447685b7055a19fc57482bb0e4208bc0ab82c7103a2c1408b831910e623040f0868711e11c862ed88b9055a16dc33f8ae905761dc42ec8adf0372060c70481db11e2237425182e311f919fe33f8ae88d0f13c4584467f8bb622e4156867f0e421a1c17783191182382e17082df11fa207425588dc9c13207408d88dc95d32ba41178b029beb1c543448df49c0f16dc15682ba9beb176c6fa88b89c0b169c2cd82dc9c070cd45814e0185de35de1968d770d0d37fe2e084eb0c0137f615682b89bf7024c2ed825f04ba009c06a8d869bf30d0c6cd8ab704ca2c3a6fbc1b91b352c262748b08845f07041174df585de0ab445746438c861c3c3114dc181da055403f4d219a4229fa6d7c05b16962d146e081b51b5d375e0728dd69bd316dc6f44df382c20cdc07681e69b1305846c44de9855a37a26f8c0e500fd37be2ec8b471aca2d126f6c1f9046d05660ac807e8c4b1c043124deb8bb22a746b28a9a826f016c09b4de98572082c1774de78e421a1a6c0cd810b95379627d8b4a9b2f121c5194003808e000a683c5a70b36365c16c46ff8e1e18b22c7c58f0bba341c37f461f8c3e18026c1c5b10c3e360a6f1cb951bb62eb26f0c04f0161377e387866e9bbb01746c64ddb889e371a6ecc6350e1a18aa6ebc091008a02c26eac5db1331362e2f285e3008a011c0d4463f888a362a30cc6b7017a186431f46138c2636d631c80bc8c1b02f431a86390c1a184c31086b31b6a01d26e9c0bd073218e46e8c7010d65373e02e805f166937360f982609b970b1c5bd4d8b812217646c54dc986aa122c1ce4dc78bb213ea6e2c02704c1370e1aa84bf07f508be049822e9b8303e407f8d9515f934c60248d309b7f025c6dec44501b536ee380864e9b73193c38086389b6f06b40d88af69b6b00141cc4db38116023457e464b8e1a192a6d8c14500fd36be245813e9b230b145a746659b2219926d6c1ad026d366e0cb8d9a9b57157c1154da98e1a19926d3c06100fd36866ce8da09b4b1c3c32b4da18bca17842ed828b051e025414c8da09b470a3c6d0c20104c1367e22684fa8d5f1c343574d9d837a176c14a83390651366e2ed85d91b33024c0c14d978bb606f419b83289b2b070c6c34d938c96364638686209b1f1c3c3214d8b884610226a3c0971a8d185e33580bd0c2e18f2117c5db0bb2362a113c227002e08ba6c6c1f90465362e08481868df3019414d81ff047d187630e86f89a3f019c1ad83a48e3f012c68f461f8e3e187c388c7110bb93626076807e9b0f176c2ec8d858126061a6b8c44f09f5082e6b886868413082410585ae9b0716f43004d818e061a0638a86808c37186c3824d7f8d3a0cb26bec0d909f135d62ee85011aea1c4a6bdc5c50b72181417085d29af308140164d778c3e1a626bac7150dd135ce341861b865e186c34e4d718e4219fa6b7c2bb1a9b17746a686828d9f1c1c36746d78dae1c8432d4d6d8e421b5a6b5c5db06020c0c15a825a9ad31c1c3414479852e096a238c47308f20dcc00786a50e1a182a233c467018e11c2101c203040235826b3c3011ac20254100829904b534fe2278d3e8a1b0d8c2864d65812e112c1b1840c8baf180c2eb4d639ab630341dd8c04860b176c18583049ac3176c1824d5f80ce16bc29f83a89abb0c3c2fc4d5b87960ed46044d5980ce0e82001c06101da056c0404001800a000c00083b509120e5c09c8d578d6a194637b86509aab0e8c29c853b0b5d354e06680d3005935462b78d4f8b6614942ee86f11a9b1c1c38b4205840608142d74d4b80ce112c1d04d49812e2a946a3c44d081935160ae81289a8703b40dd815503cd350626f843e9a7f06fc2794d3d8c0a175a69dc5c30ba934e607681bb02aa07a269bc0ed00c2058403f46dd8e1a1b7269ac14f020204aa699c4df088507c606080cf03d907ae0f880c303d534c603083e5010534be2dc85d69a5b141c224846e9a57018407780829a5301841f180829a4f03cc1a182a89a4b1164357870d0d8d143604b844b0809142e286850b0bf1348e224846f018613da690ca9d097e2a9268bc5db131513d604b835d1a2d13c627a80d709e1344e2238d129a3f018407883e1010534760df8d1b8a0e112427b4d1980c203c41f080809a2f108422284049a2b111c1ed83a09a270f6c2374d118bba0cb438987150d35343e27183130bf1343627185f89a17130c684c5dd0dae341e39087109a0b16c42e585230e061bbe38a86ee9a07177433d86fb0e31340626f85f899ff1c8438f4cfd8ae6161a67dc4e708ea130a67cc57304d1) (q (ReplayFast.packedGroup 6 0x1645a18ae315e2184c3274ae38bfe2d0c14a8b3e8c9f193c6d78ae3058e2d0255bcab70c7e2d8a578c0970356176c06e80df01c62bc4130801f01b611145b18ae1158538ee01880a09c732b0c5588abd155e0ee4120860c9c6f031c1544e35897e38d42ff8b83052a2d7a71ac4bf0356176c2ff8b831c6a0ca25bac2c516e938d65ba833516bd38b631286709b9701641aa8dca9c3301646e5c3b9073136de6e58db69bdf0cd45bd482f80b2176c5848261167608044178b229b2f01643098d16956f037c55b4d1780b21acc1cc83b316ad26562ed809504c2007c2f285e10bb6025412e826101b608044ca4d0780b200341cc4af78042036a555c0e701b52656075828e905f02f412080350c72189403a41ab80d617642ed81bd037e06ac41789951b862e1a4cac1ab0bb2176c4c7882f035606f40dd85d905d6365c575482f9a0e06fc0de8615921638ca0d5c615037e341c0d580df01c6242c6f781bd1c360bac0dd8aab0b4e166c2ed8d17029620bc0ea8995092e0b5c171899a8c2b06fc0de81bb1a0e242c2ec85db0c2a38cc57b8dc385d6263a57bc5d9170e2bd6575848b146518560df81bd0356038c06f8af315ea389c25f861516cd2bd62ff8adf958a18fc5d646159a0e242c0d580df01c606fc57881bd15e60bac0dd8aab01fe06e46d980d506aa12fc562861516462ba40e78ade95e72e1c5c28abb097e3862555caf7155618fc57a4af196962acc5a484bf0c7e2d1a30ac059006a07dc30a8252835701ac6e181b91a0e242c6d981ab00b238b40dd81bd037e02f431b870f0cae19bc35d85d915e235947198af301fe05c417582ed14e22e1c5c183fb07f200341ab83590bf638941274e339c662d0a578caf1168a2e0407f82eb02e12bce5758af31c460fea716cdc30372341c4858db3035601642ec81bd037e386c6f780bd0c6e1c3c33786bb1c3e35945398e278bfe2e9a539c2eb097e1304711825104a60fdc53985fd1c4d2bde57b84bf15e5387e2ff8b9a87430eac1d04e1b8bb22e045c38d65097e2e0a6f7cdef097e2d2a6e1c06b1b86387c2ec81bd1c5a38d4575848b170612fc5194dc39c3e06e4683890b1b6606ac02c8135038e386c05e86370e1e1aec71a8dc3170538d60dc8d07121636cc0d580591c3e02f406b80c90bb238be2068e2f06ba2dfa719c5ff1695387e06a8e1f062e06ec2d3859b1a4e0b5a718c40f08b137e606180d5054d0c761268df9063938be31c87010d660d3402c8e0a9c5b06fc0de8b869c5718943654e1f9a0e387c714cd9116a5389e0fe81fb1c4b15e42c74e2385d6388600682529c3f06fc70ec5ff16cd183602c860c9c372e1c0e48aea9c3318fc5c14e1785922db270ac5ff168538164c7824f07f20fec17685fb1c2d341e0dd8d068c2f185c11a4d079c0a385457b80d50bfe341c5754e178af20d5c1ac858e9c2b169c2cd81cb03920b72589cb4112122c4a702ce0501aa04d46834e1383f20bac131824c9c230164120803500e1381609a8e049c1f0bac18e4e0b87660e62701c0d5055137e61958263054537666dd86589b370a5416a46758dca19d2587c0630286071c16a490984022422585c0630392050a354c7010d512c16100828a8d6f1a5c35b4ae18122176c139825c959f376405e4acb809e09dc1008224928f2cfc1758b529217025458449098bb60254138825e920b0cd416e48af80b2037c04e807310e71894317483785d6093240fc47509ce1312344c0f30d111c160e1869d852a0ca2344c22f0b4e166c6ce8de105b919fe06a8aca80d71c8433f806a8cdb19b4384467f845e024c2f285a70b3617840dc8d9b1b421a2416b41838b6222ba035c721045e01ac34e8ae1012617642d3859b0bb606e40c18195159e051c589870503b2075c40f82dd0cfe2c3a40fcd9d161d1c1639081b91bf62c2c411881f1bf220da34ec7210d3a089411785a70b36009c0ff8d9505b91a7604985d90bb600540dc81868d130b74584828b01e60d0c6f0467f85260a8a18dc319065901ae33f824710e616c445787050e0e1a741098721045e024c0dc8e0b1b0e366c0138e0d1bf601ac10c8331128e37e41a18b3e80d71c8404982130372366c6c380271c1a176c33f822f1c16091c43985b1115e1c0c38a868900b224143c18909042a0ab458282ef05e6242c18d824f05be380c035881e90e719fc1098721045e024c2ed81b91b0e366c0138e0b10e60864706890912762c14170890a9c1b17942f085db051e0a344a0c29104c121ce2ed8977128221cc170894706620c6434d86a10e2a1a8c344872705de16243004e0b8b4e166c16b8d9d169d2c262ed8b089c0719bc387863701791a0e34187070d3a0cc257cc7150d112b2e06182a88e431c8457f4867891a219a390c72115962be4030804701de056c03f4af994fe2be47018af90b4e166c705834305ad382e57c85a70b36382c1a182d49c170b245814e0981e60aa257ccd9d15f12bee033844706b60e8257cc721159619fc2d3859b01e6378416a8afb1c0a0904080815315f23806029812e95bf03a413d82a28e431c8458182df02ae2b7c7028aff01e6378614982a8960b0ab418c8e0095d30244074827b1bc12b7e6ce8afe8e432c0c56f8af90e4229fc408c0491a6d1a1e343869c8e43204457485db1282251c4118319028e1c8458248119c12) (ReplayFast.packedGroup 6 0x8da56fc5ff16752b161a181e6957b031c066808b081e104420a8b8d157a19ac0288b451c2602d255bc08b00b200147118075168a09044848b1a956317642d1859b072a08ca539c39512ff0374316c5d90b46166c119c54b14a9059e55d866b1685037611980dd02ce038c1f98d9d0c2d103605e8db90271059e11985d90356059c27d43f38bb234745c243358bb2347455b42518bb2093604b840c82cf08cc227816716b606ac06c85db01ba08cc2278b7302cf08cc224816716c606ac06c85db01ba08cc2248167170a0ca419a8b7882cf03740b38e290466059c226844f011601642d1859b0a962d7c316824d0179059e06e8233089a0fcc0b38b751705059e4bf8167018e03640458dcb0d620a9c38782630cde09424bfc233089a03744bf8d9d170525fe045805902d618f605e862d8c721c043598dca87e70fcc119859b089e168c53943f381ba059c06c808b00b205ac571416781ba059c1f9890b1b222d0a1f9c23302ce113422785a30b36152c1f9824d82d637520b3c0dd1b5e08cc22785a30b36152c6ea80dd0466036404581ab0bb605ac0b4862d049a059c3358b4306520cd45a04167846611340b38ab28c5b08cc2268167168d09360188415013e18b438786c90c79037611981ab0bb2093407180dd1a3a13946f148b98892113c5ca40dd8466093406f80e31562024430b8a6d05d603740d588b912fe2b0e032829301b522e6119844d11712ac62ec8d1d1585185e2ec861694db176468e8a6b958619ac5a448b9849a038c06f823300b211245d18b6315860d543358b4905d607ec38786b10732176c03688b883f7195c33786bb03f525fe1ca8ae08c2f34745b1424d8bb208cc0d58d9f049917f61e184588983025c2ec840d06ba008420485e105262bdc06d80e91a65093630b81af0466022c0d580590bb202f431b870f0cae19bc35d824d03f625fa126c2330356176427d8617011606bc02c80bd0c6e1c3c32b866f0d7607ec31c87010d660bac119844917460ee4683824d04c62d7c0fec0c701b20a9a0fdc2eb035e022c2ed84c11c460fdc12987a304a2103c2bc800903ee07f40fd82630bfa05b40c4809b0b1e29ac536804f016d29e61758dd48c7b17641dc8a7908b1185e11986170bb206ac6cf4617835e08cc04581ab00b2176405e86390e021acc30b890b168e18f4327c64f155f06ac6e3464f921611246e58b488c2f06bc119861302ce185c327497f9ae22e42327c233035617646b88b5a8c2f06bc1f9cb5f0116016405e86390e021acc0d585d91b9613ec2248b6282cf02540458059017a08cc0d585db05222424335825d04c2098c0f981671bb62e4431b870f0c1e18d4386862b0116016458d8abd006a0fca0b3c08b00b202f431b870f0c1e18d4386862b0c9e00d430b8b3715620d540b3461780b2090430b464f8c6e1c3c30786350e1a18ac0458059163a2abc1aa803102cf059c04e4613811606bc02c80bd0c721c0435981ab0bb22d1c309863d9ae22d12309c1ab0bb2372c68d8b488467184c3278233105e18f45c3482f92fe022c0d782eb105d25fe06f80e315bd20be5b385d91aca2e6c02c80bd0c721c043598669105e18dc387866f03560a4c57b8bad1c423862417c0591bda2cea119c6130c9e022c5a5897f04662e1c0d7882e92ff184c5a5864f15e20a445b3482f96ce17646b28b9b012e06ac148882f15ee0ee45d6464f8c26022c32780df16ce2b146ce8b870cd62d2c175897f0526349c5bd497f96ce037c562866b1696038c5d68b3b03f2094c33887010cd22b8402c85a30b36176c6c6899900da150c1ec897e95c3168c2cd8a738bb61b1e2a589988cd70a44570464f8c262e9c3278b870c2618f65b381ab0bb60a546f783288467022c02c85db012a2c2414c8b3b04c207cc1008b23048208cc33586e50c7a36dc05e464f8c26022c02c81af017a18dc387866f0d76193c4858a731695193e309808b035e016405e86370e1e19bc59d864f16960bac0fc82528c9f184c04581af00b202f45b380950c6e1c3c30786350e1a18ac309808b00b2176c1488ae104ba0984562826303e600c41f9ce3b013a0fcc0b3c167001d184e30985ff0d8e037c071864f15e51b1e30985ff1c52022c0d88e350c2617fc02c80bd0c6a1c3436386390e021acc14981ab15ee38fc55bcd9d1709184e71a86130bfe2ce406f80e315e60a5455b4b399c6a184c2ff80970bb20364206835d069a35940d8808b00b202f431c87010d662ce414a8d9716b52ce602c8e1b1c162dfa309ce350bfe184c06f80e315e6367455b46138c26176471a8d650362022c02c80bd0c6a18e438687010d8e38f45ad86690d66025c2ec8e39167213d4222840d069a345a71ec6130bfe022c0d8805915c702f471e8ae29c7f17646b281ab0bb638e45b9cb8106520cd45b94ae38356176c5998ae3065138f631c87010cd201646f64af7812e176457b4b3980b237b459c4af7888a03dc57b840c9c7301641dc80970bb213b4274839708b20d34207840a8c2717fc3098daf92162d0c327cd9d1b21184e2ff86130c9e0a641488b528c9f184c71a8af10c9d2b8e19a8b308c9f176404b85db04c200ac205840f081a1114100825d04c6166c6b285a30a9606c40458059017a18d4386862b1c7638e40578dd502d22272309c5ff0bb238d46b281b10116))) (q (ReplayFast.packedGroup 6 0x3840d5cacf014105ae2d1859b0bb606ac390838d1bb6152c316816b133106ae2d3859b05ba06ac39082ed06ad0cd619a8d4286af00242ec85a30b36176c54982eb131e34846ed86c6866b362c6e042ed82aa018c0a180151b8106ae6d981ab0bb238546f241ab80122a1c0aa8b47164e017403185d905da02f47198d1d03562d22176c009150e0554593805d01de2d0c03186390e021acc2ff865706aa0e641d58081002a050a119c15100fd06ae0708ab3008a37c2035c6f70c8d0026004806a81bb1abc310406d812637140c3400d80b2023c31e40098bb2037400480e3001a06ac5b18d9107f22cac5ad88ed00da091417689e083573674006c00901c60d5c06e85d911da022c06e80090466038c0d584c105260194209831d01be0cd457b8b8307421af438086b307e60d545c3805900da0032260c0dd0bb208cc599862d11da037400480df01c60cd42ec806d048a27841ec8b88846708cc12580dd0012037c07183350bb217fc68e84c08b1f1bf427dc6a30d420cc21acc15705b908ce00480e304660d5e30b83568467002406f80e314da059c30a800901be038c53681ab01ba08cc1ac8e1f00ce26321acc5d90b46166c1ca854b0fce2632119c0dd0012037c0718233066b17642ed8b63170a370c53542ed87b22daa037c40f08d5002619a800901ba06ac2ec85db16c629bc1ac8d9116560fe45ad844709f62cfc4c788ed05da09141208b6b169e0f644f0806f10c60b8c4b48a57057216f46c044fb853226521fccd9115610cd619a800906b236445ad808b0356016459583f9017a06c46ed8b6687f318dc38786bb0bb235945af80dd01160fec1fc88ed06a209142298b5716d60f544f0435980120cd45a98b5b06b22abc70e43598012113c70e43579c3a2d4a19ac00901ba29cc4858d910bb2176c4a3898e801b12141cb400986ae00240d78d9d066a0e32004cd9d00120d5c00682931216019406e81ab06b2104c2ff85fa88272e1407b8ab701b50d6645c831d0bfe130218ecb85088e2e02004cd9d06ae003414980dd011606ac02c8009017a18dc38786bb063a17fc2c7431d970a2bdc18e4357835617641ac83571b3a13ec1c643579b3a0d6400681ab08260d5c2fd8b871bb62e022fdc90b01ba06ac2ec84fb098317642ed8dc316950d5e0458059001a104c05e86370e1e1aec48580dd0bb2176c2ff8a7116862e046b283571705104e1ac800d01ba022c0d580590bb2104c05e86370e1e1aec2c78b87074213dc2608b828b1f18dc38786bb001a242c0d585d909f603740458b4b105e0e845d3441386b2037404580590bb202f431b870f0d7617fc1d08b83012e38ba1accd9d0c9e0d640d7838d089e2e021acc64f001a242c06e808b00b217642ed80bd0c6e1c3c35d866f14e22d0c5c08d65089e2e0c5c3835787f6263c1fc835706b20bb42fd84130b1d19be006890b0c9e03742ec85db0bfe370c32bcb4b089e2d12327c00d001206bc0d68e1715d5002606e808b00b202f44bf86370e1e1aec0048b87089a0c761d08b82801300340458059017a18ec37b86930c6e1c3c337865712fe031c14980dd0c9e0bac0b880090639193e4858b4b089a18e438086b31216193c5a3497f801a03742ff8e170bb22bd21c6c1af03622e1a006cd9d001a0e345c281ab0bb225fc68d8b8692ff00341c68b8501ee29c459980dd011606ac02c85d90bb606c44bf80bd0c6e1c3c33786bb15622e040338d6517062adc06d8291168607e47024ab78bb21faa4bfc00d071a2e1406e82338bb2168c2cd844704650e361c68aaf01ba17642d1859b089e08ca1c6c00d071a03742ec85db12fe370c03381ab131b17fc5d68b4b01ee1832334c40f08d90e36006838d1c3e111c2ff8bac871b168c2cd83950a962b7c0d7808b00b202f431c87010cd2036406680dd0bb2176c4c682eb0bfe2d2c6e68236801b0e3400681ab0bb213ec06e808b089e11345c08b8306aa372c1fd86358d62184e38786ba871b00340d585d9071a13ea306c0950522036a204c09708110e360d7800d01ba022c02c844f089a02f431b870f0d760e3459a8b3707430d541fd438d811606bc02c80bd0c6e1c3c35d866f089a113c06e838d07722e4455e83f8871b022c0d78059017a18dc38786bb0cde18d438686210b36168c227854b089a03741c68b91157a2adc1fa438d81ba17642ed838d05d626321c6c08b035e016405e86390e021acc30989090c1a372c1208b1c801b114406e808b00b21764539800d15762e1c5998b810362019c6b28b83017a18d431b870d0e1e188432b86bb07f60d341d0838c957729cc70f8adf011606bc02c80bd079a17646b286370e1e1aec06e808b15c618dc38786570c6a1c3431081af01ba022c0d58059000a002c039807502e205bc0a2824105d6062458980f31589003653980dd011601642ec80cd01b22b845c38a71170206c46b28b83017a18d431b870d0e1e18ac32b866f0d760fec002800b001a0d5c1ac817115762d0c176824f07f217ec7124abb8bb619ac12e8abb04c61054050438d8bb235945c180dd011601642f185e1069a0014005835100ea05bc5bf8245048206245c48b1507aa14b402b8ae9087e0e32570ca7301ba022c02c85d9035e02f431b870f0d76387c6b28ae115c70fec7134ae180b2022c0d780bd15be18e43808669001a) (q (ReplayFast.packedGroup 6 0x113c6ac4a858832027a541c4471ab129fe6d48ddc94fb0f546ac4a758a5a22ba16dc0e705b529ce36d84c294e336ec4a34a6f9bce1c42536c35b1ab129ae2408120933304e46ec816e932b18846d48234931b01246d3497f869e0e62144c43301690a1614485f7050925a62b786b8915f0d6c1ea838e8507013c0738283034a02c241bc02702611c7632589468e370d6c1c7436186c20d7c2d7471581da11de0ad80471b4d0b6e237861508d50b4e16985a105b506ae04481aa88e311dc238471380ce3552387c08d106d17f607185fc8e1b022445747078a9a358a380c5db1acd104e03384128df7022471d46f780a60892379c3cd1ab51bc62ec8d4880eb016403a407180b201c203bc05900ed01ce02c807280f3016403c416d811605b2050c0890141028e04480a2849f0234127416f811605ba0b8c08b02e10e6602f8398813b022404e43f7811e0fda1cbc05f072d0e7602f839c8737017c1cd423780ba08da11ac05d046904fe02d813e8273016c09c413b80b604ea09ec05b02790fd604783f4813f022404f42bd8b6e0af215dc5b705750afe2db82be890716d424142b98b6e0ae2129c08d04a50fee04783fa8b9716c42e545258b661492291c5b30a4508ce03182328ddb1c1c37846b98e2a1c4a33cc7150cf1197638a865c801f1c0400746458e021912305c70d0c151a8e38686b88d431a8c350468f8d461a3a342c6a30d0919f6351867c8cc71a8c33146eb8dda1baa36dc6ed0db51b4637686d08d8b1bb436246618dda1982361c6fb0d851b9e37d86f28d2f1a5c37346cd8d2e1b32356c6970d591b8e37b86e28dab1bdc36a460f8e1e183a353c70f0d4d177638e85dc8e331c6c2ee47138e26177238bc7190bb9184638b85dc801f1844007460f8c1e003a305c60b001d251e07f805b1b59250607280451b4d24262db8dfc917301846e0482f837a37ca23cc09508f1175e2dc85d68fcf16e469d479f8b7234f2390c0671a291bf60788d128dcb03d46964405812e101205bc091016d02d604880b48a6316ec2984407812e101a205c097081508fe032823e84c30254130425b812a096a12fc09504bd0c062ed83008b9f16e42e744d38bb2134a26ac5d909a9135e2ec84d689a3176426843a380ce0e8a040c0610101021603080848167024405940b1812202c20a1c063028514be2dd852e8a6f16ec29b45338b7614ca29ac5bb0a69020e03080828ba316e42e845d58b7217522e9c5b90ba50c1e2ed83068607176c18142ff8bb60bfa0c0c093030105fe049817e830b024c0c243a580ce0e921d3c067074d1b1e1f8833483f702540fd46bb801237aa359c3631a951a560248d2a8d2703c4698469180122a92344c009154119ee0048a9c8ce7002454d466f80122a5a335c009150d195e0048a848cab0024541464f801229f2323c00914e918f60048a7e8c770024549463980122aa231bc57b0bf118b603180451b81185e37d867a8c2b10cc28545fb8afe0a1a2efc57f0871164e02280e500c236c21d4c19f009a04ca1d0c06707510e360df84f8866b367403f4233808e08ca117c70d0ca9061e2d3859b05ad01fe03f81870b4e166c11782d6830f0cd403f80930bb2176c0dc8187003a00546c48166866b01fc11785a70b360b5c1a1868886570a3407482a883f7176c4a0415980122a3a03fc07f071a2bfa03fc1fb02b22d4c0048a9301da242c03285e50bc20e842fd828d008a01fc0b08b6c83f7056403285a70b36185c0fd832b066a0b5a195c0ed0bc6164c2cd85df02c2021403f8d8b03d6079c17381bf0b9e0f9428741fb8c2a0564485838d035e36cc1958e0f0d2a1a4c34886e50dee1c3c35f867316be388c0fd83fa8c2f0e340b3461582b2242c59f838d82b2242c03285e50b4e166c2f080f3071a0e842fd828d008a370403f816105ad17ee0798293054d0e360798293071a0aa21d0c81107410fe60dd80da87e700ac1c843a180ca169c2cd80491b820b5a1c6c00906862a3a114c1ff045505ae0ff822882b305ac0ac8afe82d705640b58b5286af012c68c431d80c20124041416b82b22d7c0ac816b063a2d3a0b5c15902d50c7604a80090bb62a2c076816110220c7400b80451c1a097a18ec0091b4e2a2a12ec0950bca17842ed8da304b905ae2ec85db16562cfc4a3879f131e07ec38786671bd902f631d80bc82cf002454541598b36169c16e81bb0b4e166c16e8167001229fc2ed816b012a0a4413081591605059e2ed816b012a0a44130801f00120d5c54980ef01b6059c1ca85fb063a160c5c4416782d6092c1ab816712122c5401d8b3300ba2e0c04585db012a0a4413081f317020d541c68aeb01fe06b4007860f0e1e18dc35880bd1b9203841f98b86871b00241d08a9286af022c2ed816b012a0a44130801f04ba098c33589090b4e166c0d7838d07f20d5c1d082dc8bf703bc00f801708270f74041435780120d5c54e43f981ee111c06d43a182d602542ed8291074209821abc009150a01741ab415981de05621c6c1af0116169c2cd82dd0b36373c2ed816b012a0a44130801f04ba098c33589090b4e104c2fd83f901de0e322fdc0f70983112406d44138bb605ac04a829104c2104c1d0c0ef0741104e00485ff15490fe6004835715390e862d3859b071b0b540acc01f002e05621abc00915422a0c53a803b082a) (ReplayFast.packedGroup 6 0x4426f838a9c2f019c0308bf3076a2fd2551cbb3195e141c5514c0b80ce01845f783bb17cd30060308e1102cd2fb601080110b760e3a551c3ab01a2019c0308bf7180e0ed41d78c0b18023854551860715622fb270ac02100222f3e216838a954701840338c07075e30041da8c0b179e1a4455183ab01a6033c060815d0e7a12cc3f182e103ce0684709c5f9085f10bc2354e1181a6018401082510d8f1b1c33d4e05804200441c7857b071533de1208c92995f381417c87f9094e1f2a631c06700ca318c6574c53879a0f4467b4bb39766019c0308bbd18a6383e1e68c5098a7019c5d98c530a0e2f061d58dc897670ef45d94bbf876a2efa5d9c0611782018c5d98e05076a12245df85070fb138362e3854a9c0b13f470245498a5a2c722a2c5490b3a1512702c2f91c09382e2968dcc8e5709043954e05895a12543f14df18afe02bc2214d8b86aa0fd25d3c1ad174d30d634082b88a4b087c2bb8524963735cc7034a93806e01cc1bac3750fdb1a9c31147cd9636027a3c7c5c505c2362a3b4c57d0bf10be63b48d7b186a1144033806105f231bc3c783ed0f9a15346f842f98b8a0344067806500c60b8c16982d903e20ca417c8a928f1f1cc43c784990f191f36228806700c20fb42b187ed0f9a12343ed4df1843a1144033806107d20db46a84def8d360cc2581c34f160532f603380651939318e033806500c20ed41e68bde8f6b1ed43db848f0fb11ed624684a10f691da63b4875f091a1d9261acdef18c52f0e5e28149176d2ed6032806300c22ed45e1814d18692ed60328061029605245da4c6f98de32f43ec84af0f6932f624c849d0f6d31be39f8737092a1cf2631c0631be231bc65e8c629c071a9c1b94c6380c603445588c62997b0b8465e4df19be22f3c65e814b1c060b9439f848d0e75380e0338df1091233d403380d11bfb2ac46654bcf80ce018c0308bcf0912301a6f8ccbd05c232f46f88df3819e03040a281ee9be30b8c39e4cbd9bde338c2e280d10ba618145588cbc9bdf034c06784f89bdb0074008812e862307bc18881e89bd71a843934d9f81a203041544d9d9b3a367a6f2c4dd0bf1378e1208c889bb715f429b4dd580ce019428885469b9f019c65c4dcd8022007c1154dc981a603042374d4b8be6352a6e3c2af1b8b0c2c1804dc3869e0ebc1cb4dc183ea08d26dcc41107ea0dcc35486bc9b6f109c1ae84049b6703f40c5816e9b6302c405a8d0d861a34326d7c36b0b5d36b60a781429b4703940414b7386122dca6cfc7290e7604743984d9d8dae1d2408d874a8daf046408b8788831f1b5c0c74d5d8c0e35726cbc1bd171936262888d88898713a42614d93862615fc057828a870b0df41c2802c9acf16dc6b34d8d8b86362e30285d09b13157c2974d81812e024c26e84d49aef138c21f4d718122025414582850afa35226b7c115035130961328c249acf35344844d638e061a044844d5b8ab2172a6aac5530a4501c601880709a972c241464d498026008c1154d3d8a9e148a69dc46f087d34c61568d6e9a5b13a426246fb806201cc43986fa9a57032c05f82a69a530a5c103823e9a43364c09b4d1b8526345268cc0510169345e106820f0b5d34560ff823e9a272d9c18980b29a0f13e462ec0c308d92eb631a83fa955f0d6c5574ba781fe10325d1c0f3037a036a5cdc291054d2636076898c8e132e3406d80931ac1187630e8708972b00c420a809e972312fc1fa416d835a03fc0b64a6b808229aa5c6c0950532036a321c3c7090201cc3218120971310cc2364b878a06069c0f64b85821e36125c1c60f0c45103602d840c970303ec0c581ad02da376409c4b7f80ae00b25bdc5c70b5d02de29a857b0afa02da5bac0d9018e08fc00b808295270ca417d8a92855703a405a42a5855603141524b73863e2db615782fe915722ac458855312e522ae2ac854f115504ce30285f8825b04cc00a812c85e30c646bb82f0872703ac2364389871200641c94b6b8e2e18742c34b6781d602d25b1c35d07152d7e18c82f096b705e40d44b578c0e143a5a9c5a90a6214bc02b835f07151a2e3458d691c0d2d3e18b8300969713745a4c17909a52d1e28a802c968b0a641944b438d4e1b225a0c4550ae2107259fc5150a2600b259dc30b0bf1064608e819085e71c441568de705e52ce615682f2966f022c044818e966b11cc2634aab81222aaa599c01504492cae26d84d6964f01440594b23881209341ae8d32963b014c1154b1b8dfe1ac258ac1b7036a3172589ccc30366318a260c1bf01ea1302584c5bb04552c0e01b83b3073203740394aff877a0f1c6624af7808a02ca57ac1c1021205fa579c57f08812bc63cf85d703d92bae0778ae3809634a2570c1b3026d2b7e08181b9032a05fa050c0e1007a10640504acf806a01d2279c4bd09e52b1622484f886cf380c0f3436586ce0d942d74289834e0a241a0c349068217e2144c1a50a160aa415580d9015e11b2140c28105112af614a80f306720a8a55dc1bb02852ade0fa89951c212ac607b82a8955f0f541d14aa980c6071c06d48378a0e07ba37bc053106e1bda552c33d0bf12a8601883c308322a760398a9b90e6027a549c329061a2a4a1fcc06307f12a5e13f82da95270abc6b043238646036a547c34f072d0b460a180291ab10b3616882cd0b5d2a2e22783a0950f)))) (q (q (ReplayFast.packedGroup 6 0x22404688ca8f031c5c361841c8ef716dc2b68089011a1e042be857b11961dea3c0c7d90b6e15b4044808d0f8215fc3c088cb9a0609aa3ecc7d90f0615fc3e247d98ada0234044821f04da19f42db85dc8f970abc16a47b5843a35523bfc48102451d36013801504551cfe2d682d88e571884039423783f208da383c053026115462b9891c8a9315442a446ff8aa2155c53246f38b8e14442a0461d8c3a1c1a339c0ef0551199e6b082710e01193e30e86f3181918761de8c528b9b15244f68559119515262ad855711ed14662a8854f13e103960728af6835703840d544798b5e0d8428c802c885f0d4420883f4885b081c23c4347852608fa0b8cdd902e10d161e08419007a03841a783451b861ac46e886a70d960dcc2528458868b0f0420c803d01c2124c24c83731686116219fc4930932127c511433d80960f8c04042f783d235740f3425384a61f2c24b87c884a7128c24887d882db1cfc246873c828f051c0b683bd00c6018432783ab076a0ebc5e68bc904a62f1217ac66704690b6e26681808343089429a416d828e0ef40a383b500c2068470d816c834306840a4814709121cf45e081db0e9a12243c6811d0f9105b60d0816d0292051c0318061077a2f1a0b6cc630756034c060846f02da051c0d0811500c60184283816317ee121439e4253885e2fb406980d101822ac4235846f054e10b46ae4199836a122c09c416d877a051e0b681a100c6019c1298c67028e018408a83ab1766058c6e485070332336a129c16d03420eac03382f505ee05341e683d11992333403380610ce60b6c61380df00ce019464e8e0b04a62adc646431588420e2a16dcbed01a6030400882db0862344a17bc16d05ea019c57f42f58686367a141c1a50bf109fe1e48b8a84f315bc2ee425380ce32f41208c8c8333121c39e416d80ce01840d08bf302da06620f8c08d03f2183a0ccc06100ce018c5e583ab019e0304010801102921f242508481094e2ff41c5819903e2137c0f681e905ca1fe20f8ce0500c2019c54c867304a617e41a381f10c061f8a129c06100ce018c5e580fb00ca2f7c067801d067e0bd409c864d1bbe09e45e9817f05d20bdc5f081f904a509e6030806700c62f2c07d81390c9a1bfc01080110716103c0608279176202c413f8be684f300e45c0818b01460ba4131831483331f24033806109022ff41d5802100220e2c2718e0500ce018454c8673068a2f9a0b6c1a100c2019c0318bcb01f62fcc54c86730756033c0608021003a00442a485cd180a0524243848f0782301c5fe85090c3a17dc0b68bfb15c219346c7819904f22f4c19e817f099a0c2c6d88d41071509e6030806700c62f2c07d806517be2b843268d8f0332377c06080110d2e2ec414180b104f22f641318be103ea1c3a34bc039031604820ccc06100ce018c5e580fb031206940908039176105b619f806100ce0344067819917a60ca42fb806100ce018c5e580fb153219cc060801105d20c2c6d88bb10072062c0b681210cb3191432c4199819e00740cc42f580c2019c0318bcb019e00740d981ad17f62f4c0ccc19905ea05fa30ece1900ce018454c86731c0a17e22e6c54900c2019c0318bcb0a0e121c603454980c2019c0318bcb090e125424d82f90ff11416288852e88d313bc34b8652868b367c1a28aa4867b033c00e8d85061a06020d1c685057d06861d58021002206840d1833d179e019c030846917e60f1c6694469877a0ebc5f8433d83420eac0108011067a137c270838b003a0044098806700c211a45de83c7189d11a61de83af17750cf60d181a10756034c060846909c631bc19e82e503e10cf61d587b519de1f220d1c1a118c61cac19e80cf0182068c0ae81e8867b007400884e11a890686282833d0342318c39585490c3a2a8c27283ab090a17340ae8c6e8c3b019c030870709ca018c6028bcb181213fc24387d90b9b143c2e6815d0fc612cc39e454980ce0ef470e41a18c3a0ef419e806700c63184282833d0c3a1dfc1d580d30182019c6228aff03420f442438ccd0a9211aa3bfc61d067a0ef46e7461d867a01845f18505177e0cf4605806700c22f9c06083ab01a611ac0d08061090a0ebc5f2854988a2018400f8bed085e1524218828f0efe18740b385f88c3b15342e687e319fa18740c14bbf867a01845db433d8756034c06880c100ce0184708833d0e562efc5de8a77075e2eec558842f188e11ba5dfc33d077a2efa623cd5d054d2efe39580d100ce311c1a18ab08e57019c39583bd1c1d1cae0338061177e2ef219ec72b18da318c19e8d9e98db17cc2fb8e1101a20d04558472b9c220eac06980c100ce01843958c63192e2fcc54683af17e231b42374c9798c638441d580d30182019c23783bd16e20f1c6698c6d885e142a631c0671c2e2ece1de83cd19b12a8e0338061077a1c1c1da8c0c8e5705746f6450595460ef45d98aa300ce018c00f850518a6318c1e383cd19da336463685490296325c0ae872a8a0b32bc5d98aa30a0e1412217c0d3018210ba677c49b091e1f4a282c50500120eac06980c100ce336c5cc83c7079a33bc67a8e150342384a282c0d100ce181c1de8e1f0a0a37f270fc0671b3e38761e68cc895472a8c70b8e1d00c2019c0688d2717cd387670b83b500c2386e0688d2717d506860ae801d002206840944e198042) (q (ReplayFast.packedGroup 6 0x16dc1f88133122a064c4988899083e2812099c41d04b60db42bd842507021b145e985b70bb615444e984570e321bac2568a2d026616dc68885ff0a011b162db8a21126222642b986d0883b096c1ae84830af60e046d7841d0d8a15442b984a112211b166b283810d8a0e042db83f10e2235b426184a113c11fa62db87818d7237ba362c9d3095a38d220ec25b06ba120c2db841c8907102c26e820d0fa11076498857314420c341b683f10af610942138daf149611cc30887110d9e35b459a848284b7096c2db83f1083a1b140c9c781094624542db87190cc234c43f4811d091a064c492809b13f91fa644f8bfb11391e0648a891d13f2221422a809b0f011b1620e86c50aa215cc4f646c5883a389c362857b1b3e14142468a428d8b15ec5168505145504ce09989ac883b096c2db83f1144224c444c85730e321b146828d31140a026c20e845108a627943f48a610ac60f9a682c57b189e29842828a5e97db1c446b68bec84b7096c604c4dd0fa208342bd8dae84b738cc12d8ded122a35941f885b71c6a30245fd8d049c6b28b45fd8a2a9bdb38cc18685bb0bb615ec27185f91bda38d43028e398ae624ea71ac6090a0a15cc49c4e1f86020bfc0b98175085a387a6f6c3f11c6a18146f68a2c9c6b0fc430485051a0b16dc3888d6d1456130c52a425b9c66341471a840908160364015825b16e538d671384a30aa1389e2db857b1782389c2518c47145534167198d651c6a138c20489151a0938d61868e330b9235942dd85db0c1217e42b6857b081234162228d049c6716dc1f88a4b126215cc53944798bb600b415a84789c5f24d44988a5b043e153c714c5bd1869389e2a685570a5e14444f74a7394e628ea710c35d081524562b88573122929ce23a871909da29ca49ac5730ade24d2682c7e91c4130d60c18d050e06162c61a4e259bfe28ca711c5b70cc61772710c497095a276a70fc2dd0f960b8c0a14e1d843e08744534e1b89da13a451e4e19885a0bfa70bcd6106020a6412d4e15843e228a709c49714212d3e0b28b4e9c2316e42ed82af0b8a16ba5f0cbe104b5383e2db86b88c37186c2e54e0b843a2c42183c2af060d38162da86b8980f16d44968c07126128062da8a05180e28026fec5b514a2301c52d4be18a2a2f826f8ca570946292a6f6c5b509463022686c5db1a19377e07380b09bb317fc6884dcf8b2216542a04dc9855e2dcc18f85c505c210b416a4b478a6e14c41c38b46914308744504db9995e287a6d8c4eb0c3d36be18684db1a960ffc0bc87d109a616a42d68701060214d414c838704b6029400f8d969b5b16ac3804da38b8e0b62637c491094e2762052c0a518de06a26cfcbbf14c127b624689248fd316dc35c8703030615341f347d189ba0c343e8479186d236ba0d1c1a30bb904ce184813284bf12442518a36841b1fa44f68791085a097c18681790806354c26981a9041a167c09786f102ba0b626ccc309055e0c7c18047e9804e00a43f4441f81361c64362841e9aab013c0594d4d8922257a368c11d05771c646a682bb0da216342414d4b88fa05f42694d45891a28fa6a0cb87090534c61b1844b080d344e1b481111aa6093259dc5db16753426222846e9a0f1704276861e99fb0934222844299f700a41264cf5861e04ca677c5b10b6625ca3d3c1470f4d1ee60a387b88fbf13ac3ef4cdb804e00a413080d90499314e06a80d718a5334e0e18328999300a400c812e98db0e04485446388c6036a010c02118d932f62dc86030bf132be24b8a0e993b0b9c5884c97839a036a637c1d7025d2cd659a811502ca06a2636c0d30499319e1b5824c98c716dc698420f841e08042984c5384c200ac1264c4f892228ea623c3811b1130960e081090301302e07a846e9813301c52b4bfb8aba14445fd45058aba1412603cd0909852fee2e1854097ef35a415f4ba3894a2e8a5f6ccfb1421193e24b84ad1395130e23984c28c3b18743274be9803208aa5f2c01f01a20982099c5b902652ce606a81ee84172ce4105890897c3080429a4bdf8a96150c2b08d5897b3015c2214bd3894212344ed4bcf8706110a5e6cdff12c52f2e1c382230a692f261c3844297831ae43818182977f12345224bbd894612343f14bbb85220aa2103c207052e09825d9c10302612ec625084a3091a27725d1c4a1091a20ea5c5c497108d2e260dc81ec970f163415d4b818ade299a5a4c4a3091a25925a1c4a10946254258ac56f12e11dfe020877e962717bc6a54b0786a236e257fcc2519152bf62248d06801b038c00647b58ade1ed234bc0fd0d2d07c602e81f095ef03ac5c44a8581c22a12570c1bf170d2ade14a8ba2954b2c545894aa181c22a82386c0310e192a8e2eb84f08fb313743ec42db838a0b6a485c4e31be11bc60dd8dac850303ac140441381de104a004c0090de11dee04585d9011e2c1c6b2808d15fa242c2d1859b0ef506162ec85db030a00a46cc80d7049a070c03f49f1808a368a3c8c79113da02d212fc409080e00ac1b48b4904bd27b600b80190fd3096c06c84068fb305e426a47d182f2134c2d68d608f83022c0468b388f230314063825b0056101a3c1cc8f04822fa23bdc54b10051b0e3c8877b0b6e15b404780890f061f6438b86c3083e0dc43e847838b6e15b43e087828fc3023c3f08cfb0fd11f662be87fc8f83) (ReplayFast.packedGroup 6 0x137426a8193026625d2106c26d09ba05e40d0830d0906167c2d6847b17c2385c6b0830108c6005c00f842d053202d41c8820d188e130427c82e3089e0b640a883e8841b13740bc820d09a9120e26e8179061a2d2c26b8c4714e5118e26e817908c509b60d0893504da0c340bc858f0b5a0c0418b88ff0b6e068424185251245120e47f89bf0b1e1f6418681790b5a0c046b082990496385c00f84dd13da11f40528be10b6e120c5c6845b07fe10fc04c88ca890705e4186858f0b5a2f8424147d98b3e17a437ac2e30ba514962e08db084db068449a830d02f2163c2d683011ac20a644df859f09ba27b423e80a50496385c00f8be111fe297c5c6845b05c60ffc2ea85d30fb215342b085e917be10fc1b680991272087c292826d0cfa1bd252fc179061a163c2d68be111fe120e26e84830266135247fc1a112e20c340bc84dd137e27b40d082af0b8a0b8c5f08e171ac20c042e9801f004e092c14c8327162a17a4052845b01b60ffc21f809914be23fc246890094bf16cc46549ed824e02ac0d449bf8986163e0bc830d16562d2c1ff8c4709f1161e2c7858692a30ffc26a4463861a2f4c70b445b88b6118a48ac0ed010911fe2ed8e171ac2009c23f48ed86ca0e8223fc02b08fe345a0d0c8ed03422562172c2e51396126441c48ed834223b44b645478a8e2764249883c91db068424689628e0312bc4ea46eb9b1e1ac22a8cd6d0989151e24784a910a90b9624a84af108d08ee172879e834306846e4823a898705e426e830d0dd508ee5d8823b02f20c340d084dd1812139417c84c312a20abc2e28e111c2e1c0423e80170bd223b405a815d0ba111e61c2852e88e70b8c2ea423b976208ec0d085510342170c288830d0b76176c1578e1108f211cc0ba8915137e17a42e882bd08fe0b141b28546922b144470885c316a617a42e747df858a0bfa23cc30d055e2f84288857b168614bc1bf84788aa316dc1868551122a11cc38c816514bd154618682af17c215ec5a18551070214bc4f687df05f1154618682af0af61c040b285c51a0a154425084a50baa0b8c41f4d058e32297e36d8a5f145533f653984d697a7005c01388ec976306842ae823b1456158c5e94a5f97922952375c5ad08fa385c00b88ec88e70abc2e28e1700561baa11dc30d08e625440d08a5f0b860abc11d8e168987138c2bd830d09860e041c38737176111ce0d08dc908e526fe282837d08fd11ce510817902ca16dc5258931137e11cc2b987190db63764262423b94be157411d8542977f256c5a4896e8343068467e8bbf145933f60d08a60923b113420341a1923a068460484e519fa0c5c48a8d8299fb0c340bc8c47060602546be8d6a981305e426e8c0909a9247648e8977123a31be63784a312b131be6a68956923b247450acd9f1459162649d82af06020c5c30085890572086447e491d923a28542518c6e99f317a429b4c6f942a125c5054a15942a1244517491d834224742518c4e934f1444299491d9442247418682af0b6e16f427487190c3e1b6c18b830102ca207c508491d93f215e448e40b58352039c05a49a1802e00ac1c5436f93420dbc4d3470192a21c042984b7b8b7614445bd4bc988e634b24f6c5150a2627b25d8c30d12a215ec297853106fe080c4f649e793ce15a25c3c4e30af602ac5e44b4389c615ec00c80ab070e22724f3c4a50952279a4a8c5ab0a2a385a476c12f11d9253e4a78951170e25ba4a7c94f168612b44a6494f929e129c4ab456990d22104250885083430c340d081791762311c271857b09f2033406983ff089e2f7c595837f07020e1c2cf85a90b5a11f40168d61085a083c2a58568988f03242414bdf88920ffc21c4bb18af636bc3ec47378122025c05f80cd1a7506860d08381083d193e0a38736883f2f7c5d8864f083d11e637589ed003a11fc23c46eb804e11fc3754c0793c20bfa108c01f0422096406d44798b7611e403280670a952f7e6038c6f17bd301e5068a230936273a5f6cd590a892f8604980231c2d2f7e4f3848f1479107e509849513a906862bd81a1083e1824271857b113a02440558b7317c2034412c89ec834300ac00c851303412e1e24a8964966b25ac24b895c94e7113427c48ed861a23b40de8300940b0c04181809513c1280605f80c903dd27b618689e1005a05d470b49e1856a0adc0164911812602440d448ed8352039c0f7489d99fa110244cc0eb08dd221619689be8dd716ec2ed82b50a2a16ba368cb8709891b162ae85d4898714bc6d68536890703540e58d6a884b15ec623441f8b7615ec686441d862e0af62e282af061a387a0d1c11d0345096e2db86110e2e35a430b82bd04da02646b741338266096c20e842509060da45a58133126a0fc420f8dfd06e22802212c4e3061a10940bc87d11a960ffc26985ad0602385c14c8017003e02941938708884b0fc4099893504b610742db87111ada130c6f887e91b9226ea20fc133126a0fc460383f10b6e37f4388821f1ada353c261855311d9107649a85b7123a289c10f841f09ba1f4420e820c883f0fc45f68a1a883b138c48e830d02f21f442698a11049616b418083171bfe1c8c33c8cf884b704cc49a8e2f14c2096c241836906d6384212dc5b707e2096c5398a4a84b7297c0c9c5c309c605e43e8840107fe134c21685a917bd04ce20e825b06da))) (q (ReplayFast.packedGroup 6 0x2c761028b1c9ae703fc0b7463d830a18f26b7c3d315f535ae1aa83989ac700c40394d61811a022c6074d5f8d5a18ca6a7c049045608942be852e9a9b03b40dd81ee9a9703c41f2846f13e2119c22284409a7b14442ae85309a7703bc6f049e78212279a696c0ed03dd0fce225836307410bd61ae891c83e307c417a422d80ae0fcc1164d178b52134c26b836b1239101622684048dbf13bc0b78da50dbd2f062d88bc09a0b015c4df439388460e4a677c6030b9d32c603487258e4a32fa657c2550149325e0dc809301ea36f261ac1b902fd0a0e0d38282977b06740c04755812a02441428754953b06d424389868ff312246e147d786aa0e5a3e9c3c7082e2a723e4c10905b5190e019864286670cec19985f88c0b0d3c1d7848106e505b664b869a81a732bc3db806300c2034c0b681630f92181424c874505f330d417c460580c601840b187e30e7a174c3028df28f93018c0308163092e12c439e416d84a61edc0b684eb091a0be43e9416d8f6e1f8c3e484a505c605b2069c7b701a613ac17c8c0881a70074008812f02621edc06980cf09f232bc3e487d7177a128c3fc82e309ba019403181950e7e134a5decbbd0f6d1f5e3db87d7177b0be45de4caf8b8a094c60487e2992f2be4623481f82d2207a623c2ad05dd1f5e3db84eb09d21f5a61ac4eb0e791fe627587e28fdf019403185ab0b3a0b623dbc06500ce1fbc2a281470f6e158412987f89813094c3e9848d0ff11c260578708979715fc5e54ae181ce2b8233ec4dd0cf914562be851492e316dc67746f182021bc237ac5db12e110f62e286030de90d961b28d5e851303ac144443b887a17d421d403f807e0eec1a7851f09020dda5f0c3c3006e01ca5d3c08b174d2f7e0248d7897a71a0c70342a185420a7c06d4bcd808e02025e4c11d1c0d2ec62b88a0897470a3c146829f04c12ce6048809708812cd6156831912612cce2cf85a102252cae2d5859d05ad2c560e58328961f06f45a245158a2a08842984aff820e06a2107c20f04c12a160628b3894e706e46c24a5f82ee04940d44a5b805a05d45024a37837a030c0f74a35812602546b04a2395fe32c24dfc097137d27b656284d48cfb05dc33e49e78382050a4eec03d1509271e0138b32937f0d740164917922e25f42538984922f128c48b498781f604e24bac29904c125c601580270bb236146ca80d712a3094403f493986d2101249acb0f05b124ce70d8a3509d62932498cd730571249e14d823e924b100421c46ed89ba11f40bb86ed123a135a376c4dd0dda134c20381771aa5248e2e387010b5d247e0198072922f12b44bd4913935e0c644c3490185b223fe08685ae81870314061832891e3243c251890c8e030ac438046db80ca034436d48cb922624cc250891e8e030acc016456993ce15a43808a22914302bc6bb42f38b6e0bca0c9c19310be13b442a42e597460b92442cc9b1bc62f8a420c055025d1fce2708cbc8fb3041408385ae8f97031c06b81ee83af075c64b4725993609145f1470989c62bca376c4dd09a11b8e6b181828cf3114c33c46db80c6033c19482d28cfb11f426946798ae22daa191c45708aa271a190c3210645130e26184910956214a33bc47b080d16360ed85898b1a1244255885a8987212424f8a0a89071624261447f890611fc254849313b9163e25384b3108d1636508849f109d16262a8885b091e20fa2a8c4a90a4b124c4ed44c39422213c24e89d28907284c428849d13a911fe420848f10b911960f080a488c716fc30d425b843e2282125c5510e21083630986c88343170c30185610b9d04ce232845d01b5029612581a1041a02940998a5c841b083412581a104be32ba125c2af04b6092c498821f0aee08342de8c350aaa23c212dc96d04970c34106824b04b6125c27489250b7a16cc2bb821f0c3e184438c83171ad21b6c18082b902ca09a62c684c484b7083405284971692254a125c20d04d2092c24b84a31415092e106830d02f23584125825b092e128c48b425b843e15dc26e81790b660c3412d86110b161bb469e4269814a2cd41068269092e2402134c30d02f20c0418b85770b661ae43918bcc841b083405281a114cd08360528a61014a0af42d982690e2235b42ee86850d721c8c106830d12ee295c2748bc902ca1622106c0a5057a16cc186817908c60c0410683170d721c8c6ff892688c716b4241420d814a16cc15e85dd0cfa05e41868d61049608344bb43278cf21a6a15ec577127509a60528a2c8267287c2488a36816b12ac2488854814b04cc0d08a5b1b9204cc0528a4b1476170427682bd062e180439386a11109029605a8133147613740bc893112da087c2bb87f3061a163c2e085ad08fa130c6b0830113da092c14c8317014a09a433b8cff064e180438484e512a102f605e86e309dd10761578e190f9504ce6e4813284db087470a420d843e09a2099c1a1126a09b4099820d02ca10740d08a3f103e1b6c38c842d8b6e25c220ec1a114a109b62d9820d02ca04cc3c089bb1366207c36d8725083a37fa106c133061a16e4106425b843e096a106c2af0b8a11fa0c9c4e909d6214a099c133016b13740bc830d0906167c2d6847d1c2e35842318017085a02d417186f105b104ce10684dd02f20684186858f0b5a11ec70b8017071e26fc0998c4709f21f645ef413382f2) (q (ReplayFast.packedGroup 6 0x72e0e584f8963f15fc05248a18afe228258cc4271c4127a60818bbc8a3314644f4466587561aca127c1f9049d08d611a80350cc90826104823e95df012c6d343a787ba14f45ba83a6946b0eb44bf48ff946a23fa56cc0c71ab12ab609f8d570fad2a0e1ec8a828d3f0eb454746618cc21a7c1984a718ca61adc1cd48ff89160e6a1fcc0f307f1042e08588fe8ccb199403a4a358d6a194409e4a23811a36d21b0c36116fd28161f28084940306ec176496f81c601d24afc3d70581255e2668d6490e31a2c62348058b7608a23ffc19f0f851fde244833c8fe3015c1c847e58b721f9237dc0df0df51fae2dc82e715711f961738b6e8fab16e464e47c3809a04c23b8c0510b761dc23d1c05502611dc61ae8dec8ecf0cf43acc5b90ece1d64246849712b51d663b385b90eb2255a3b3c5bb0b721d9c4ab849114ba087447947678b7616e4246849710e11d8e46c88f7092223923adcaef15b22e6419e4759892225ba3aac5b905ce2a32396c4231a611c660288de28c33002c1cb44d589aa3254656824117f1135626a824504862f5a26acc85048e2f72239cbef08e61f0c5ea447397de091c1218bda865329c4317430781de0b06025808281930c64688401b803615643b184910ecd009638c86610319006e00d80c90fa9006e00d80cd004a0e842a6878f0b8615342398a010193006c0668025101635640d083a080b315fc687401b8ee2032c05f880b0fca032400d82a91ae1006e00d87e5017e032c151824700b2025c04880870026008c049822509aa32246478c71191a30641648355077e037c62a8399035a1862064c01b048e17143f280cb017e004c04a8023012615342f685d105c60b0406482a3044a13546388c87058a0bac64540c98b8a15342f685d105c6032405f83068583032405f82c1060f0c4c0f342c1812a024c26a82c5060e1e8a00dc7e50b8a006c2a6872d0582173c06580c90bda28d4194472d8b8a032c06485d1065217b4511401b8fca1d6c2e280cb017e024400980950046024c2a683070eb21cb42e885e90bda006c18c82a9047e1d541458bfb02d51cb6171872d0ece124c3b147558fee1d5226ac0cb017e004c01182a3044a1f0a00dc54d019a032c064801b017e025c0128013012617ac2f68603140a13e415484d5196202fc06582a90eb61fac3ac47e58a9a1e3a3e1c245048e320a262c47509891dc63ff895f0ee2153440285c519de15343f2878f019202fc3e1873709c607b239bc57b0e6d1f0e06680bf08da1fc43e1845517d51cde39b83811671288e1578a3492bf1ffc4af4961812a024c157830492bf032c05f854d05521e3c40247ff8ee2153437947f78122025451147eb8632330c3fb84e90fd51fee26c84d68fcb171405f801308e6369a3eac7e50ff612343ea4303812a024c18583028ee31dc42a987fe92a715ec5a348af8af614ba43cc28d051e2f9430645558aaa36520bec30b02fa095c603417d805a05f4502458b8b76162a410c5bb16aa22bc5ac433d867a16e4410887912a520866de8821090216ec2dc895f148223a410e85bb0b723544520495f867a128c51d48218b7616e44108a128aeb15d4714494381c62d82447cac30a85222e07d813a846b07d4120823490e328a410e88de867b250c19e81db1b7a223c240811d111621c410e8d50911f250c19e81db111e36f42dd8821941e20846d64943867a07942dd895312c2250c2b788819c0a37ba43ccb4912bd162e13d82268573162c15c48578b7616e42b548218b76234c507821d12a515a635786d2867b20846de8569095612c40a6885710f2255c44080ed010a25042dc81e1067a0b9c5be8ab907ca0f7450fcb77068a2dc24abc5bb143e235c10e895690f303b40428aad163d215e4108dbd0ad212ac258814d0b722a34173888103c228322b4c14d029216ec2dc88791b5e37842b488df12b628a410e8dd903ba2c6442b8343163e2a54540822700ae08ac01582011b260e4258fcda7131a012c58b4b198b72256c2dd8a2911be08745568a8d06862a22556c941131a2ab459283e507ba2c7c1a28b189bb316e41738ae71a9a2a326d7c5bb0b72078419e82e709022a3446f895b14522634705487990f2376219ec5b903c20b9c5be8b6f151a077c19e485796fa2dbc54681dd067920862dc885d1042215c6d7821d1b7a36b62b78e2890af16ec42b40dd81ba1f5a43cc5b90956046c08c8878910336b444784ab1102045c4a94df389fa11b26f8c6af0d49349669287d69bdb109c1c84be188622c9a3e6c0e10fae10543e6496581c62f82447c5b9111d222e2dd888b12c1223e4b285b9142604744474de38b761c6a6f0c5b9094a046c4b74dd98b72256c4288117110d3726443811b10f1222e08e888a9b7b16ec2dc8dbd11d2153c4724dbd8b7616e42ac8553148136c625588569b5f16e440c88d3095623a26d6c821101e04744234605808218125ccc489090e2e62480c5c705b9071e16a82d9038e24040a14d9f84ae0c126cac21d1c5134662be8530993f03b40f44c918b760a0c21b857d1a312fbe5f78c9f04823242532c02b0046007c00b830d180d23ee26c84e1030123d62bd853686eb00dc1a8841706ea037c03a48b191ea299447d48a791ee22c410f88a692e7086410d897291eb15642a788f494cb154c5324d838ae62daa6bcc0ff0271) (ReplayFast.packedGroup 6 0x12c6599866d16560b0c6a785a9167e044c0b288ac87cf07fc1bb8d29009208fc0628da70456051406c8927068e057c16583a709623302165c377009207fc11f80d9124e057c09a813b100a2cac1f382c3059623b42d18d4e89631934353851d07560e9c2588c510902010456d837b069a0d44207840719e512c60d9864d1b1e1a9c6dd805b188a32cc07d84810082288c535837b01c2062420780e5184d07b62078406830f07fc1bb892702be04d409d8811165505ae0f6822506260a2c0c3816a86cb07fc1bb8d29009208fc0628da7028a036406a8927068e057c09a813b05be07641128b2b0bee0c3c0f283e5074e0a2c07284f9081e04d42588aa506ca04f432986b70a2e13fc51d4517998e1fe466544b199c606d4243813d0c9a1a9c2ff8c4d19d21814675438591a2154c503437d869e2db205ac4b101690dde0ff80491b5614fa1b2c489090e332a0b5c1db0c120a0a0afc13b03fe0df41c2815f0a2e07fc0248061047e050411580cb167e353a0afc38506fa04ec0ff8be1124e05ac0af8b2a82d70e145f081ff068e319461b813b070a2f840ff8347009208ac4938b2b1a9e16a4161823f0b460b2c28e80d9100a0eac62f848100820d94630816b069e1ac43538376915b29a42de8249849222fc45b8df511592cae5958d4e97c30e1429f4b6d80be374a1c2c04911720e140ff83471022316a56dc48100820dda1c2c0490709273e23e847b005914fe09d81ff0a2f012411585111a9d0e160ff8daa86fb0e141d3837c870b01246d380c51a2a07fc5f7822a86fb01246d380c51a2a04ec0ff853f1a9d05ae63089cf18bd04ee4c683e30276006c02481ff00c2145c56d89270cda22c41be83850e02204438a82d70b0605aa599c1ff124e34a40248b6d044908a6114813695b701241f183d715b5238e24884a311c52b6e0ff86f3045505ae1f1816b1665145e1f1813b003607fc0248061045605041c2416b87561c7c5f0816b18760f5c6288489180a2b6c024880503fe018411585290a2d30160ff8049047e249c0628c4d1b4e06cc0a28a7102792f864c681ff009208ac0b583d70e3e0eac0a288110de608fc06c8c1918d23364244888b0ca61adc3eb8cde82d704ec00d81ff009201840848be08277301409d804903fe01840b5823f019603146d3822b070a05046324c1986ba0e042034c0582d6346a09dc3d7075607fc024806102d60d1c11f80cb018a03646d3814504560df41c08385080e03e4666813b0ca61adc24487d7199d04ee244813a8a2f0df404983850222248a114c48914e105ae2e383d700921bcc114854102d615fc28b839097c30e14115422997c208a25fec049045508a6024822897c31bcc1eb8d8896db0c2c5b64ab1956203645f04bfb8e0e1e8c29a4bf9809e08aa0d1c5b703452fbe2af86f297db121c57c4beb86120bfa487c4a70946243a5f2c2a519752f8607b846e8c6b362c31a87d68b4316842d5854297bf02bc2bf889c857b0af45334bd78ae21e020b6c16502d929d638f8d4a940b03b418e495b8a222d1a0b6c16d065d1a1e11e82dc83070cbc34381828da3004400e80610da120962b786e688f3145423c481380ae29d2368c13102c501c606f80708cb7063432f865b1ad235b436840f181e2281208cc8131b92046408b895a90272144409811d104907e62d581f8856716ac159847892df105437d4837837e20da376c0270dd90f3e1e7896e8cdb0b8c3364bd581be358a5d1c1551a990e4e2228392953b052454e4a5b890a370a37fc1950dfd277e0448d6081d703ac5f042b580c22f7a108c2b50421275e1868a5a924b0c3c5d146ed802a1bb22a3c4db124911fe2a3847e899f133c689498793ae13ac4ef446988d2261a57dc6b315f610fa5c6c0e7164d2cee2d885b712d519666d986590d2d2be60d68d7887472fb41d1496f806a091c4b74a0d83862e324e7c3b112fd1cfe2cf873e92db25b41de83b5075e2ffa4b6c96d078e0f04602496d99da0f345fe496389be15ec230838108712566052857f1a19208e4ac8963104612344b649778ac23632229c57108a518062e08319063637ac300483b887a050a411c83b12ee25644b1843d0926208a125c1690495212e2bf8b3a8ed316ec3b4483b92b212444b1458f8ac21f9a200c55d0f1d09be26d857b08020dfc220410f855e043c61a409b8136340c13745478a8e126c2c745478a8e127c25589ca8a8f20e4248883a85cb0b942a389cf1096127450649a181e607ba0fcc2d705b20a6c10441f183f207c2460c5b111811b9e10e86e68e2f00f41b98d5f013d1b9e2db87170bba1b9c34282b90a450bbe18c8dfe84d32be436c826905dd0e3e013802b1342254c1c74bc78d620e5a3f6c2470a3e01dc3f683768c8703f43214bbd81ae31725dcc52f0a2622725ccc10303011bfe08181b90301161e02680b28a331bfc28c445388a6161a1b5c36b08152e2e2b88bc08cdb17142ea42498ab2356c336824896ff045c5e94b7780a601240b14b758ade1552258c33f10d212ac2588a0c947b111421184088bef17a42fb834a90d30cfc4348a3c942711846994869867e1294509485d8372327a05ac0b510d22144246885c96df2dbc61c814d178d2dbe0a58149177102d65b780b510952dbe2518b8a9693167c2d682d688d715fc2354b478afa14d24ccc0ff1331))))) (q (q (q (ReplayFast.packedGroup 6 0x2302008c011139d11e6008847885670044159452b802228321c7c011071d13060088dbe86c300441b044b1802234120bec01102f911ce008892288c7004459f445b8022301a150c01105410f9e00889d683af00440eb43a7802226fa190c011064104ce008813286ef004438043658022116a17cc01113c10a16008895284fb00446cb427580221832130c011156d094e0088aaa844b004426040db8022036a016c011005905fe2bb821f0345051e08b8b1a827f154c4124129802202bc4858709192e06a2085c57f19e9034e2bf80af051903462b782f2819f0c345ad40c183e62e0a033c25709c602bc033835f06d22bca033c011061a275c01682fd15fd019600887d11696095c4e740638b8e0e82030c02704ae29ca010c0f31775007e07b8ac2803b042c0a14011802235ec010401188c6034c0108061019e0b7c0328063002200746ce401181a203041538011003b07840104011803e0044112801d0e8e04a43a482191879019627087290ea612ac3a5406380420184600806500c6019c6ae85990b220cdc16e40678042033c2b6857d03c21d4c3a785550e9101860108607180201940308011003e04fc0a3830f02fe17e42be8067074d05fe25880cf09c2094c394414781a2030403280610022007c1538225110904fe03280630b32164416c40678fde019c032806104fa13547068564819f051c09f802105be0be41bb80cf0e821d145ba8730819f04fc0a3802105be0be41bb8011003a062409486d7019e0d0c61e40cf8022008416f801d031204a460080c100ca01841b280cf016615fc6ae8a7704822b42067c021003a06241b280cf00ca018c03083e704c205fc5b982af063e09d4480852a84c30084068801f1b3209841a1828487cf00841878c0100ca018c6ae828f0b321644482436580420c3c0c480c1002217d41b2437780220624010830f180203042dd857d1aba0d9626f80b306860a3a17cc011028e008416f801d027e3004067801f04262c24115857d1aba23ec26f8d9905f20d943d284ab0f350d961b2879309561e221b2cd670ae21f1c25587ba85f31cc439d87390ae2068a0a3c02100ca018c258814704260b4c18f82f90e8a1ccc2ac86e30e610be6258818904a700440318061003a04a45b7414786ee0194010806306720b4a09fc189028e367409f414783ca008209fc0d101820a9c0328061003a004400f8225025230fc5db82411879008606882531c1211cc0688e0900c601845e280d11c1201940308bdb01a20d94067825305f2382406081e7032a0624033806117ce2f4424480ff035a01840338be70a66051c09f8aad0c9a1e0c6d2816f097a008217cc2f90a6603440318bb50b9238241f345c9829a052c1208c3287cf018c0308bc284a7007c3dc801104560f9c1b282530ac60b9a239c2f90a66052c032806318aa090462b43e7803e00441f3853300ca018406080d10546089423943e786ca094c2e482e706ca300406780c103de0f9c0f345c98a66019403080d101820aa46e6847285f317341b282f90b9233bc1b2864f0b9a15843a145c98b8a173217cc2f90f6d14ce2e481470eda14cc3b985610eb917361b282e704a517262e48365019e03042e28cef03dd172629987728a7f1714677453384a617241b282e68a57159423944f99ab613ec38544638ee61d7c248876486cb0d9412982e3100d0d961b287cf09221f721b2c7b90b8e0d942af8dd486cb094c27c82e306ca118c400876b0ab2186c2df87da88c71dbc12984f905c60d942318793043a0cb434d85178dde1a0415c87b488c7019403080d101820aa400f801104561dbc239854d06ca1dbc27c856f0aaa118c3c644f98b8e019c0328063062e24042d5854a89930c4c057857f051d0f9e189857d0fe5094e26484f90e760f9c258825289f313241f384a30f6e12c4248873c8963018c25843e787ce132403187e30e8a1b440ed8c088993018c030801d002205140978b6e8963076c36843e780ca018c39f87ef1c221b6a1d3c22b11090dde032806111090d96069837706ca1eca1bbc7ad09221eaa1b2c7a703421eba1a3c381115d0b2e2b18cf90ac6173c2ce85328493011c041423181ca375c26f85de830f061c69d83a70f1e08c20c3c161074e1f9c0658187074e05844d38229197d08c60f2841e845308a42a785cc845315242e685531199061e02583d701060d6c1eb8ad88197032c502416b836a122c47f415f8112023c60a413d8992113449c413b94e204e2065c7150195043e52e8a41091a28a2065c1ff06ee012411f80c51b4e08ac28e8145124e0d1c0af83ab021e1224065834f151e1ac435a86a70ca22b6c09e81b31885032e1bb804903fe08fc0628da70456032c2b1810f02be0d940a2834702760eac0348a690b7a07fc4938213044a32dc12481ad01fe08a2065c15f06ca07fc1bb8049047e03146d3822b0196249c09a813b042608c403480610961043e1bb81ff068e04ec087816b05960f6c662416b874e3312087c36506ee01240ff823f018a369c1158145068e057c09a806907ce251c0c383a70ac614ac0ff8d2914d216f411f80d5018a249c402821304620894124816b03b631e4456810f05fd092669482310586092417fc30b05fd0f9e1b281ff06ee012411f80c51b4e08ac065892702be04d409d8213046201a403083e70d26) (q (ReplayFast.packedGroup 6 0x1cf40ef8081121616ec0088061017e14b429487bb1b26097466d806708e618744f740bf80221c02030c0af0afa35dc02c8b8709c61ee403283ff06261f6c6a987a701a601840d4406583be0744189857d0b762c8c3b685090cfa01943ed887880b300443e581dd09c602bc18985bb017e18244ac80590b6209445a18029044704bc2aa40bf80221f2c0ee81cf0af202fa0eec8a101ea11ba05fc4e30e6e033400887cb017e09320e7c0110ac6302c3948700819b00443ed8700817f00443e5838d0cf9004605784e3062602fc00880cd044608842968709121611140ec81dd039e0a8406d8d9304aa0ccc0d4833b005204ba19dc31309c602bc05f80cd04460884008852d0e12242c22281cf0542364c0ee80db04aa0ccc0d481e1005a1e0c083876486671eac137874083f7176c6298d86819b138c05784c9062615f42dd81d9068216942cd85a30b4e07ec37a8535004e21040d44011817e02bc27183130afa14542bc828500220054492849b06760f9a05fc097017e03340f0846e8023076427185bb0afa073c4c680111b260d041a483430542166c2d18639066a17442258541100100460e781dd015e15e414281e104461454271857d04e20ccc06c846f049a00440bb859e88df2284384838108dd0cce2dd825d041e0ccc1f3478d862e05946e3416d82da045458d416d89c602bc189816d035109a6274816904d10aee2da82ba86cb15fc1b2878d0de517861b288a08a6b16ec29a85e10b5d10162668404885b16cc2164801847a29a23f7c4bd09e11fb61138b250fc71f8c453465b89d2196a3f1c7e312e6387448347e391ee25cc49b47df8b861b123eec21d16691f6e111822100591f4e2e282e68c0313ac30047d18c5e374451a47cf851a0a3c3e3c2910ce50a962f685e9054a19fc13a828c8f73024404b843e8c0f181c2dd87b8841b1864106842e8c3310442fe42fb85f62e12245c6a3085d066632586af091618640cc47bb81b238da3dcc57b1a011da62e287688f6f17b42f581a9037234b22cfc4dd0ec9071e2cf81c68f6b078405a42858a2a00b411182848f1f158c3c747b393e210ea085c5d909b6042a3d7c5630cd918de27186368edf154c43a460d913e0474516426d891a1284463421b8c1a09b410d89028df324d437c8d1505ae03540a142d38ede119a10fc823043e2292104c5c50b72082416947918f22102a0e3c5a90b5a071a2d0c5a11b4511063598afb08810cae1958491094e231a3d6c25714c91bf637e843a8157138c0558bd88f1b138c0558bce8ca7194c3c647ab99f636123d3ccc91082227233ac02b17d1093e33a824e8e8716cc4b446df847a2e2a094c3130251134648881d6870700641c142b38bb21342033c09500cd0ac615882b287930f2436f45b186261d0a11fc28d00420a3a11cc239047d155e11e85bd0b961c0c3d385570b611e9e2de823d0b961c0c24885b10ae227f22d8c5b10d7107e62d485a303f11e9611e8bc0893716ec29885a30bf10cae24d88c48643071406d42399a5208e419542dd85ba371212cc25906411e6e69487de8c37181c30d4469836a11a2193c3650885099e19382668f27237c2a98a288557013c155478d989e28823c4c48d145917d62fa88f311d2123446f478389c62f7a3b9ccd3162a134a327c64f0922128c4c4476f9a1211023b6c5d91bc91dae2b8856f140d1da630185d28c37176430d476599fa134a3afc75f07a20f141e58bfe8ebf1d7c1e383c118191d7e60183cd19e11d2e3a58bdc898f131c348475d829631623a9cce519ae1064616474f80320e923a5cca5077232a2132cc851836099464c42f78afe0bda3a4c0f508d91d1e6a28a268e8b276c4e9848d13c91d0e2ec84dd0ed11d060bb802c8e7b1184636473b8af610941c0896308c2284c1f98dd707d11ce607180728e6727c4575828e8e632034248880e8a8f15ec1bf85468e5314b448547018992008406946f392160e9c45046db81be1b6a032cd8100c90e3e011838e850b15e414240cf89ba033a376c0f5106d1b8e01486ec8af3144c2bc415f8116057a0fdc5e50bc20a3c0fd828c8dbf00d43f646db807a1f4a368c1b10dbd084601182108c8715ec5dc438f802e0e3a256c14d0c8508d6120823481cf039c6484303895a232a0bec30302f912b6478890f095a246a255c6d1092212ac41446d1904e127c4c04475803202b402a889c855709ec155424b88ea13b412546538946384a12fc25f1b710c8618483208937126c469457986fe22ba11fcd29047d155e2b889f88a9f15f46ae423d8ab208f446d849111cd08f611e854f11a6127c40b454f892212ac368423d8aae153c2a685110ca6075437981e30b8e006c2a6839f01b608f42a145578aae15e223cc57d08f108fe11f8293050d1b5e06280d908d91b462ac88188ca715642fac8e30be9193e4c08497130917362e68db1141d186e26c85f884132d24104460d84da22a22fbc6c702cd134626885f10b5d17d6469849711ad0c9616a82d9064a2aa21c1c40b070602b444e45c9850e2fe41454579918e1244462454f8a9e172204dc5790135173624f8491109917262ac88e50ab2124446c445b815a110a095c10302550c86190845a8253138c09444c7930e13a427689d885bb309416e418f831e131a2aaca730351034e18980d286570cac14345338b7e) (ReplayFast.packedGroup 6 0x32a4001803f00560d6c1ea83d7089e32b45ee801b01c6036c5d38c730206065456f8b8904b200b2000cca900060eac01f80010272188438a873917b904e6357864b072e002c09c419983323164080803b194601540a7c14f025d066665484ff0076328c00181e917ba08440cc41e9890e32a427f803f041d066624383ab007e06640f48ca507aa32b2108c487036a00fc32586dd17da13bc63984bd0dfd07a607184ff0c421b4c0f480788333038c0da800103321caa0f4c5590971032e5748c9a807732a401d8cab09fe00fc01580cb18b2121c10881b518e6065437f81b9097a07a4277815b0dc22f743128964842300ec6558ca90196316424384ff007e2fb4328862712ca2f74107c15b10a9032e015814f037608cc0f480cb17b900ee38a86f118b232a401f8bdd12ca188432586a30076251c63942078056103c20c85871835032e01f8189033e2a8460d40038196328c015800303ba32a412481df89e212f401f8bdd12ca1884351842f194e11341c64003800632aa092c24917b9000e0658ca300061bc45ee8c59078e121c4ed40cb805601540928ca503be32ac24280ca83bf0b940928ca503ba32a41da89db0912053c62c41dd88920e320e8cbb318e5073e01f84310842306c05b8ca68197276c1de80ca824b01545978b310e3604943d18d1f0a221f642e1841e824b01541ad838b0e36138c39b80550e360d6c1c58011039e271c0158125179a015438d803f03a2149c26a881c83a3015438d835b071615ec5978b310fb214c429d83a4839f015438d835b0716073c639802d08c600440e88c9b071e321401582a701aa0364148829504222abc64c8ca10fbe0bac181894f122e086445d41d186b600ac4098cad05822f741e881d10e4a0756462826d1191074615380d90745073e02a871b06b60e2c2bd80930206118c5fd80550e360d6c1c5857b09c6067457d41ab890e2a1c6554177807e259431486cd0c3205da0cdc02b07820f346518bdd00aa020a0c9c43b0bbe375a0c2c4ff1a7e32aa0bbc6b3194d059e4b2841106a2380c31141138056044a0acc03f09e2064c6554113888a11b2066c569096d032e0418bdc816f0ef403f40a795f231ca03fc0dd17a9019624489da807f01fc0328ca9014e141c655814506ae328c05b83e507b632b46528a5b0d621a9c38a898d188200fc64240a7814e1c5462040a780ca32a40a28357194600ac0a4848118b206ec69c80cb09c613740cd8c73014e329c36b84c0814f029c60d841713ea12fc2788caa8197051408a814918b234e401581bb0622029c4f381a8814f164c05340bf81ca0bdc6eb406580ca05144a08065014f029c62081450751029e0a68bdc80cb0194651814500562bbc03f4065828a00ac03283ab078602145ee406580ca01fe5ee814d18821bc43ae4065983601940248047190a310403f8cad0a3e106401e80a70d5212041bd40b7828a0162053c41901c2051431786cb13ba11640c4818b09fa2174639407f828a00ac04283dd068a3292032c1450056369a030c4190e2d0166015808480771bfc25e84cd085e329a015c0f31935007e3788c588013168c5e580110afa002468c852f0702007c57489f102cd007e2f2801f01060c1c062825d0515007e2ec85a30b3618e42fb83f11aca108435d8689076e15044f740098bc615f400f800904e214b413b8061088500262ed801f040e00442f285a70b46166c2d2840f0afa098c29a838106fe1ccc31e86550cae0174015828f0c8e1b1c01d842100121a240d881aa805709cc0b3401f8b462f2c2f285d9002215f400f828d016e17ec58c8334803f17942f185d90b46166c008857d0a5a2ce4015805905162bcc2218d65088a03dc34980db003e18f433582950a9629e431d40598a5a1764008840f04c62ba402c863f0d26347403f866f0c7a19ac33d86911b220d445c88657049e1afa02cc01115d200ac02c80cb02cd0166296801115d2169c2cd805902ce20bc31682d880b3178c2be8439014e00445748b390b462f2c0c285a70b4a0a7406d83fd0fb6059c6d3862d02b6044a015c57d0bc614b400885d901ae00ac014889d049a2ba40308438805715f42f1852d1672168c5e580110fb6016401540618d26059a02cc52d15d217640de81bf037601fc51e805903aa25040b340598b3601fc1b185a705ae176469b896d07d2131a015c0d50a5a17942f1857d0516110c3498d2702b1004600880af09c60c4c2be802b039a01645c3890b1aee1ee41bf806103521c0411087db02ea05dc1998cdb01b238246c94061805615f402c890b06fe138c3dc81250199016602c802b03b602bc271831300c201940ad81a909c61cdc00880af0afa1c0453a871f0fb605dc32140618056076c2718737002202bc189857d02ba06a438087db00c205dc0ba87830702302c55880d9041e364a032c05900ca00ac0ed84e30e6e02bc1898285024a06a4084816280cb004401581db09c61cdc02c870100c302bc27183130a5a1f6c52f878280b300ac0ed8011015e138c18985bb005215e41bf851304de1c245a384450d26016431b81cf0c1101662ed855502ba0562015c0af09c60c4c2be85bb00b201840158029003209bc379850b0bb6088a030c059015e0c4c2be85bb00c211742858da112a10186057857d1aee01645c384e30f72019422583ff01b2))) (q (ReplayFast.packedGroup 6 0x2774317864501c21204535800b00c1044e04b8001188200e401f8bd503a2103c2868405097a0404639410781120004620803f01f606d42064101800231040c580fd0c4208bc0b781b1035e32ac650844d020104161ae804b07c20c52081c4bd09e904061308c9a817b111404b8c9b04c217fc65040a78002310407e803f090a1b4425e84f51946020652d86eb14d50016015800512be001400ec35b00ca35642278cab01ae1acc6538d1f19522f740718001188200cc27e803f00562cbc59883cd00e6276c2c18629090e32b43668c590a7614e422c801d081e10540ed8b2718350196654805587aa01362c18cac807725947158618800b0004620800518b203ec6518ca90782120427e803f00762f740b1896502ee188c313862907de363c36a86cd0a9a1dfc25d8619194e0fcc2af884d102e16046ca403b8076076c026800518b2328c65483c10002310424086b31396329c2438411195627142818192809b00ec0f28ca3195200046208481165a0f7465685d7047a26bc2c287808077328c65483c100023104240803f10720f7465685d7003f08f4428400583760bb4001cca3195213f401f8bdd12ca18a43668619194e0d8c22581ed0bf9000600f8055194a0014651803b000200fc5978b31009a00a40828107020631cc032819f17ba00dc0408ca9014e0664310864b17da000a053c44707b21c4a040c19f17ba00140538ca280cb041c082802900aa32940028ca3165e2cc41d583c1078a044a026c005194600ac02683ab078e0492026c005194600ec000804d1956141c65482070e2a2f7409c87ff183501360268c73007e00ac5f686510c4e054401d803f17aa1f0c60d404d80b601946558487036a00ec37f812d02b62f7425e8131000213f40268c1b0112037c05e40658076071416d8b99194e12f409680051946000427e850702b632a41068bdc80ab00ec02a8c1b00ca067462c4065810200ac000800519460ebc1ca848913b6118423b83e880ab02040028ca3075e00040328ca908c21bc402a40818de231640028ca3075e000427e803f09122a3c35a86d50aae12e2032c00519460ebc01d800109fa00ac10380e1014e11645ee86cb046637443fc8c5880ab019462c4005810232a40028ca50e3e2f741de808119521c7c5ee803b01d6306c0028ca500aa00fc5ea86210c9604c4080810318b231cc2448af881030014652803b007e00ac1da80810d9618940a78ca70256306c5ea815188ee2f72095c4270b0d02060028ca5076a000427e803f033e2f74071812b08b2306c2078bd50c4e1b542ab80810971053e1da8dd10fae0206244801e800b0154015835b000a2f741eb808102a231640d5814f1952066c4ed414f800a2f741ad8720800b00146b78ca8800b001460d835b02721054653844b0b0629f46564139807e0f345ea86290d9a037c00084fd08b1001601d803f0056161c0758427081e32a4653813917ba038c1e6812b0d961b24312861300e600141fb413980aa00ac1eb8082825700ec0758ca90056161c00084fd01c60f347184113995232b42238712814f00ec00084fd007e081c4b28e2b0bf900ee09c87150076328c0c48001032a31cc00f803f035a029c2838cab17da19346d28d73097a12fc27a8ca6814f029c6548bdd01be00fc3158621172a2f5465383ab0d661d2a053c03f0e3900ee01d80df039100ee00f803b091232940ca8c73007a062401f80a70652027a053c1350832105c6548ca706c60fcc54185a0807700f40c4803f00761ad431887f9013e32942078417194e143425e819518e606b44cc403b807e029a001c507195500060018001007e0eac0a781890226103c0958423183600ec651803d03a22f741ed8ca5005608cc62c84891b861ad4053c1950ca2029a0e8cbd501be2a6a089c001022604aa0e7cc6f177d053e09580010056053c2118586829f053c0e4cbdd033f00ac23b414f8006306c000812b088a053c00183ab007e00040958445005611b420786fb04c61bda0a7c3ab183600fc015846d081e1bec1318265193637e413a412b8256053c60d419d82021f0a095c19d195a00ac09582330076000c5ee8ca3194e0d441d5803f0db6037c20b81891526147c64280531a690676015812b04662f7401d8ca3194e0d440008003075600fc1ec8ca5029e306c5ea841700fe188424286a319560fd422481c909e5053e0cf804d1a6a04ae653800100060eac01f802b18b204ac1ec83e5194a2f74244814f00fe1f5c60d86b50b0e19442078af90c6a31cc25e81b913d104ae653803b1946000c1d58cad02560134023805318362f7464284d50a3e0dd2095cc59000204ac24381dd195504ae62c8ca70002000c1d5803f033a0f6c65287d70d6a194457c8c73032a00fc00183ab00020f6c65287d70d6a194457c8c7302b604aa0cecc59194e00ec6518003075600fc5ee8037029e0664310864b15f207420cccbdd007e01dc5ea872509aa2ba460d414f8076328c01f81890db604e60cf8c1a8077000400183ab007e0f841e98bdd194a04e462c84890076329c03f87d718361ad40758651033a029a01dcbdd194a316424481cf0225000601d8ca30272000462c413980aa04040a74001833232ac0008489194a113c1c640018076328c02a8139194a00040d68c73032a2eca09cc199195606fc01d8ca300aa) (q (ReplayFast.packedGroup 6 0x2cbc59881db0a0e14240a1800707d200a460d80e7050610dc1c84097940201be6528c59091232940018ca706aa3164037839c81030bf44ba406f8002310401f86b50ca2222a035c03f01c62c0a030c43308d62d9a026c44700dd011607e8c72803f27c460d40058c261fbc2174003803e306c026804500d6000c651842707ae2d8a001c005031201340308c73000632ac0008c4101fa007c60d803f14d60204320400580d6007c60d804d008a000c6558001188200fc01580b30846109c6548ca3078213fc2408097096a121c0028d3918b1025e0008c410da602063258a9d012d01ae00f8c1b009a01140018cab000231040158ca5090a01ac059840f0846109c6548ca30d3e37c4302406b800632ac6528485009a0004620806118e603f401f81890102328c0828ca9025613fc4ed83e30a8a21640ed8a38809b000c655806118e6007c60d83f100562f740268ca9088a108c3968ca5077a018c0c48df3014d018e2428001188200fc0758557194612040668a5a80070004620801f183600fc031840f0846109c6548ca300d62f744b286230d4e1814652800303bd01ae031801f1836109c651840f000231040358ca50c0a1a9435787f9012f18b462c406b80c6007c60d806b015a02bc213842b012e06fc04f84131935027e0008c41190a328c240802b195a14dc578851f047a28a204bc063003e306c03580af019501ae0008c41003e306c031842719461204020842319520f04207806118e603f401f802b012e02c40c48a6b0c921ab41bd851d044e000400f8c1b00c6109c651802b1882018463980fd081e108c65480970162062401f8a6b00d6189c4b28bdd00820f0424086490d5a0dcc1a98605194a0dec320822f09ca0fc45968c850a42147c6568d0b07ba05bc02c81ad18b1025e0008c41090201041e0803f008a013c5ee8c8512ca188c3538d8f06f6096c3bf406380c6006448e406385ea328c09e844d000231040308c7301fa007c60d803f00562cbc59880b3031229ac320822f034e102468b84bd02de06b40d78c59059a3282030c0611956018c0c480bc80c7007c60d8061195611342668db719460004620803f00c6316407d8a6b0c821abc3fc89571949018e00f8c1b00c232ac0cb87c880c3007c60d819700c6007c60d83f1013e32a4026804509fe13940008c4101ca109c2148ca30902220c287860300c2221c4378c590ab203e464d8cad08263292031c01f18360fc404f8ca9009a011427f809700023104015818901ca103c2138ca3008212041e080b908b21b2c6e88dbb0d52296c54e8373194a31641a6844b15ea018c1bb83248173027c654801f183606241f8804d01ca109c65183c100023104020840f1bae13fc0b2803f017602e464d806104e62ba462c8c99190a121c0fb846908e2063a026cbdd01c6013204fc02b003e306c2118445013e02cc00c8406813f007c02ac1971835007e04b8001188200fc00f8bdd01be041c65283bd17aa0154639818b095a040400381031945015600f83f100aa32ac2668d1d07e2007c02a8cab17ba041c65283bd000e06243e4809e820f0fc400f805519562f74083895718e5041e1b180011882062c3328112803f007c1b18721003e00046208ca9000e06240c58c7300c2316408389571955041e0708487020d0376015895e803f329400f8ca3020a32a41da80dc803f329400f805918b2000462083af01f2037401cc6e51955007e6528001188200fc1d580dd08a204141f28ca3195a120401c8c59003e32ac2428a5b0d6a1b5411e84b6803f0554376879f003d00e6652834f0002310401f8b2d091203e46e1848100721ac435a86a70daa0dcc25a841b1ae903e654e8d5714b5037665280011882001c0c4818b18e6018404fcc590002310401f809f195602f626682db0052351a04fc48901f606d409d406183721f246a18d39021223ec5ab405982aa016202acbdd01be0136653800118822f74019803f017a32a41e684ff00e6188431486af0d9a1164207804d1946296c6988ca4809b02f465484ff17ba0f3401f8001188200cc03986290d9a116420786270daa01343598ca50aae121425c404d97ba32a41e68001188200fc01980730c421abc02a8ca5090a0e6a025c0dd00e5001e64d809f00c20484131800707561d2c1ad81fd1ab1001e04f812104c62f74030804b00ae0004620804d01fa31cc00380f91952038401c803f03a22f5420784150c4a329c1ae83a7080a08046558c99157a32840db8a22813f0184025805700020494620404b80023104030809f0096049602680fb1172316204fc09f02432f74654803f079a1c32026c061195200046208039007e04941ae812b009a2f740e8870d081e098c090809f00ae08b41c5852d07d904860008c41007200fc6548125025601345ee81d1081e34c204fc263013200ac64d8b9b04c90136030802b12be32a4092806106ba027c207804b07160f8c026409f99523294092812b01c200046208039007e027c31786331ba21914366812108b212341cd412b876a1994652412580c232a40708001188200e401f802b194e105404f862f0c8a04840928bdd02560eac160412b80c200fc0008c41007232a46538415024a2f74070809f0c661b340158459091a1f344af8ca4824b0f340e840619952328c1e08ca9194600fc0008c410017) (ReplayFast.packedGroup 6 0x35aa02cc05900c602ec2b78746817710b412580ba80b3125c3c480bd0b6615bc2ee868509d6170430f831900b2208c24689ad021604fc10f8908817b1d1c031c05900c610942468a2a8177123450d4063892a01640318319092e268c4f9840113dd018e6ff87270d421c8c1348497091a125418d899f129a27344ea8e0f021615cc486405980c6180402c4063817a35ec03180bd01760bbc4d585610cda126441940bb8e461c9c3a186a1063626a2031c0630c020302031c4951296018c09f89ea80b302f402c80bb018312544ce40bb880202ea02cc0bd091a14740608dff0e4e1a8424c805906362692060c3190f1e269205ec497091a27ea02cc9f700b2210a05dc495139102e641480b9017a012a05cc0b90176068441640bf8c06158c2e787d31a5d02ee05d883e817b123441340bb9052123c41340b9895620c205bc2191acd02ce40d8817091a2062058c5e9047d02b601881d0814f17640fd407f8b3a01fa04fc1c305f5025e59c832680ff16540fc406f85861e6a035c57304d5019608b818c80c307540308065087a2052032c5251189018e6bd80618656233202fc11d03460aec109836d11e9016e10c8bf680b3158c11d405589262882026c5770fd1012e32789970096288402689930f5e20ac2498988809b24fc09f88b4809728844be848f131101165538b9d07662e3a020c4df109500fe08e82ba8077219450e84a913c500e615782dc805716ec2a7401f8ca6285200ec23d0a65001e3b7889a800b0af44b885dd09f6230c4a4813f1381000e062888e80030014003800119460f4c0324001800a0eac0008c41003e2f7401980070006329c01f8b2f16620d4424081671952111c1ec8cad0792321400e862317aa01dc0cc8c1b0e4a069414482ab0c2a2bda00ec0011882120401f801f17ba000c6538351000e001401983ab02ce32a41ec8cad0792321401586a71b1e0dcc2078417183635540c48197008a29aa002c0051952007401d8038803b0074651801f078e2f7201dc0051952001c0208d590032007c5ee803f00562cbc598803b17aa306c64d806105122a5c6ef403b93b6000c653803b003a328c1a886210d4613b41fa403b800a32a4003802b009900160018ca7003a328c00f8bdd007e259401d86210c4613f43518005085e13a46554041803a328c00f8bdd000e000c653803f088e113c6548cab0786259401d89db0c42139c245401d803e2f74003803f06b635bc6ac8ca901b2113c655801d079a13fc04b883d03b2382464d401f800e037400f8ca9000e000c6538001188200fc651804106a20f04208848106e62c1c35584bd0daa012c1ee8cad047a12ec27e8184809700046208ca30006329c00f8ca9082212041e087b31389007e38f800707b6111c00f8c5903760554168401f9946001c1ed802b063a321400f8001188203ec02d8003194e0d44020808f00aa183c326804a80ab000c6538351082e00046208481008201641bc80fb007e085c09180550c8101660008c410d4a0156325804b953a00e2003c001188200fc0378055000e012c0aa835719461204423404b994a2f741de8001188200cc003804b031201540018ca7194a0d5402f808f007e2cbc598807f0fae2f1c60d86b71b1e065c3148c7300ee03f4307811f193608541448c85009e0a02003c00700de0eac02c874a800f012c0c48007183632a4037806b01c6018a035c003194e015465287d70d6e18a40258189000e306c0378001188200fc48f80638c5a2f72025c05500de32940018ca70002310401f8063195201ac69c8bdd0e9600cc071804a80d7018c654805500de06ec6528003194e00ac5978b3109fa01ac0aa809f1836038420a8d250756016204fc0e5017e10d4118406b80c632a45ee874b012d018e04f806f165e2cc4035809f0a0e32ac02a806f194a000c653803f02aa2f7405b83bd1836276c2308062813f01540378003194e32941aa8001188200fc69c8bdd016e0ef460d87d7178e03ac35a86a719461b5430284810dbe12da02ac06f037632942428cab013e01545628ca880ab32940378055013e34e45ee83bd0006329c01f8001188200cc07180730c421abc6b5409f994a1214655805500de2cbc59884fd0a0e32a41da809717ba0554035c1c700d5025e0018ca70002310401f803301c600ec0398ca30c521b3422c840f082a2e3460d406b800206ec0018c41007e00ac0f389e71b3235ec63987fb02321cc426181690955015604b8bdd031201bc65284851956015400a8b0b03b601bc0dd8ca5015a2b1460d8ca900a201ac6514055994a1214655809717ba027c02a81db0ed211fa02acca5077a01bc0dd805500de04340008c41006606240dd8003194e32941aa805f011e00fc0568c1b0122065c5628c73195203f4071806b00e6328c310835f0c1607cc016405583120774278800700aa167a04fcca5090a32ac04b806f03762cbc598809f014e07644f381c70b3e0562053c06f037600ac04b8ca5090a32ac04f81ef17ba0ef40008c41006606240018ca706aa017c047803f0282029c0568c1b0122065c63980fd158a32a41f480e306be01cc060802c815b01bc0dd8ac5000d029e65284851956025c5ee83bd000231040198189007e00ac0538c1b000e07442248668814f32942428cab0006065c57084d709e1027e0c4806f0376)))) (q (q (ReplayFast.packedGroup 6 0x2cd2080c9a301b203ac0688745087a20fc030811701f21a0c15f40f981a60344109821d1a7a27aa05bc4e1016d03ae4e8874501a210f4292883e81b303443a2843d107e14944a640b78bb602da069c82301a6268c2db856d0f01034e6bd80d1803a27ca067c5b7008d03166bd80c3803a29a205bc30d197900ae2b980b68013137c004802a80cf019c1be40b180ce183a007c067001d02ae2b785b30f0102a62db855b08ae360a053c49d11c1028e5198a1b0926218a04fc8cf06e22352047c4a31305023652781a1148d02062498a2e808f15cc3c04015867a2b52005c00b01de32fa005c08501060b040238cd718960204673800b19ba03e40aa8c6a801702046738083008e0054160808513e2002c66b8c4b09020514616815518d62a7432686131b1e1a5c63e81b903021acc25e8ce1082e0d441fa400b810600640058d588103020c00c8081150e3372040c31d0582020c0238c4b19ae325424083af00c2253410c821d121a376c4f5400b8106011c62582c119ae02140a289f1185a06240058c7d01fa05540ed8c6b090229ac0d686590c8212f43258bed19ce2a8c20f400b8312036404182c119ae00bc009808513e230b40468cdd00163394040844519ce338420b808f0c5e028c1318cbf03b20a8a047cdd114b5002e1608cd70106011c6258085028a27c461683ad0015023666b8c2d0896111c6708ce50ea60d444ee862b0d460fda045c23d023102260738bfc810f255446a8a0b0116288404387af0111022e2e28cef0ac6021c4aa408989322122043c13f142d0206224832080db29dc0a58ac880cf0074033406b8b6609e2033c1070f62019c3a88661166d019e404810700d601b403380a480db01b4045808d05e2019c3bb8089011a1e143ab821904ce0cc2036c0670ef21e54045808d0f0e15cc179406780da02a4043815f0112023c0468c2100ce020461780c30a5502060478087011202a404080ce80db029c03380a9010e057c0478089011a308406c80d700d9021e04380a913be02240468ab300ce029c2dc80ab0e0a027c6c985c50f2102ae04480a9011a020461185ff183d021e03380a7010e2d1408180810152022c0448c170bfe304a043c067014e314a040c0a709e1019e05380a901a2019c189808109c6035c0b981a9039a332412640678152029c06883130102138c58f808b011202340438c0f035211d4033808b011238446088c6702ba1f2a043c0d10152021c17e8d9302122682043c7ad02ea02a405380d1010200442718b1f010e031465780d3096208ac1c18100810f05d405480a701a20c4c2dc8959163e021c37980ab0161021e043817506ca02042718421088a04a407584c900a6319c2678e1081032c7c043808f011202346bb8c2102be095c12a8173010217846178d23019d0346054808f0112034408282e31851041605381048213022404682e31839034605380d1020b0dac20583691c2103463e580a90112023c0af808d18420bf46178173014e022404784f7019f17fc61840a78152021c0458089011a029c0bc80cf02be303c12b8255020a1b8c08487cb010e05e40af808b011a02246078255020a021c067817902be022c0468089181e095c12a86e302121b0c664891d01a104260eb81270806354a082cb1f07fe075c1c680d189ba0c4c0bc80cf0cfa134c70085ad051e09846e240a7814e0044045808d0ffa1e840688822814f02a40458089011a044c0848105181e2c3c60980a70245041608981050213022c04687bf009628842b88b5f0b6a29ba054c109021602bc26e87f5023e137405480af0116023c046810d022604840928c8118ea31fc14c8b450ee6035c33b41258116023422a879916be1a3c39382ef0f790486057812108aa048e18c87988243022c0468c7504e631da08fc393177a27b2089c08b011a1ea43ca857105e61e1a086c4dd010e1b8c68b80e508f63842085c1090fea05e405780a70f8904263fa80af0f8a023c0448b410d8235b43f041058f8a05e4053c08b011e02240468b410d82379c3d08b5f0f6101ae03580a706260412081cc5319b63612053c08f011202342ed85d90ef6040c55980a7157d040e6fb877a80d70224046806b0ef637ec6fb8ab280d701ac0d0880280d7040c3ba806b0f15040e082843d061a042c084811b020612a43cb4109861a0422035c5b50112023403585731a05042e044808d0e5e1cd43e0868d0c2e01aa084c08b011a1df43ce820b04321d82083cd7b1011029e66d80a6820b1b0c3f941038d161f02080c0af05a6242a075c0f708ce15fc16940e7960a0a3a072c02d05f2367a070c05700920fa206ecb811762004471c40cd95aa2b5c2fc40a18fa20282065c1ff17f103062a9886a817b1d3470040bb861e0d2c1388bea803b02f405d856f003902ee05e84910176289a05ec0bb147e15bc3d240bb8aae194c2c480bb092216fc0f289ad09f2237205dc0bb142215ec3298589047a129c4ed846103ca0e0439d8d330b7a02642e587030e16197434086a1104622344d9832d03222f2418b81651b8e262a05dc58d0ca5018e67b8bf480b313ac02c857108aa35d427e806309e212f402c840f15fa11541c6844d089e2e7c5c9835507f61af46e884950731018e02c840f08aa13f42758bab08ce0eac28087490dd2111c22286d9172e2e9440f8355175a) (q (ReplayFast.packedGroup 6 0x6411382011596098c584805700a62d845448ab516aa2b4c20c83c3029a1bea00cc00d000e000c0098b6115122c3459481f500322da44ca83ce8033000c586800d16522a2400389430b7216ec2b583ab0469004e0018a89161a0904594400d800616ec2dc800d0aca22c45b4400d8032001c0018b6916c22a2429e80e316b20ee40098ab5169a0b141648b5115ca06cc033800d00462d52009c00316c2004c58685bb0be616e42f78099051e00743f14013800616ec00980cb044e2d5455a82630141006600180070b062d82009c0571009001e0018a890032004c0038003161a2d54123851f0b7616e43b140238ee22d72009c01900260f4c2a681008027004c00cc08b000e16542c885990b72165c00c84450892117c159801d126602b4590401980d2022c1d58007000601b400c83df004601140428621161a000c59482410121021600186af16b225fc5aa4045800e022c0228019010a03d413e408585360f7c00185f30bde0a1c04285f10b7616e42f781bd04a6025c3f1406d8116000c0364045800e000c0228b0c810b000c586404580062a24042800316b2022c001804507be2da2022c08b00062d541d58003069e2d4405d8241169a2ca4068804501a62b4c3b3833d0a0e12145b240d382ba0ea2068c00300ce06cc1648ae4817700d41d580910c421abc1cc40918756000c03a8077008a05140a683a915a5022e04280031512018400183bd16b1021600c85bb0b720f642b540458006037c55a402381222a540218a808033000c5b440078032022c05d8115010a01142a68023000617c42dd85f30b7217bc0ff82271156172414b823d0f26047400384d1088e0faa066c003048a2a22045c0450a9a16542c88543011502ee0428095802a057404a408b808a16ec0684085808a00542cc85f30b72021405d8a95019a29dc240833d0116052419f849f14f6279c16381e115220c0448940cd8b7602f205dc5bb017a02140a68094810b16e406c40458046000c022806d87b22da2022c02300d20fac01183ab002a16ec2dc8d490e9a15940228135010a0b9c700806d0b22166419b8687044901b609a875b0fee01b40b58adc810b04d42dd82271a92005400185f30bde05140ae80bb03fe172414b82250eb605ac04240bb8b2a16442a540858fee2b72022c015000602140228ae4810b021404ac00315a502162dd874d010a2aec2dc8aed0902053400e8850810b0054001815715c901a60018a88808b16ec0a980bc8047018442b80450b76111c33a8d588033015c00185bb0be617bc113867516120e4421880e6802b2d34001c023000601842dd85b9002a159c28c8aa701de0c1c0418b8f00320e941d78b9c802b005401180030b7616542c885b90a86373c0348229154d01a607781870109008e05d80030046215c0308d6f0129008e00180bb0d6617c42f7806900461102034c015000601a403085bb07121d7a05dc00310ae000c03080bb077a2e7205dc00307a2018204ac3d1078e2e3a048c037006a2c5a022c045012209fc54c409187620efc54a40238e3210e200ac00310ad004e2dd85b9045100161d780608007000c0098095004602445898d2a800700140018e09052a0a4c2c8859906b20b52001c0050686000c00a80bb151900560aa83dd02b62b9c5b88489002902ee00281d906720d0c0a283ab0be216ec2cc85f30bce17bc0698b110b16089c3a680bb0e0e2ae41318c35019a1c340c58b0081a700140f280ad8b7616e40e785f50eb2087412f8a40800b000c2dd85910b3202b406d800506860ce416b80d702861d340698b1081b703cc1b340ad800603a406d81890b720b9c3aa80ad1572162c3ea80d38b7616e407580d2815b16e4173854d075616ec075886d10462074056870d0b9a08642ba40eb8be217cc2f385ef0296053457386f1019903a62dc87b481b717c42dc85ef15d60f741f289410886036c3da85b905ce1f9450f87ea81b716e42ab886c81a721b441180d31039035e09685f10be6179c2dc85ef019a2a3408c80ef12822bbc07884430aad034e10e85cc80070074001400581ae03542c885990009000e2c885990006035406b867f000b0d0c19c83f905ad000e2dc800501e616ec00187e301d2036c069839f1b9d000e2dc800510da03cc2f885bb0be6179c2f7800301d20aa41a18b7d162222ac3c9874d01f103a62dc8293053e0b9c075400381e6000a06cc23d10d9001600280e901ee036400281018b7616e46e788b081ef007408040e981de03dc1f640d985be2df2002c01d000a0e7c0694005800a03cc06c40078b7616e400340d980060a7c0e980da800716ec2ca85910b7237e40fe82a701b2000c4584005828a0eac2dd85b9020203bc07b80e903c6040c698840f000a04141318aa70df62b1a082c5b90b76043c2a985f4820717c42dd85b90bde10fc3b585f10bde10fc2dc85bb000a098c08188ab0f2604140838a9f17422b0420b803f0e19041e2dd85b908aa23cc2a98a5c820b16ec2dc838482072a9c5d78ba912de2b1a080c7bb0cfe16542c880db0006034a04bc0970aad03e6700811b019903ae2c885991b3503662dd85b90fd9034e2dc8a6881a316e445840b78fc62b32030c0d11af602dc41f806113b502de068843d0e890186030810109261d1406980d110fe02dc4bd406181d6268c03080d901f2) (ReplayFast.packedGroup 6 0x30ac63d818b1891013610e882280970eac03b4047875601ca022c3b500c100fe1de806080730f1c030403787960182019c3bb00c100ae1e68060803f1254030400789a6001a00ec4d7000d00662658006801311f40034003806e016401b801f000e000c023802b00320134022860909b600740198319001100ae01b8045006e006400f800709b215b4015805b00120abc026801d062e371c17f817b04aa04cc2a3817d070e116a00ec03f007235a43678823003a012a02dc8230006011c00e8bd2803f007c02c80378006011c440803e803f00fc01b8019003e0132025c2bf1a82084c1b6895b018500e60018d7f008d007e00f80c3084a00ea01bc03700120abc185803f0b6a208c01c8d6d003e13b46838b4f098900de01f85b50006011c01b804b0192000c0238319003205b44114037807e000c023831902d200dc411401d803a183202cc01d1c71013600e8b808097007444f4047803a270a01fc01d145900ae00e880a803f00745224009803a266a001c01d145a0074015801f14c20024001899b0096227c2da86111ad200fa00fc01d0096007a004c01d003200245c0401f913e000c023899a803300745d84003803a00ac0018007104636640b2801f10da012c44f804d14c2176c00c8bb1022e388c0c6404d822e196a025c01d003e21b40f08868803f079400f400390460074026802b061e15f4001801e808f0164522402b803a208c49d80470056266a023c01d008e298418485db1276208c2db804b0432016c3038a090136119444f405b803a208c026c04b027e299a025c01d11f9011e00e8309063e011c16f841d0b8e29a2023c01d1b32059427e80a5113e24ec4368823022e019447e805b0cbd00ae01588fc808b007406e404193e21a54044403f9792208a00bc017045500ee2478060807316dc3884037823a21c200cc57f09be0062001c0030c3500ce001884a804b000c58e402380060ad200cc0031ab9005e0018204802b000c2d740138882111c44c4007802a35ec009800700c2005400b89b5087a20d425489ac802f004c0308007094226b2009c01500261e3c00389b1135a005c24689b48027004c00bc0151af6001c01b4013800e00540098d7b05c6163c4dc40138026001c00a801713620b844bb80c4802f0054043848d00a9001e41180ab000d004600c8dee800f001c00a843d0145001e0678a51004a005c008800700c1004600a87af10be02045104007800e004400b89ff0b6e23ac2ad8678802f008c03084af00460184003801108ce0c8c2db801500660b8c42280b30ae2005a019c0150066157452a403399ca156c46a848f11c1008e00a87af0066008c4244033802a129404340259252246424689208047123442940178ab62daa003c015002e10f40034017802e218a009c8230026207200bc01d002e00cc0118061000e009401bc1a1137100ce01b856f004600cc0308007004a06842e28cef04361534198869b0dde1a0429182b912cd00de011802500c2001c27e853f0ac60232019c02300c2001c01281a11126001c01180610342259c00b8007028a008c03080bf09fa02342b78003000e008c03081170c061714677854d010e0aec63186e7013e01044594025802e2cec44b89bd12d6045c5e989910066294c01b856f1a221e3401240378066294c4b58897125e05fc50e4033804600cc030842514d100ce00b89bd16762f5c5014023828a008c1d584b30075008e011849d1111008e0538033022e001c3018017095226b45bf83310ab6260c34d84530d0227d415f802304322462019c4a912a9001e01b8007002e00cc4bc887d00b226c2003c0370066001c43b893d00b22572003c033006e001c43d86011111001e01c803f000e023c4c8400786322f4c0228183000d011611e8a56807f1fa42b6898f0c020ab418c8bd3126204741098a311a7a286201cc5b70ade032409f88b2806f00cc00b89b51046012c01b8a470fba23aa01bc823002e00cc02589b511220c640a38a49003a217c2e38a4d05c61b12019c8950066005c4dd40339496208c00e8033006e24b401f831714ae000c15782ff04ae3714612857d12c20c2c2ed85c500720b5c0378d3d16f614140888360807f0cbc34c8cff1c4900de01b892b027e228a01bc5b7055e29442b7806b1a22198c18b8dc502ca30940328a5710c6171417182d68067005c0198945008e16d44aa4033802e16dc01f8033006e011c4da89b70ac6018405488bc807f011c4de40378ae616dc35c869b0662005c4db89ad00be068c01f821306da0b2c1b74033802e04fc02688bc8047000c0204019843a145a00bcd7b002b007452b4013827e2182003c11d1439000e00380151022000c00e80150b72004c08c80b50b7207841734013802a05840034003800e1c542f780030be6004c147801d0b7616e405b4013812a2504003400d87820182003c00d000e000c2dd85b90032004c5448b3d1652250c6ee8da90c42005c1d585490ad62da200bc0030b762b3c03a8079161a00bc01981450e9a04bc5694013803217bc00185f30b76003400982270b92005c14586750e9a001c2dc8b6115122cf45948943019a2da42b583ab006e2d5441087710fe22d7405780231b9604c435b8ad30c52247a01bc0370756008c03986211b5208da011c0030b7605140a680bd15a5006600380030b76))) (q (ReplayFast.packedGroup 5 0xcc5bc806d10461be42d682af06ee008c01280b9005e013c5fa8c491bd230ac06f80fb0366348402340098006001c049803316f201b42a685d70b8a19b4697881d00d2279c06080650bd201fc1a3805f05620052003c003000e19b402d8be500060024019858f001e32d469480010036007600180330b1e23e200dc05b00c61f1c65d400f80b6098c0048c930066001c63d81f70036009c000805d00c632ec03e83e307ba19cc00e8cd519b20a54021834f19a2003c338870e804f000c00480330b1e009a00dc003001200cc2c7801b0002009e01085d30bd217b402d823880431714001401b8066001c0048c9318f601b453f862100362fd403e83e307ba007466a8cd900860d3c0f8401b806a012a004c0030066158c6a486750e9a089c00480e5005a07cc1008cb50036016c00180330ac635243a68675001200b40ff800100ba080465a81f3044e0394131800718f601f41f183dd19aa33641a7801d0042003c05886710d621c3c52d8cd119c62c5421e8060804300f4615827b1975007607f80fd18d208cc624401b80b6098c0198c7b00da2fd465d867f04f61a746158cd101be00c43878e2d008d0026019800718f601ec02b804f00a62fd466a8c2b00b2312406f84ac800f000c019806d10462074010800700d2098c18580090ac6006c10e8c93040608ac024802f009e014c5fa8c2b00b2037c04e8873008d006e036886a80130024003801b19ca0084036881d06160c146948001048632ec3338c928037339400d806d103a00cc2d5806908f20302003c021055e000c2e180330ac217442f581a118f60194036806900420ba46e280070b52150c1678c6901fe06b40b881368013000c0108033056e009c2e181a10ac2174403480650bd637140048007800e007422681ca804f000c01082b70052009c0198b790b8a01ac0328009002a146c2b185d4804331ec02d806b146e334403680b905d632d402d8021197500ce001805b0066170c3ef85d30bd217b401c89f100821f3c03440418082089a01cc00300661f9c5fa803f19b214f4000803919aa1f7c03688130e36324c03180511b8230ac6d4862100e100ce019806f00ce2fd2037c06f01de32ea037c0330e9e020a019ccd9006600fc5fa800519ca33545758cba80cf00e468f8cd480cb01b4033806480db01bc0368bf50de20534624406f80da2fd40a58c6880db000c5bc81450ed2016c00189150e2a25040f58a851a5a2e8c3db81bd1a5e1584104406b8ed2000a034c05b17c9019e276806680ab126402a406789d22152032c7ef19c5018606a8d7c80bf15f42d4800908f22d4a009c01308cd016e6bd800280b3) (q (ReplayFast.packedGroup 4 0x2002c5511039000e02a84a5142100060028021002e000400c800300d6290c0038a59091a2892003c13f104500160008003148601ac000800311de123446d4001804200540358005004e00940038001005629b40174007804e00a2001c01b00050016009800508ce000401b8045001600340038cb8801b00142338001001a32da002c01313e2007c01180051971008e35986fc800b001465b401f81da0b02009c013003e290a009c023002a17ac2f48033002600c2019ccb9007e2f8a014c0ef0d2a27c4014402b801a00ac5f84031800200ac5f1401f8076007c510402f805601145f9402d8926290a014c05b0549009e02d87ba804b016c55840038fce000a011c5c30005007602d89ac8037158400140198ac6000a00bc5d5000500562e98002801f0b8c00140098a7e000a003cae3018e29b2000c007192600740268003006600042b1856114c50006001806d19ca0004336881c8003016c0038c93048e090c65d8bf51a760002003c0030066163c0018033001233942b186750e9a001c5bc800f038220ec2e2801519c62a2c3f780e10032005a00ac00300b600cc0048ce50ac619d4521848519b20e843dd8cba801f000c019800919ca158c0018c6916f217140078b77002e08ac0ff873e801f000c2e286750e9a084c00381650126) (ReplayFast.packedGroup 2 0x2c0018009000a00340168007000100360048005003a289400888228003000443540098012002e00084828007006c00140098032000a002c00911ba000400240098006006c47c400380020024001884f10ce216a001c0090016000c2498a3a8017000c0048a20800713f40014001801e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok23294 : (runProg 6 (evenMask 217) (s23294,get4 s23294 0) p23294).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1_H1_R1_H2_R1.H3 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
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
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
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
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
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
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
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
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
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
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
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
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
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
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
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
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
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
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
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
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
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
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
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
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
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
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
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
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2685 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2783 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2786 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2787 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2881 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2890 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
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
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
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
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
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
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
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
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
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
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3980 := (m.poolC true [11, 19] [4] 0 1 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z3995 := (m.poolC true [11, 28] [4] 0 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4054 := (m.poolC true [13, 21] [2] 1 0 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4135 := (m.poolC true [19, 28] [4] 0 0 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4140 := (m.poolC true [19, 31] [4] 0 1 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4151 := (m.poolC true [19, 41] [4] 0 0 (by decide))
  have Z4152 := (m.poolC true [19, 41] [4] 0 1 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4156 := (m.poolC true [19, 42] [4] 0 1 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4174 := (m.poolC true [19, 52] [2] 1 0 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4375 := (m.poolC true [28, 35] [4] 0 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [2] 1 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4405 := (m.poolC true [28, 52] [2] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4514 := (m.poolC true [37, 41] [2] 1 0 (by decide))
  have Z4519 := (m.poolC true [37, 42] [4] 0 0 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4536 := (m.poolC true [37, 50] [4] 0 1 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4606 := (m.poolC true [42, 52] [2] 1 0 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [4] 0 1 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5878 := (m.poolC false [5] [57, 60] 0 1 (by decide))
  have Z5898 := (m.poolC false [17] [57, 60] 0 1 (by decide))
  have Z5910 := (m.poolC false [23] [57, 60] 0 1 (by decide))
  have Z5918 := (m.poolC false [30] [57, 60] 0 1 (by decide))
  have Z5942 := (m.poolC false [46] [57, 60] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 46] [57] 1 0 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6409 := (m.poolC false [18, 27] [57] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6633 := (m.poolC false [34, 39] [57] 0 0 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6641 := (m.poolC false [34, 46] [57] 0 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6653 := (m.poolC false [36, 39] [57] 0 0 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6661 := (m.poolC false [36, 46] [57] 0 0 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6677 := (m.poolC false [39, 46] [57] 0 0 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  intro h24 h28 h30 h44 h46 h55 h56 h63 h64 h80 h84 h90 h91 h106 h107 h117 h120 h127
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := posOk (f:=f) (i:=55) ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mpr h55)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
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
  have u16 := (R u80 Z758 80)
  have u27 := (R u91 Z1341 91)
  have u108 := (R u44 Z2242 44)
  have u119 := (R u55 Z2825 55)
  have u53 := (R u63 (R u56 (R u55 Z2827 55) 56) 63)
  have u51 := (R u63 (R u56 (R u55 Z2830 55) 56) 63)
  have u39 := (R u63 (R u56 (R u55 Z2833 55) 56) 63)
  have u23 := (R u63 (R u56 (R u55 Z2834 55) 56) 63)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have good : Claims4 f s23294 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4686,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u65 Z843 65),(R (R Z5728 u53 53) u117 117),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1902,Z6860,Z1902,Z1902⟩,(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩,⟨⟨Z189,(R (R Z5012 u106 106) u107 107),Z189,Z189⟩,⟨Z1118,Z5974,Z1118,Z1118⟩,⟨(R u44 Z2151 44),Z7383,(R u44 Z2151 44),(R u44 Z2151 44)⟩,Z3564⟩,⟨⟨(R u65 Z415 65),(R (R Z5199 u90 90) u107 107),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1496,(R Z6254 u28 28),Z1496,Z1496⟩,(R (R (R Z2478 u16 16) u46 46) u64 64),Z3854⟩,⟨⟨Z647,(R (R Z5542 u106 106) u107 107),Z647,Z647⟩,⟨Z1750,Z6576,Z1750,Z1750⟩,(R u56 (R u55 Z2881 55) 56),Z4231⟩⟩,⟨⟨⟨(R u65 Z27 65),(R (R Z4790 u90 90) u107 107),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z897,(R (R (R Z5770 u53 53) u106 106) u117 117),Z897,Z897⟩,⟨Z1951,Z6976,Z1951,Z1951⟩,Z3351⟩,⟨⟨Z270,(R (R Z5063 u84 84) u106 106),Z270,Z270⟩,⟨Z1222,Z6012,Z1222,Z1222⟩,⟨(R u44 Z2253 44),(R Z7588 u28 28),(R u44 Z2253 44),(R u44 Z2253 44)⟩,Z3619⟩,⟨⟨Z462,(R Z5277 u107 107),Z462,Z462⟩,⟨Z1581,Z6390,Z1581,Z1581⟩,Z2579,Z3881⟩,⟨⟨(R u80 Z690 80),Z5590,(R u80 Z690 80),(R u80 Z690 80)⟩,⟨(R Z1813 u107 107),Z6654,(R Z1813 u107 107),(R Z1813 u107 107)⟩,(R u121 Z2957 121),(R (R Z4407 u53 53) u117 117)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4847,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z973,(R Z5805 u107 107),Z973,Z973⟩,⟨Z1975,(R Z7097 u28 28),Z1975,Z1975⟩,Z3412⟩,⟨⟨(R u71 Z319 71),(R (R (R Z5123 u53 53) u84 84) u117 117),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u91 Z1368 91),Z6082,(R u91 Z1368 91),(R u91 Z1368 91)⟩,⟨Z2313,(R Z7698 u24 24),Z2313,Z2313⟩,Z3671⟩,⟨⟨(R u91 Z522 91),(R (R (R Z5336 u53 53) u90 90) u117 117),(R u91 Z522 91),(R u91 Z522 91)⟩,⟨(R u80 Z1646 80),(R Z6456 u28 28),(R u80 Z1646 80),(R u80 Z1646 80)⟩,(R Z2660 u119 119),Z4026⟩,⟨⟨(R u71 Z742 71),Z5641,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u44 Z1829 44),Z6745,(R u44 Z1829 44),(R u44 Z1829 44)⟩,(R u63 (R u57 Z3030 57) 63),Z4531⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4877,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R Z1075 u117 117),(R (R Z5848 u53 53) u117 117),(R Z1075 u117 117),(R Z1075 u117 117)⟩,⟨Z2067,(R Z7241 u24 24),Z2067,Z2067⟩,Z3456⟩,⟨⟨(R u7 Z338 7),(R (R Z5157 u84 84) u107 107),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u91 Z1427 91),Z6180,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨(R u126 Z2390 126),(R Z7757 u28 28),(R u126 Z2390 126),(R u126 Z2390 126)⟩,Z3753⟩,⟨⟨(R u80 Z589 80),(R (R Z5384 u90 90) u107 107),(R u80 Z589 80),(R u80 Z589 80)⟩,⟨(R u65 Z1695 65),(R Z6514 u24 24),(R u65 Z1695 65),(R u65 Z1695 65)⟩,Z2700,(R (R Z4151 u84 84) u106 106)⟩,⟨⟨(R u80 Z800 80),(R (R Z5683 u53 53) u117 117),(R u80 Z800 80),(R u80 Z800 80)⟩,⟨Z1857,Z6822,Z1857,Z1857⟩,(R u126 Z3197 126),(R (R (R Z4607 u53 53) u107 107) u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z4715 u53 53) u117 117),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u65 Z851 65),(R (R Z5748 u53 53) u117 117),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R Z1921 u117 117),Z6867,(R Z1921 u117 117),(R Z1921 u117 117)⟩,(R (R Z3315 u120 120) u127 127)⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R Z5021 u107 107),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1125,(R Z5986 u24 24),Z1125,Z1125⟩,⟨(R u44 Z2198 44),(R (R Z7512 u24 24) u28 28),(R u44 Z2198 44),(R u44 Z2198 44)⟩,Z3591⟩,⟨⟨(R u65 Z424 65),(R (R Z5231 u53 53) u117 117),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u126 Z1530 126),Z6284,(R u126 Z1530 126),(R u126 Z1530 126)⟩,(R u80 Z2490 80),Z3862⟩,⟨⟨Z652,(R Z5552 u107 107),Z652,Z652⟩,⟨(R Z1759 u106 106),Z6596,(R Z1759 u106 106),(R Z1759 u106 106)⟩,(R u57 Z2941 57),(R (R Z4274 u90 90) u106 106)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4817 u107 107),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z913 u84 84),(R Z5777 u106 106),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1959,(R Z6995 u28 28),Z1959,Z1959⟩,Z3359⟩,⟨⟨Z290,(R (R Z5080 u84 84) u90 90),Z290,Z290⟩,⟨(R (R Z1233 u84 84) u120 120),Z6024,(R (R Z1233 u84 84) u120 120),(R (R Z1233 u84 84) u120 120)⟩,⟨(R u44 Z2257 44),(R Z7592 u28 28),(R u44 Z2257 44),(R u44 Z2257 44)⟩,Z3635⟩,⟨⟨(R Z487 u90 90),Z5285,(R Z487 u90 90),(R Z487 u90 90)⟩,⟨(R Z1603 u127 127),(R Z6406 u24 24),(R Z1603 u127 127),(R Z1603 u127 127)⟩,Z2596,Z3974⟩,⟨⟨Z703,Z5602,Z703,Z703⟩,⟨(R Z1817 u107 107),Z6666,(R Z1817 u107 107),(R Z1817 u107 107)⟩,(R u121 Z2961 121),Z4427⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4860 u106 106),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z994 u28 28),(R Z5818 u51 51),(R Z994 u28 28),(R Z994 u28 28)⟩,⟨(R u71 Z2012 71),(R Z7132 u28 28),(R u71 Z2012 71),(R u71 Z2012 71)⟩,Z3420⟩,⟨⟨(R u71 Z324 71),(R Z5131 u84 84),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u91 Z1375 91),Z6102,(R u91 Z1375 91),(R u91 Z1375 91)⟩,⟨Z2332,(R Z7713 u24 24),Z2332,Z2332⟩,Z3690⟩,⟨⟨(R u44 Z550 44),(R Z5350 u90 90),(R u44 Z550 44),(R u44 Z550 44)⟩,⟨(R u80 Z1652 80),Z6476,(R u80 Z1652 80),(R u80 Z1652 80)⟩,(R Z2664 u119 119),(R Z4058 u90 90)⟩,⟨⟨(R u71 Z749 71),(R Z5658 u51 51),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1834,Z6756,Z1834,Z1834⟩,Z3071,(R (R Z4554 u106 106) u107 107)⟩⟩,⟨⟨⟨Z141,Z4887,Z141,Z141⟩,⟨(R (R Z1098 u24 24) u30 30),(R (R (R Z5864 u51 51) u53 53) u117 117),(R (R Z1098 u24 24) u30 30),(R (R Z1098 u24 24) u30 30)⟩,⟨Z2078,(R Z7252 u28 28),Z2078,Z2078⟩,Z3501⟩,⟨⟨(R u71 Z363 71),(R (R Z5163 u84 84) u107 107),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1447,(R Z6196 u28 28),Z1447,Z1447⟩,⟨(R u63 Z2404 63),Z7771,(R u63 Z2404 63),(R u63 Z2404 63)⟩,Z3759⟩,⟨⟨Z609,(R (R (R Z5393 u53 53) u90 90) u117 117),Z609,Z609⟩,⟨(R u65 Z1703 65),(R Z6526 u24 24),(R u65 Z1703 65),(R u65 Z1703 65)⟩,(R (R Z2717 u84 84) u120 120),(R Z4162 u84 84)⟩,⟨⟨(R u80 Z806 80),(R Z5693 u51 51),(R u80 Z806 80),(R u80 Z806 80)⟩,⟨(R Z1866 u108 108),(R Z6833 u24 24),(R Z1866 u108 108),(R Z1866 u108 108)⟩,(R u126 Z3201 126),(R (R Z4635 u53 53) u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z4747 u53 53) u117 117),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z859,(R (R (R (R Z5757 u53 53) u106 106) u107 107) u117 117),Z859,Z859⟩,⟨Z1925,(R Z6922 u28 28),Z1925,Z1925⟩,Z3321⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z5029,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u71 Z1158 71),Z5994,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u44 Z2245 44),(R Z7520 u24 24),(R u44 Z2245 44),(R u44 Z2245 44)⟩,Z3608⟩,⟨⟨(R u65 Z431 65),(R (R Z5254 u53 53) u117 117),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u126 Z1542 126),(R Z6362 u28 28),(R u126 Z1542 126),(R u126 Z1542 126)⟩,(R u121 Z2535 121),Z3873⟩,⟨⟨(R (R Z677 u30 30) u46 46),Z5564,(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨(R Z1763 u106 106),Z6632,(R Z1763 u106 106),(R Z1763 u106 106)⟩,(R u121 Z2949 121),(R (R (R Z4299 u53 53) u90 90) u117 117)⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4824,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z917,(R Z5790 u107 107),Z917,Z917⟩,⟨Z1963,Z7024,Z1963,Z1963⟩,Z3376⟩,⟨⟨Z294,(R (R Z5086 u84 84) u90 90),Z294,Z294⟩,⟨(R u121 (R u91 Z1276 91) 121),Z6052,(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩,⟨(R u44 Z2261 44),(R Z7634 u24 24),(R u44 Z2261 44),(R u44 Z2261 44)⟩,Z3644⟩,⟨⟨(R (R Z491 u90 90) u106 106),(R (R Z5294 u53 53) u117 117),(R (R Z491 u90 90) u106 106),(R (R Z491 u90 90) u106 106)⟩,⟨(R (R (R (R (R Z1632 u16 16) u24 24) u28 28) u30 30) u64 64),(R Z6412 u28 28),(R (R (R (R (R Z1632 u16 16) u24 24) u28 28) u30 30) u64 64),(R (R (R (R (R Z1632 u16 16) u24 24) u28 28) u30 30) u64 64)⟩,Z2608,(R Z3986 u90 90)⟩,⟨⟨(R u7 Z720 7),(R Z5617 u107 107),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1821,Z6724,Z1821,Z1821⟩,(R u62 (R u57 Z2966 57) 62),(R (R Z4455 u53 53) u117 117)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4866 u106 106),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R (R Z1047 u23 23) u53 53),(R (R Z5824 u53 53) u117 117),(R (R Z1047 u23 23) u53 53),(R (R Z1047 u23 23) u53 53)⟩,⟨Z2030,Z7153,Z2030,Z2030⟩,Z3427⟩,⟨⟨(R u71 Z328 71),(R Z5146 u84 84),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u91 Z1386 91),Z6118,(R u91 Z1386 91),(R u91 Z1386 91)⟩,⟨Z2342,(R Z7736 u28 28),Z2342,Z2342⟩,Z3713⟩,⟨⟨Z574,(R Z5361 u90 90),Z574,Z574⟩,⟨(R u1 Z1666 1),(R Z6498 u24 24),(R u1 Z1666 1),(R u1 Z1666 1)⟩,(R u56 Z2678 56),(R (R Z4107 u53 53) u117 117)⟩,⟨⟨(R u80 Z788 80),(R (R Z5667 u51 51) u106 106),(R u80 Z788 80),(R u80 Z788 80)⟩,⟨(R u44 Z1838 44),(R Z6768 u24 24),(R u44 Z1838 44),(R u44 Z1838 44)⟩,Z3119,(R (R (R Z4575 u53 53) u106 106) u117 117)⟩⟩,⟨⟨⟨Z162,(R (R Z4912 u84 84) u107 107),Z162,Z162⟩,⟨Z1103,Z5918,Z1103,Z1103⟩,⟨(R Z2082 u120 120),(R Z7309 u24 24),(R Z2082 u120 120),(R Z2082 u120 120)⟩,Z3521⟩,⟨⟨(R u71 Z367 71),(R (R (R Z5174 u53 53) u84 84) u117 117),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R (R Z1471 u30 30) u61 61),Z6208,(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨(R (R Z2448 u107 107) u127 127),Z7810,(R (R Z2448 u107 107) u127 127),(R (R Z2448 u107 107) u127 127)⟩,Z3778⟩,⟨⟨Z625,(R (R (R Z5404 u53 53) u90 90) u117 117),Z625,Z625⟩,⟨Z1729,(R Z6542 u28 28),Z1729,Z1729⟩,(R u62 (R u56 Z2786 56) 62),(R (R (R Z4176 u53 53) u84 84) u117 117)⟩,⟨⟨(R u80 Z810 80),(R Z5700 u51 51),(R u80 Z810 80),(R u80 Z810 80)⟩,⟨Z1871,(R Z6840 u28 28),Z1871,Z1871⟩,(R u126 Z3205 126),(R Z4656 u51 51)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z4759 u84 84) u107 107),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z875,(R (R Z5763 u51 51) u106 106),Z875,Z875⟩,⟨Z1937,(R Z6948 u24 24),Z1937,Z1937⟩,Z3328⟩,⟨⟨Z247,(R (R Z5038 u53 53) u117 117),Z247,Z247⟩,⟨(R u71 Z1169 71),Z6002,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u44 Z2249 44),(R Z7568 u28 28),(R u44 Z2249 44),(R u44 Z2249 44)⟩,Z3614⟩,⟨⟨Z453,(R Z5269 u106 106),Z453,Z453⟩,⟨(R u63 Z1557 63),Z6374,(R u63 Z1557 63),(R u63 Z1557 63)⟩,(R u121 Z2548 121),Z3877⟩,⟨⟨(R u80 Z681 80),(R (R (R Z5577 u51 51) u53 53) u117 117),(R u80 Z681 80),(R u80 Z681 80)⟩,⟨(R (R Z1788 u39 39) u51 51),Z6642,(R (R Z1788 u39 39) u51 51),(R (R Z1788 u39 39) u51 51)⟩,(R u121 Z2953 121),Z4379⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4839 u106 106),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u91 Z954 91),(R (R Z5797 u51 51) u107 107),(R u91 Z954 91),(R u91 Z954 91)⟩,⟨Z1971,(R Z7043 u28 28),Z1971,Z1971⟩,Z3385⟩,⟨⟨(R u7 Z302 7),(R (R (R Z5111 u53 53) u84 84) u117 117),(R u7 Z302 7),(R u7 Z302 7)⟩,⟨(R (R Z1310 u28 28) u30 30),(R Z6062 u28 28),(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨(R u44 Z2267 44),(R (R Z7690 u24 24) u28 28),(R u44 Z2267 44),(R u44 Z2267 44)⟩,Z3661⟩,⟨⟨Z515,(R (R (R Z5303 u51 51) u53 53) u117 117),Z515,Z515⟩,⟨(R u80 Z1640 80),Z6432,(R u80 Z1640 80),(R u80 Z1640 80)⟩,Z2642,Z4006⟩,⟨⟨(R u80 (R u71 Z733 71) 80),(R Z5627 u51 51),(R u80 (R u71 Z733 71) 80),(R u80 (R u71 Z733 71) 80)⟩,⟨Z1825,(R Z6738 u28 28),Z1825,Z1825⟩,(R u126 (R u121 Z2992 121) 126),(R (R Z4498 u53 53) u117 117)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z4871 u51 51) u107 107),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1060,(R Z5838 u51 51),Z1060,Z1060⟩,⟨(R Z2052 u39 39),(R Z7217 u28 28),(R Z2052 u39 39),(R Z2052 u39 39)⟩,Z3445⟩,⟨⟨(R u71 Z332 71),(R (R Z5151 u84 84) u106 106),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u91 Z1391 91),Z6142,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R u126 Z2377 126),(R Z7749 u28 28),(R u126 Z2377 126),(R u126 Z2377 126)⟩,Z3735⟩,⟨⟨Z580,(R (R (R (R Z5378 u53 53) u90 90) u106 106) u117 117),Z580,Z580⟩,⟨(R u1 Z1678 1),(R Z6506 u24 24),(R u1 Z1678 1),(R u1 Z1678 1)⟩,(R u56 Z2684 56),(R Z4136 u84 84)⟩,⟨⟨(R u80 Z796 80),(R Z5673 u107 107),(R u80 Z796 80),(R u80 Z796 80)⟩,⟨Z1850,Z6799,Z1850,Z1850⟩,(R u126 (R u121 Z3156 121) 126),(R Z4594 u107 107)⟩⟩,⟨⟨⟨Z166,(R Z4950 u90 90),Z166,Z166⟩,⟨Z1110,Z5960,Z1110,Z1110⟩,⟨(R u57 Z2102 57),(R Z7355 u28 28),(R u57 Z2102 57),(R u57 Z2102 57)⟩,Z3528⟩,⟨⟨Z387,(R (R (R (R Z5183 u51 51) u53 53) u84 84) u117 117),Z387,Z387⟩,⟨Z1484,Z6240,Z1484,Z1484⟩,(R (R Z2452 u107 107) u127 127),Z3829⟩,⟨⟨Z635,Z5513,Z635,Z635⟩,⟨Z1737,(R Z6552 u28 28),Z1737,Z1737⟩,(R u62 Z2792 62),Z4203⟩,⟨⟨(R u1 Z823 1),(R (R (R Z5713 u53 53) u106 106) u117 117),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R (R Z1895 u39 39) u53 53),(R Z6846 u28 28),(R (R Z1895 u39 39) u53 53),(R (R Z1895 u39 39) u53 53)⟩,(R u126 Z3210 126),Z4666⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R (R Z4695 u51 51) u53 53) u117 117),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u65 Z845 65),Z5730,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1908,Z6861,Z1908,Z1908⟩,(R u126 Z3302 126)⟩,⟨⟨(R Z190 u84 84),(R Z5014 u106 106),(R Z190 u84 84),(R Z190 u84 84)⟩,⟨Z1119,Z5976,Z1119,Z1119⟩,⟨(R Z2161 u46 46),(R Z7490 u24 24),(R Z2161 u46 46),(R Z2161 u46 46)⟩,Z3566⟩,⟨⟨(R u65 Z418 65),(R Z5200 u90 90),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1497,(R Z6256 u28 28),Z1497,Z1497⟩,(R u80 Z2484 80),Z3859⟩,⟨⟨Z649,(R Z5543 u106 106),Z649,Z649⟩,⟨Z1751,Z6580,Z1751,Z1751⟩,(R u56 (R u55 Z2884 55) 56),(R (R Z4239 u53 53) u117 117)⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R (R Z4795 u53 53) u90 90) u117 117),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z909,(R Z5772 u106 106),Z909,Z909⟩,⟨Z1954,Z6979,Z1954,Z1954⟩,Z3352⟩,⟨⟨Z272,(R Z5065 u84 84),Z272,Z272⟩,⟨(R Z1229 u84 84),Z6018,(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨(R u44 Z2254 44),(R Z7589 u28 28),(R u44 Z2254 44),(R u44 Z2254 44)⟩,Z3620⟩,⟨⟨Z464,(R Z5279 u107 107),Z464,Z464⟩,⟨Z1582,Z6392,Z1582,Z1582⟩,Z2582,Z3882⟩,⟨⟨(R u80 Z691 80),(R (R Z5594 u53 53) u117 117),(R u80 Z691 80),(R u80 Z691 80)⟩,⟨Z1814,Z6656,Z1814,Z1814⟩,(R u121 Z2958 121),(R (R Z4408 u53 53) u117 117)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4849 u106 106),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z974,(R (R (R (R Z5807 u51 51) u53 53) u107 107) u117 117),Z974,Z974⟩,⟨Z1976,(R Z7119 u24 24),Z1976,Z1976⟩,Z3413⟩,⟨⟨(R u71 Z320 71),(R Z5125 u84 84),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u91 Z1369 91),Z6084,(R u91 Z1369 91),(R u91 Z1369 91)⟩,⟨(R (R Z2316 u46 46) u61 61),(R Z7702 u24 24),(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,Z3675⟩,⟨⟨(R Z541 u107 107),(R (R Z5343 u90 90) u107 107),(R Z541 u107 107),(R Z541 u107 107)⟩,⟨(R u80 Z1649 80),Z6460,(R u80 Z1649 80),(R u80 Z1649 80)⟩,(R Z2661 u119 119),(R Z4030 u51 51)⟩,⟨⟨(R u71 Z745 71),(R (R Z5648 u53 53) u117 117),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1831,Z6751,Z1831,Z1831⟩,(R u121 Z3046 121),(R Z4536 u51 51)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R Z4879 u53 53) u117 117),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1076,(R (R (R Z5853 u51 51) u53 53) u117 117),Z1076,Z1076⟩,⟨Z2069,(R Z7245 u24 24),Z2069,Z2069⟩,Z3458⟩,⟨⟨(R u7 Z341 7),(R (R Z5158 u84 84) u107 107),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u91 Z1430 91),Z6188,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨(R u126 Z2394 126),(R Z7760 u28 28),(R u126 Z2394 126),(R u126 Z2394 126)⟩,Z3754⟩,⟨⟨(R Z596 u108 108),(R (R (R (R Z5386 u53 53) u90 90) u107 107) u117 117),(R Z596 u108 108),(R Z596 u108 108)⟩,⟨(R u65 Z1698 65),(R Z6516 u24 24),(R u65 Z1698 65),(R u65 Z1698 65)⟩,Z2706,(R (R Z4152 u84 84) u106 106)⟩,⟨⟨(R u80 Z802 80),Z5685,(R u80 Z802 80),(R u80 Z802 80)⟩,⟨Z1860,(R (R Z6829 u24 24) u28 28),Z1860,Z1860⟩,(R u126 Z3198 126),(R Z4614 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R Z4716 u53 53) u117 117),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u65 Z853 65),(R (R Z5753 u106 106) u107 107),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R Z1922 u117 117),Z6875,(R Z1922 u117 117),(R Z1922 u117 117)⟩,Z3317⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R Z5023 u107 107),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1126,(R Z5988 u24 24),Z1126,Z1126⟩,⟨Z2207,(R Z7513 u24 24),Z2207,Z2207⟩,Z3593⟩,⟨⟨(R u65 Z427 65),(R (R Z5243 u53 53) u117 117),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u126 Z1535 126),Z6356,(R u126 Z1535 126),(R u126 Z1535 126)⟩,(R u80 Z2495 80),Z3864⟩,⟨⟨Z657,(R (R (R Z5555 u53 53) u107 107) u117 117),Z657,Z657⟩,⟨(R Z1760 u106 106),Z6602,(R Z1760 u106 106),(R Z1760 u106 106)⟩,(R u57 Z2946 57),(R (R Z4275 u90 90) u106 106)⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4819,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R (R Z914 u84 84) u90 90),(R (R (R (R Z5779 u51 51) u53 53) u106 106) u117 117),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨Z1960,(R Z6996 u28 28),Z1960,Z1960⟩,Z3372⟩,⟨⟨Z291,(R (R Z5082 u84 84) u90 90),Z291,Z291⟩,⟨(R (R Z1234 u84 84) u120 120),Z6036,(R (R Z1234 u84 84) u120 120),(R (R Z1234 u84 84) u120 120)⟩,⟨(R u44 Z2258 44),(R Z7594 u28 28),(R u44 Z2258 44),(R u44 Z2258 44)⟩,Z3637⟩,⟨⟨(R Z488 u106 106),Z5286,(R Z488 u106 106),(R Z488 u106 106)⟩,⟨Z1606,(R Z6408 u24 24),Z1606,Z1606⟩,Z2599,(R Z3978 u84 84)⟩,⟨⟨Z705,(R Z5603 u51 51),Z705,Z705⟩,⟨Z1818,Z6677,Z1818,Z1818⟩,(R u121 Z2962 121),(R Z4430 u106 106)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4861 u106 106),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1023,(R (R Z5819 u53 53) u117 117),Z1023,Z1023⟩,⟨(R u71 Z2016 71),(R Z7135 u28 28),(R u71 Z2016 71),(R u71 Z2016 71)⟩,Z3422⟩,⟨⟨(R u71 Z325 71),(R Z5132 u84 84),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u91 Z1376 91),Z6108,(R u91 Z1376 91),(R u91 Z1376 91)⟩,⟨Z2334,(R Z7715 u24 24),Z2334,Z2334⟩,Z3691⟩,⟨⟨(R u44 Z555 44),(R Z5352 u90 90),(R u44 Z555 44),(R u44 Z555 44)⟩,⟨Z1654,Z6484,Z1654,Z1654⟩,(R Z2665 u119 119),(R Z4082 u106 106)⟩,⟨⟨(R u71 Z751 71),(R (R Z5663 u106 106) u107 107),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u44 Z1835 44),Z6757,(R u44 Z1835 44),(R u44 Z1835 44)⟩,(R (R Z3093 u28 28) u64 64),(R Z4562 u106 106)⟩⟩,⟨⟨⟨Z158,(R Z4889 u51 51),Z158,Z158⟩,⟨(R (R Z1100 u24 24) u30 30),Z5878,(R (R Z1100 u24 24) u30 30),(R (R Z1100 u24 24) u30 30)⟩,⟨(R Z2079 u120 120),(R Z7255 u28 28),(R Z2079 u120 120),(R Z2079 u120 120)⟩,Z3505⟩,⟨⟨(R u71 Z364 71),(R Z5165 u84 84),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1461,Z6200,Z1461,Z1461⟩,⟨(R u63 Z2407 63),Z7777,(R u63 Z2407 63),(R u63 Z2407 63)⟩,Z3762⟩,⟨⟨Z615,(R Z5395 u90 90),Z615,Z615⟩,⟨(R u65 Z1704 65),(R Z6528 u24 24),(R u65 Z1704 65),(R u65 Z1704 65)⟩,(R (R Z2718 u84 84) u120 120),(R Z4166 u84 84)⟩,⟨⟨(R u80 Z807 80),(R (R Z5694 u53 53) u117 117),(R u80 Z807 80),(R u80 Z807 80)⟩,⟨(R Z1868 u108 108),(R Z6834 u24 24),(R Z1868 u108 108),(R Z1868 u108 108)⟩,(R u126 Z3202 126),(R (R Z4636 u53 53) u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4749,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z864,(R (R Z5759 u106 106) u107 107),Z864,Z864⟩,⟨Z1927,Z6923,Z1927,Z1927⟩,Z3322⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R Z5031 u51 51),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u71 Z1161 71),Z5996,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u44 Z2246 44),(R Z7526 u28 28),(R u44 Z2246 44),(R u44 Z2246 44)⟩,Z3610⟩,⟨⟨Z436,Z5256,Z436,Z436⟩,⟨(R u126 Z1546 126),(R Z6364 u28 28),(R u126 Z1546 126),(R u126 Z1546 126)⟩,(R u121 Z2541 121),Z3874⟩,⟨⟨(R (R (R Z678 u16 16) u30 30) u46 46),Z5566,(R (R (R Z678 u16 16) u30 30) u46 46),(R (R (R Z678 u16 16) u30 30) u46 46)⟩,⟨(R Z1764 u106 106),Z6633,(R Z1764 u106 106),(R Z1764 u106 106)⟩,(R u121 Z2950 121),(R Z4306 u90 90)⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4827,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R (R Z938 u23 23) u27 27),(R (R (R Z5792 u53 53) u107 107) u117 117),(R (R Z938 u23 23) u27 27),(R (R Z938 u23 23) u27 27)⟩,⟨Z1966,Z7039,Z1966,Z1966⟩,Z3380⟩,⟨⟨Z295,(R Z5107 u84 84),Z295,Z295⟩,⟨(R u121 (R u91 Z1277 91) 121),Z6056,(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩,⟨(R u44 Z2262 44),(R Z7636 u24 24),(R u44 Z2262 44),(R u44 Z2262 44)⟩,Z3645⟩,⟨⟨(R (R Z492 u90 90) u106 106),Z5296,(R (R Z492 u90 90) u106 106),(R (R Z492 u90 90) u106 106)⟩,⟨(R u80 Z1635 80),Z6416,(R u80 Z1635 80),(R u80 Z1635 80)⟩,Z2610,Z3994⟩,⟨⟨(R u7 Z722 7),(R (R (R Z5621 u53 53) u107 107) u117 117),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1822,Z6731,Z1822,Z1822⟩,(R u62 (R u57 Z2970 57) 62),Z4462⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4868 u107 107),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R (R Z1049 u23 23) u53 53),Z5826,(R (R Z1049 u23 23) u53 53),(R (R Z1049 u23 23) u53 53)⟩,⟨(R u56 Z2042 56),Z7155,(R u56 Z2042 56),(R u56 Z2042 56)⟩,Z3430⟩,⟨⟨(R u71 Z329 71),(R (R (R Z5148 u84 84) u106 106) u107 107),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u91 Z1388 91),(R Z6126 u24 24),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2344,(R Z7741 u28 28),Z2344,Z2344⟩,Z3725⟩,⟨⟨Z575,(R (R (R Z5373 u90 90) u106 106) u107 107),Z575,Z575⟩,⟨(R u1 Z1668 1),(R Z6500 u24 24),(R u1 Z1668 1),(R u1 Z1668 1)⟩,(R u56 Z2679 56),Z4114⟩,⟨⟨(R u80 Z790 80),(R (R (R Z5668 u53 53) u106 106) u117 117),(R u80 Z790 80),(R u80 Z790 80)⟩,⟨Z1845,Z6772,Z1845,Z1845⟩,(R Z3120 u108 108),(R Z4582 u106 106)⟩⟩,⟨⟨⟨Z163,(R (R (R Z4917 u53 53) u84 84) u117 117),Z163,Z163⟩,⟨Z1105,Z5942,Z1105,Z1105⟩,⟨(R u57 Z2089 57),(R Z7322 u28 28),(R u57 Z2089 57),(R u57 Z2089 57)⟩,Z3522⟩,⟨⟨(R u80 (R u71 Z368 71) 80),(R Z5176 u84 84),(R u80 (R u71 Z368 71) 80),(R u80 (R u71 Z368 71) 80)⟩,⟨(R (R Z1472 u30 30) u61 61),Z6212,(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R Z2449 u107 107),Z7818,(R Z2449 u107 107),(R Z2449 u107 107)⟩,Z3780⟩,⟨⟨Z628,(R Z5406 u90 90),Z628,Z628⟩,⟨Z1734,(R Z6544 u28 28),Z1734,Z1734⟩,(R u62 (R u56 Z2787 56) 62),(R Z4182 u84 84)⟩,⟨⟨Z811,(R (R Z5703 u53 53) u117 117),Z811,Z811⟩,⟨Z1876,(R Z6841 u28 28),Z1876,Z1876⟩,(R u126 Z3206 126),(R (R Z4658 u53 53) u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4761 u84 84),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z877,(R (R (R Z5764 u53 53) u106 106) u117 117),Z877,Z877⟩,⟨Z1943,(R Z6961 u28 28),Z1943,Z1943⟩,Z3333⟩,⟨⟨Z267,Z5045,Z267,Z267⟩,⟨(R u71 Z1172 71),Z6004,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u44 Z2250 44),(R (R Z7578 u24 24) u28 28),(R u44 Z2250 44),(R u44 Z2250 44)⟩,Z3615⟩,⟨⟨Z456,(R Z5270 u106 106),Z456,Z456⟩,⟨(R u63 Z1569 63),Z6376,(R u63 Z1569 63),(R u63 Z1569 63)⟩,(R Z2556 u117 117),Z3878⟩,⟨⟨(R u80 Z682 80),(R (R Z5582 u53 53) u117 117),(R u80 Z682 80),(R u80 Z682 80)⟩,⟨(R (R Z1790 u39 39) u51 51),Z6644,(R (R Z1790 u39 39) u51 51),(R (R Z1790 u39 39) u51 51)⟩,(R u121 Z2954 121),(R Z4382 u106 106)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4840 u107 107),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u91 Z958 91),(R (R (R Z5798 u53 53) u107 107) u117 117),(R u91 Z958 91),(R u91 Z958 91)⟩,⟨Z1972,Z7048,Z1972,Z1972⟩,Z3386⟩,⟨⟨(R u7 Z303 7),(R Z5113 u84 84),(R u7 Z303 7),(R u7 Z303 7)⟩,⟨(R (R Z1311 u28 28) u30 30),Z6068,(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨(R u44 Z2268 44),(R (R Z7692 u24 24) u28 28),(R u44 Z2268 44),(R u44 Z2268 44)⟩,Z3663⟩,⟨⟨(R Z517 u27 27),(R (R Z5308 u53 53) u117 117),(R Z517 u27 27),(R Z517 u27 27)⟩,⟨(R u80 Z1642 80),Z6440,(R u80 Z1642 80),(R u80 Z1642 80)⟩,Z2647,(R Z4010 u106 106)⟩,⟨⟨(R u80 (R u71 Z736 71) 80),(R (R Z5628 u53 53) u117 117),(R u80 (R u71 Z736 71) 80),(R u80 (R u71 Z736 71) 80)⟩,⟨(R u44 Z1826 44),Z6740,(R u44 Z1826 44),(R u44 Z1826 44)⟩,(R u126 (R u121 Z2996 121) 126),(R Z4514 u106 106)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R (R Z4872 u53 53) u107 107) u117 117),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R Z1072 u117 117),(R (R Z5839 u53 53) u117 117),(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨Z2057,(R (R Z7238 u24 24) u28 28),Z2057,Z2057⟩,Z3451⟩,⟨⟨(R u71 Z333 71),(R (R (R Z5152 u51 51) u84 84) u106 106),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u91 Z1392 91),Z6152,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨(R u126 Z2382 126),(R Z7751 u28 28),(R u126 Z2382 126),(R u126 Z2382 126)⟩,Z3739⟩,⟨⟨(R u80 Z583 80),(R (R Z5380 u90 90) u106 106),(R u80 Z583 80),(R u80 Z583 80)⟩,⟨(R u65 Z1689 65),(R Z6508 u24 24),(R u65 Z1689 65),(R u65 Z1689 65)⟩,(R u56 Z2685 56),(R Z4140 u84 84)⟩,⟨⟨(R u80 Z797 80),(R (R (R Z5676 u53 53) u107 107) u117 117),(R u80 Z797 80),(R u80 Z797 80)⟩,⟨Z1851,(R Z6807 u24 24),Z1851,Z1851⟩,(R u126 (R u121 Z3157 121) 126),(R Z4598 u107 107)⟩⟩,⟨⟨⟨Z182,Z4971,Z182,Z182⟩,⟨Z1114,Z5962,Z1114,Z1114⟩,⟨(R u121 Z2126 121),(R Z7357 u28 28),(R u121 Z2126 121),(R u121 Z2126 121)⟩,Z3531⟩,⟨⟨(R u1 Z389 1),(R (R Z5185 u51 51) u84 84),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1485,Z6244,Z1485,Z1485⟩,(R (R Z2453 u107 107) u127 127),Z3830⟩,⟨⟨Z641,(R Z5522 u106 106),Z641,Z641⟩,⟨Z1738,(R Z6560 u28 28),Z1738,Z1738⟩,(R u126 Z2815 126),Z4211⟩,⟨⟨(R u1 Z828 1),(R Z5715 u106 106),(R u1 Z828 1),(R u1 Z828 1)⟩,⟨(R (R Z1897 u39 39) u53 53),Z6849,(R (R Z1897 u39 39) u53 53),(R (R Z1897 u39 39) u53 53)⟩,(R u63 (R u55 Z3228 55) 63),Z4668⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z4704 u51 51),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u65 Z847 65),(R (R Z5734 u53 53) u117 117),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1919,Z6864,Z1919,Z1919⟩,(R u126 Z3303 126)⟩,⟨⟨(R Z192 u84 84),(R (R (R Z5017 u53 53) u106 106) u117 117),(R Z192 u84 84),(R Z192 u84 84)⟩,⟨Z1123,Z5980,Z1123,Z1123⟩,⟨(R u44 Z2194 44),(R Z7491 u28 28),(R u44 Z2194 44),(R u44 Z2194 44)⟩,Z3570⟩,⟨⟨(R u65 Z421 65),(R (R (R Z5204 u53 53) u90 90) u117 117),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1498,Z6260,Z1498,Z1498⟩,Z2488,Z3860⟩,⟨⟨Z650,(R Z5544 u106 106),Z650,Z650⟩,⟨Z1754,Z6584,Z1754,Z1754⟩,(R u56 Z2890 56),(R Z4259 u90 90)⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4797 u90 90),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R (R Z911 u84 84) u90 90),(R (R Z5774 u51 51) u106 106),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z1955,(R Z6983 u24 24),Z1955,Z1955⟩,Z3353⟩,⟨⟨Z288,(R (R (R Z5069 u53 53) u84 84) u117 117),Z288,Z288⟩,⟨(R (R Z1230 u84 84) u120 120),Z6020,(R (R Z1230 u84 84) u120 120),(R (R Z1230 u84 84) u120 120)⟩,⟨(R u44 Z2255 44),(R Z7590 u28 28),(R u44 Z2255 44),(R u44 Z2255 44)⟩,Z3632⟩,⟨⟨Z467,(R (R (R Z5281 u53 53) u107 107) u117 117),Z467,Z467⟩,⟨(R u91 Z1590 91),Z6394,(R u91 Z1590 91),(R u91 Z1590 91)⟩,Z2586,Z3885⟩,⟨⟨(R u80 Z692 80),(R Z5598 u106 106),(R u80 Z692 80),(R u80 Z692 80)⟩,⟨(R Z1815 u107 107),Z6661,(R Z1815 u107 107),(R Z1815 u107 107)⟩,(R u121 Z2959 121),Z4414⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4851,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z980,(R (R (R Z5812 u53 53) u107 107) u117 117),Z980,Z980⟩,⟨(R u71 Z2007 71),(R Z7121 u24 24),(R u71 Z2007 71),(R u71 Z2007 71)⟩,Z3415⟩,⟨⟨(R u71 Z321 71),(R (R Z5128 u84 84) u106 106),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u91 Z1372 91),Z6092,(R u91 Z1372 91),(R u91 Z1372 91)⟩,⟨(R (R Z2318 u46 46) u61 61),(R Z7705 u24 24),(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,Z3677⟩,⟨⟨Z546,(R Z5344 u90 90),Z546,Z546⟩,⟨Z1650,Z6468,Z1650,Z1650⟩,(R Z2662 u119 119),Z4042⟩,⟨⟨(R u71 Z746 71),(R Z5653 u106 106),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u44 Z1832 44),(R Z6753 u24 24),(R u44 Z1832 44),(R u44 Z1832 44)⟩,(R u121 (R u91 Z3048 91) 121),(R (R Z4539 u53 53) u117 117)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4881,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1082,(R Z5855 u51 51),Z1082,Z1082⟩,⟨Z2071,(R Z7246 u24 24),Z2071,Z2071⟩,Z3498⟩,⟨⟨(R u71 Z361 71),(R (R Z5159 u84 84) u107 107),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1439,(R Z6190 u24 24),Z1439,Z1439⟩,⟨Z2401,(R Z7761 u28 28),Z2401,Z2401⟩,Z3756⟩,⟨⟨Z599,(R (R Z5388 u90 90) u107 107),Z599,Z599⟩,⟨(R u65 Z1700 65),(R Z6522 u24 24),(R u65 Z1700 65),(R u65 Z1700 65)⟩,(R (R Z2714 u84 84) u120 120),(R (R Z4154 u84 84) u107 107)⟩,⟨⟨(R u80 Z803 80),(R (R Z5689 u53 53) u117 117),(R u80 Z803 80),(R u80 Z803 80)⟩,⟨Z1863,(R Z6831 u24 24),Z1863,Z1863⟩,(R u126 Z3199 126),(R Z4616 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4741 u106 106),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u65 Z854 65),(R (R Z5754 u106 106) u107 107),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R Z1923 u117 117),Z6876,(R Z1923 u117 117),(R Z1923 u117 117)⟩,Z3318⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R (R (R Z5025 u53 53) u107 107) u117 117),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1127,(R Z5990 u28 28),Z1127,Z1127⟩,⟨(R u44 Z2243 44),(R Z7515 u24 24),(R u44 Z2243 44),(R u44 Z2243 44)⟩,Z3594⟩,⟨⟨(R u65 Z428 65),(R Z5248 u106 106),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u126 Z1536 126),(R Z6358 u24 24),(R u126 Z1536 126),(R u126 Z1536 126)⟩,(R u80 Z2500 80),Z3866⟩,⟨⟨(R (R (R Z675 u16 16) u30 30) u46 46),(R Z5561 u51 51),(R (R (R Z675 u16 16) u30 30) u46 46),(R (R (R Z675 u16 16) u30 30) u46 46)⟩,⟨Z1761,Z6604,Z1761,Z1761⟩,(R u57 Z2947 57),(R (R Z4278 u90 90) u107 107)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4821 u51 51),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z915 u90 90),(R (R (R Z5784 u53 53) u106 106) u117 117),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨Z1961,(R Z6999 u28 28),Z1961,Z1961⟩,Z3373⟩,⟨⟨Z292,(R (R (R Z5083 u51 51) u84 84) u90 90),Z292,Z292⟩,⟨(R u57 Z1242 57),Z6046,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u44 Z2259 44),(R Z7595 u28 28),(R u44 Z2259 44),(R u44 Z2259 44)⟩,Z3641⟩,⟨⟨(R (R Z489 u90 90) u106 106),(R (R Z5288 u53 53) u117 117),(R (R Z489 u90 90) u106 106),(R (R Z489 u90 90) u106 106)⟩,⟨(R (R (R (R Z1628 u24 24) u28 28) u30 30) u64 64),(R Z6409 u28 28),(R (R (R (R Z1628 u24 24) u28 28) u30 30) u64 64),(R (R (R (R Z1628 u24 24) u28 28) u30 30) u64 64)⟩,Z2602,(R Z3980 u84 84)⟩,⟨⟨(R u7 Z716 7),(R (R (R Z5613 u53 53) u106 106) u117 117),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1819,Z6680,Z1819,Z1819⟩,(R u121 Z2963 121),(R Z4434 u107 107)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4862 u106 106),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z1044 u23 23),Z5821,(R Z1044 u23 23),(R Z1044 u23 23)⟩,⟨(R u71 Z2018 71),Z7140,(R u71 Z2018 71),(R u71 Z2018 71)⟩,Z3424⟩,⟨⟨(R u71 Z326 71),(R Z5136 u84 84),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u91 Z1379 91),Z6114,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2336,(R Z7716 u24 24),Z2336,Z2336⟩,Z3696⟩,⟨⟨(R u44 Z561 44),(R (R Z5353 u90 90) u106 106),(R u44 Z561 44),(R u44 Z561 44)⟩,⟨Z1659,(R (R Z6494 u24 24) u28 28),Z1659,Z1659⟩,Z2666,(R Z4086 u107 107)⟩,⟨⟨(R u80 Z785 80),(R Z5664 u106 106),(R u80 Z785 80),(R u80 Z785 80)⟩,⟨(R u44 Z1836 44),Z6759,(R u44 Z1836 44),(R u44 Z1836 44)⟩,Z3115,(R Z4566 u106 106)⟩⟩,⟨⟨⟨Z160,(R (R Z4899 u53 53) u117 117),Z160,Z160⟩,⟨(R Z1101 u30 30),Z5898,(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨(R Z2080 u120 120),Z7273,(R Z2080 u120 120),(R Z2080 u120 120)⟩,Z3512⟩,⟨⟨(R u80 (R u71 Z365 71) 80),(R (R (R Z5168 u53 53) u84 84) u117 117),(R u80 (R u71 Z365 71) 80),(R u80 (R u71 Z365 71) 80)⟩,⟨Z1464,Z6202,Z1464,Z1464⟩,⟨(R u63 Z2413 63),Z7798,(R u63 Z2413 63),(R u63 Z2413 63)⟩,Z3763⟩,⟨⟨Z620,(R (R (R Z5399 u53 53) u90 90) u117 117),Z620,Z620⟩,⟨Z1712,(R Z6536 u28 28),Z1712,Z1712⟩,Z2772,(R (R Z4170 u51 51) u84 84)⟩,⟨⟨(R u80 Z808 80),Z5696,(R u80 Z808 80),(R u80 Z808 80)⟩,⟨(R Z1869 u108 108),(R Z6836 u24 24),(R Z1869 u108 108),(R Z1869 u108 108)⟩,(R u126 Z3203 126),Z4650⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4756 u84 84),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z866,(R Z5761 u106 106),Z866,Z866⟩,⟨Z1928,Z6926,Z1928,Z1928⟩,Z3325⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R (R Z5032 u53 53) u117 117),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u71 Z1163 71),Z5998,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u44 Z2247 44),(R Z7529 u28 28),(R u44 Z2247 44),(R u44 Z2247 44)⟩,Z3611⟩,⟨⟨Z440,(R (R Z5264 u53 53) u117 117),Z440,Z440⟩,⟨(R Z1547 u90 90),Z6368,(R Z1547 u90 90),(R Z1547 u90 90)⟩,(R u121 Z2542 121),Z3875⟩,⟨⟨(R u80 Z679 80),(R (R Z5568 u53 53) u117 117),(R u80 Z679 80),(R u80 Z679 80)⟩,⟨Z1765,Z6636,Z1765,Z1765⟩,(R u121 Z2951 121),Z4371⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4830,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R (R Z940 u23 23) u51 51),(R Z5794 u107 107),(R (R Z940 u23 23) u51 51),(R (R Z940 u23 23) u51 51)⟩,⟨Z1968,Z7040,Z1968,Z1968⟩,Z3382⟩,⟨⟨Z296,(R Z5108 u84 84),Z296,Z296⟩,⟨(R u121 Z1279 121),(R Z6058 u24 24),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u44 Z2264 44),(R Z7647 u28 28),(R u44 Z2264 44),(R u44 Z2264 44)⟩,Z3647⟩,⟨⟨Z493,(R (R Z5299 u53 53) u117 117),Z493,Z493⟩,⟨Z1637,Z6424,Z1637,Z1637⟩,Z2611,Z3995⟩,⟨⟨(R u7 Z723 7),Z5625,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u44 Z1823 44),Z6735,(R u44 Z1823 44),(R u44 Z1823 44)⟩,(R u62 (R u57 Z2971 57) 62),(R Z4478 u107 107)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4869 u107 107),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1051,(R (R (R Z5828 u51 51) u53 53) u117 117),Z1051,Z1051⟩,⟨(R u56 Z2044 56),(R Z7204 u24 24),(R u56 Z2044 56),(R u56 Z2044 56)⟩,Z3441⟩,⟨⟨(R u71 Z330 71),(R (R Z5149 u84 84) u106 106),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u91 Z1389 91),(R Z6130 u28 28),(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2345,(R Z7743 u28 28),Z2345,Z2345⟩,Z3729⟩,⟨⟨(R u80 Z577 80),(R (R Z5374 u90 90) u106 106),(R u80 Z577 80),(R u80 Z577 80)⟩,⟨(R u1 Z1672 1),(R Z6502 u24 24),(R u1 Z1672 1),(R u1 Z1672 1)⟩,Z2681,(R Z4124 u84 84)⟩,⟨⟨(R u80 Z791 80),(R Z5670 u106 106),(R u80 Z791 80),(R u80 Z791 80)⟩,⟨Z1847,(R Z6795 u24 24),Z1847,Z1847⟩,(R Z3121 u108 108),(R Z4584 u106 106)⟩⟩,⟨⟨⟨Z164,(R Z4919 u84 84),Z164,Z164⟩,⟨Z1106,Z5956,Z1106,Z1106⟩,⟨(R u57 Z2095 57),Z7338,(R u57 Z2095 57),(R u57 Z2095 57)⟩,Z3524⟩,⟨⟨(R u80 (R u71 Z369 71) 80),(R (R Z5178 u51 51) u84 84),(R u80 (R u71 Z369 71) 80),(R u80 (R u71 Z369 71) 80)⟩,⟨Z1476,Z6216,Z1476,Z1476⟩,⟨(R (R Z2450 u107 107) u127 127),Z7824,(R (R Z2450 u107 107) u127 127),(R (R Z2450 u107 107) u127 127)⟩,Z3783⟩,⟨⟨Z631,(R (R (R (R Z5408 u51 51) u53 53) u90 90) u117 117),Z631,Z631⟩,⟨Z1735,(R Z6548 u28 28),Z1735,Z1735⟩,(R u62 Z2789 62),(R Z4191 u90 90)⟩,⟨⟨(R u1 Z814 1),(R Z5709 u106 106),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R Z1893 u39 39),(R Z6843 u28 28),(R Z1893 u39 39),(R Z1893 u39 39)⟩,(R u126 Z3207 126),(R (R Z4659 u53 53) u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R (R Z4764 u53 53) u84 84) u117 117),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z879,(R Z5766 u106 106),Z879,Z879⟩,⟨(R Z1948 u46 46),(R Z6972 u28 28),(R Z1948 u46 46),(R Z1948 u46 46)⟩,Z3335⟩,⟨⟨Z268,(R (R (R Z5047 u51 51) u53 53) u117 117),Z268,Z268⟩,⟨(R Z1177 u119 119),Z6008,(R Z1177 u119 119),(R Z1177 u119 119)⟩,⟨(R u44 Z2251 44),(R Z7581 u24 24),(R u44 Z2251 44),(R u44 Z2251 44)⟩,Z3616⟩,⟨⟨Z459,(R (R (R Z5273 u53 53) u106 106) u117 117),Z459,Z459⟩,⟨(R (R Z1574 u23 23) u27 27),Z6380,(R (R Z1574 u23 23) u27 27),(R (R Z1574 u23 23) u27 27)⟩,Z2560,Z3879⟩,⟨⟨Z683,Z5587,Z683,Z683⟩,⟨(R (R Z1791 u39 39) u51 51),Z6646,(R (R Z1791 u39 39) u51 51),(R (R Z1791 u39 39) u51 51)⟩,(R u121 Z2955 121),(R Z4383 u106 106)⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4842,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u91 Z961 91),(R Z5800 u107 107),(R u91 Z961 91),(R u91 Z961 91)⟩,⟨Z1973,(R Z7084 u24 24),Z1973,Z1973⟩,Z3388⟩,⟨⟨(R (R (R u7 Z317 7) u23 23) u39 39),(R Z5119 u84 84),(R (R (R u7 Z317 7) u23 23) u39 39),(R (R (R u7 Z317 7) u23 23) u39 39)⟩,⟨(R Z1312 u28 28),Z6076,(R Z1312 u28 28),(R Z1312 u28 28)⟩,⟨Z2295,(R (R Z7694 u24 24) u28 28),Z2295,Z2295⟩,Z3665⟩,⟨⟨(R Z518 u27 27),(R Z5332 u90 90),(R Z518 u27 27),(R Z518 u27 27)⟩,⟨Z1643,(R Z6450 u24 24),Z1643,Z1643⟩,Z2649,(R Z4014 u107 107)⟩,⟨⟨(R u80 (R u71 Z739 71) 80),Z5630,(R u80 (R u71 Z739 71) 80),(R u80 (R u71 Z739 71) 80)⟩,⟨(R u44 Z1827 44),Z6741,(R u44 Z1827 44),(R u44 Z1827 44)⟩,(R u63 (R u57 Z3019 57) 63),(R Z4519 u107 107)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4874 u107 107),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R Z1073 u117 117),Z5841,(R Z1073 u117 117),(R Z1073 u117 117)⟩,⟨Z2058,(R Z7239 u24 24),Z2058,Z2058⟩,Z3452⟩,⟨⟨Z334,(R (R (R (R Z5153 u53 53) u84 84) u106 106) u117 117),Z334,Z334⟩,⟨(R u91 Z1393 91),Z6158,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R u126 Z2384 126),(R Z7752 u28 28),(R u126 Z2384 126),(R u126 Z2384 126)⟩,Z3750⟩,⟨⟨(R u80 Z584 80),(R (R Z5382 u90 90) u107 107),(R u80 Z584 80),(R u80 Z584 80)⟩,⟨(R u65 Z1692 65),(R Z6510 u24 24),(R u65 Z1692 65),(R u65 Z1692 65)⟩,Z2694,(R Z4142 u84 84)⟩,⟨⟨(R u80 Z798 80),(R Z5678 u107 107),(R u80 Z798 80),(R u80 Z798 80)⟩,⟨Z1854,(R Z6808 u28 28),Z1854,Z1854⟩,(R (R u62 (R (R (R Z3194 u30 30) u46 46) u61 61) 62) u64 64),(R (R Z4602 u51 51) u107 107)⟩⟩,⟨⟨⟨Z185,Z4983,Z185,Z185⟩,⟨Z1115,Z5964,Z1115,Z1115⟩,⟨(R u121 Z2128 121),(R Z7360 u28 28),(R u121 Z2128 121),(R u121 Z2128 121)⟩,Z3534⟩,⟨⟨(R u1 Z392 1),(R (R (R Z5188 u53 53) u84 84) u117 117),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1487,Z6248,Z1487,Z1487⟩,Z2454,Z3832⟩,⟨⟨Z644,Z5525,Z644,Z644⟩,⟨Z1741,(R Z6562 u28 28),Z1741,Z1741⟩,(R u126 Z2816 126),(R Z4215 u106 106)⟩,⟨⟨(R u1 Z830 1),(R (R (R Z5721 u53 53) u107 107) u117 117),(R u1 Z830 1),(R u1 Z830 1)⟩,⟨Z1898,Z6856,Z1898,Z1898⟩,(R u63 (R u55 Z3229 55) 63),(R (R Z4679 u53 53) u117 117)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R (R Z4714 u53 53) u117 117),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u65 Z849 65),Z5741,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R Z1920 u117 117),Z6866,(R Z1920 u117 117),(R Z1920 u117 117)⟩,(R u126 Z3306 126)⟩,⟨⟨Z194,(R Z5019 u106 106),Z194,Z194⟩,⟨Z1124,Z5984,Z1124,Z1124⟩,⟨(R u44 Z2196 44),(R Z7501 u24 24),(R u44 Z2196 44),(R u44 Z2196 44)⟩,Z3589⟩,⟨⟨(R u65 Z422 65),(R Z5206 u90 90),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1499,Z6272,Z1499,Z1499⟩,(R u80 Z2489 80),Z3861⟩,⟨⟨Z651,(R Z5549 u106 106),Z651,Z651⟩,⟨Z1757,Z6592,Z1757,Z1757⟩,(R (R u56 (R Z2904 u24 24) 56) u64 64),(R Z4263 u90 90)⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4816 u106 106),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R (R Z912 u84 84) u90 90),(R (R (R Z5775 u53 53) u106 106) u117 117),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨Z1957,(R Z6985 u24 24),Z1957,Z1957⟩,Z3355⟩,⟨⟨Z289,(R Z5071 u84 84),Z289,Z289⟩,⟨(R (R Z1231 u84 84) u120 120),Z6022,(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,⟨(R u44 Z2256 44),(R Z7591 u28 28),(R u44 Z2256 44),(R u44 Z2256 44)⟩,Z3633⟩,⟨⟨Z477,(R Z5283 u107 107),Z477,Z477⟩,⟨(R u91 Z1591 91),Z6404,(R u91 Z1591 91),(R u91 Z1591 91)⟩,Z2589,Z3886⟩,⟨⟨(R u80 Z693 80),Z5600,(R u80 Z693 80),(R u80 Z693 80)⟩,⟨(R Z1816 u107 107),Z6664,(R Z1816 u107 107),(R Z1816 u107 107)⟩,(R u121 Z2960 121),Z4422⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4859 u106 106) u107 107),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z986,Z5817,Z986,Z986⟩,⟨(R u71 Z2010 71),(R Z7130 u28 28),(R u71 Z2010 71),(R u71 Z2010 71)⟩,Z3417⟩,⟨⟨(R u71 Z322 71),(R (R Z5129 u84 84) u107 107),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u91 Z1373 91),Z6094,(R u91 Z1373 91),(R u91 Z1373 91)⟩,⟨(R (R Z2320 u46 46) u61 61),(R Z7709 u24 24),(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,Z3689⟩,⟨⟨Z548,(R (R (R Z5348 u53 53) u90 90) u117 117),Z548,Z548⟩,⟨(R u80 Z1651 80),Z6472,(R u80 Z1651 80),(R u80 Z1651 80)⟩,Z2663,Z4054⟩,⟨⟨(R u71 Z748 71),Z5655,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u44 Z1833 44),(R Z6754 u28 28),(R u44 Z1833 44),(R u44 Z1833 44)⟩,(R u121 (R u91 Z3059 91) 121),Z4546⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R Z4885 u53 53) u117 117),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R (R Z1097 u24 24) u30 30),(R (R Z5858 u53 53) u117 117),(R (R Z1097 u24 24) u30 30),(R (R Z1097 u24 24) u30 30)⟩,⟨(R Z2077 u120 120),(R Z7250 u28 28),(R Z2077 u120 120),(R Z2077 u120 120)⟩,Z3500⟩,⟨⟨(R u80 (R u71 Z362 71) 80),(R (R (R Z5160 u51 51) u84 84) u107 107),(R u80 (R u71 Z362 71) 80),(R u80 (R u71 Z362 71) 80)⟩,⟨(R (R Z1446 u84 84) u90 90),(R Z6194 u28 28),(R (R Z1446 u84 84) u90 90),(R (R Z1446 u84 84) u90 90)⟩,⟨Z2402,(R Z7766 u28 28),Z2402,Z2402⟩,Z3757⟩,⟨⟨Z606,(R (R Z5392 u51 51) u90 90),Z606,Z606⟩,⟨(R u65 Z1701 65),(R Z6524 u24 24),(R u65 Z1701 65),(R u65 Z1701 65)⟩,(R Z2716 u84 84),(R (R Z4156 u84 84) u107 107)⟩,⟨⟨(R u80 Z805 80),Z5691,(R u80 Z805 80),(R u80 Z805 80)⟩,⟨(R Z1865 u108 108),(R Z6832 u24 24),(R Z1865 u108 108),(R Z1865 u108 108)⟩,(R u126 Z3200 126),(R Z4630 u51 51)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4742 u107 107),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u65 Z856 65),(R (R Z5755 u106 106) u107 107),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1924,Z6920,Z1924,Z1924⟩,Z3319⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R Z5027 u107 107),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1128,(R Z5992 u28 28),Z1128,Z1128⟩,⟨(R u44 Z2244 44),(R Z7516 u24 24),(R u44 Z2244 44),(R u44 Z2244 44)⟩,Z3596⟩,⟨⟨(R u65 Z430 65),Z5251,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u126 Z1541 126),(R Z6360 u24 24),(R u126 Z1541 126),(R u126 Z1541 126)⟩,(R Z2501 u108 108),Z3868⟩,⟨⟨(R (R (R Z676 u16 16) u30 30) u46 46),(R (R Z5562 u53 53) u117 117),(R (R (R Z676 u16 16) u30 30) u46 46),(R (R (R Z676 u16 16) u30 30) u46 46)⟩,⟨(R Z1762 u106 106),Z6622,(R Z1762 u106 106),(R Z1762 u106 106)⟩,(R (R u57 Z2948 57) u61 61),(R Z4286 u90 90)⟩⟩,⟨⟨⟨Z35,(R (R Z4822 u53 53) u117 117),Z35,Z35⟩,⟨(R (R Z916 u84 84) u90 90),(R Z5789 u107 107),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨Z1962,Z7003,Z1962,Z1962⟩,Z3375⟩,⟨⟨Z293,(R (R (R (R Z5084 u53 53) u84 84) u90 90) u117 117),Z293,Z293⟩,⟨(R u121 (R u91 Z1274 91) 121),Z6048,(R u121 (R u91 Z1274 91) 121),(R u121 (R u91 Z1274 91) 121)⟩,⟨(R u44 Z2260 44),Z7613,(R u44 Z2260 44),(R u44 Z2260 44)⟩,Z3642⟩,⟨⟨(R (R Z490 u90 90) u106 106),Z5290,(R (R Z490 u90 90) u106 106),(R (R Z490 u90 90) u106 106)⟩,⟨(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64),(R Z6410 u28 28),(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64)⟩,Z2607,Z3983⟩,⟨⟨(R u7 Z719 7),(R Z5615 u106 106),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u44 Z1820 44),Z6682,(R u44 Z1820 44),(R u44 Z1820 44)⟩,(R u121 Z2964 121),(R Z4450 u51 51)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R (R Z4864 u53 53) u106 106) u117 117),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R (R Z1046 u23 23) u53 53),(R Z5823 u51 51),(R (R Z1046 u23 23) u53 53),(R (R Z1046 u23 23) u53 53)⟩,⟨(R u71 Z2021 71),Z7145,(R u71 Z2021 71),(R u71 Z2021 71)⟩,Z3425⟩,⟨⟨(R u71 Z327 71),(R Z5140 u84 84),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u91 Z1384 91),Z6116,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2339,(R Z7721 u24 24),Z2339,Z2339⟩,Z3710⟩,⟨⟨(R u80 Z573 80),(R Z5356 u90 90),(R u80 Z573 80),(R u80 Z573 80)⟩,⟨(R u1 Z1663 1),(R (R Z6496 u24 24) u28 28),(R u1 Z1663 1),(R u1 Z1663 1)⟩,(R u56 Z2677 56),Z4098⟩,⟨⟨(R u80 Z787 80),(R Z5665 u106 106),(R u80 Z787 80),(R u80 Z787 80)⟩,⟨Z1837,Z6761,Z1837,Z1837⟩,(R Z3118 u108 108),(R (R Z4570 u51 51) u106 106)⟩⟩,⟨⟨⟨Z161,(R (R Z4911 u84 84) u106 106),Z161,Z161⟩,⟨(R (R Z1102 u24 24) u30 30),(R Z5910 u24 24),(R (R Z1102 u24 24) u30 30),(R (R Z1102 u24 24) u30 30)⟩,⟨(R Z2081 u120 120),Z7284,(R Z2081 u120 120),(R Z2081 u120 120)⟩,Z3519⟩,⟨⟨(R u71 Z366 71),(R (R Z5173 u51 51) u84 84),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R (R Z1470 u30 30) u61 61),Z6206,(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R Z2423 u39 39),Z7800,(R Z2423 u39 39),(R Z2423 u39 39)⟩,Z3776⟩,⟨⟨Z621,(R Z5401 u90 90),Z621,Z621⟩,⟨Z1723,(R Z6538 u28 28),Z1723,Z1723⟩,(R u62 (R u56 Z2783 56) 62),(R (R (R Z4174 u53 53) u84 84) u117 117)⟩,⟨⟨(R u80 Z809 80),(R (R (R Z5698 u51 51) u53 53) u117 117),(R u80 Z809 80),(R u80 Z809 80)⟩,⟨(R Z1870 u108 108),(R Z6837 u24 24),(R Z1870 u108 108),(R Z1870 u108 108)⟩,(R u126 Z3204 126),(R Z4654 u51 51)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4758 u84 84) u106 106),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z873,(R Z5762 u106 106),Z873,Z873⟩,⟨Z1931,Z6929,Z1931,Z1931⟩,Z3326⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z5034,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u71 Z1167 71),Z6000,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u44 Z2248 44),Z7547,(R u44 Z2248 44),(R u44 Z2248 44)⟩,Z3613⟩,⟨⟨Z452,(R (R Z5268 u106 106) u107 107),Z452,Z452⟩,⟨Z1553,Z6370,Z1553,Z1553⟩,(R u121 Z2547 121),Z3876⟩,⟨⟨(R u80 Z680 80),Z5570,(R u80 Z680 80),(R u80 Z680 80)⟩,⟨(R Z1787 u39 39),Z6641,(R Z1787 u39 39),(R Z1787 u39 39)⟩,(R u121 Z2952 121),Z4375⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4834 u53 53) u117 117),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R (R (R Z943 u23 23) u27 27) u51 51),(R Z5796 u107 107),(R (R (R Z943 u23 23) u27 27) u51 51),(R (R (R Z943 u23 23) u27 27) u51 51)⟩,⟨Z1969,(R Z7042 u24 24),Z1969,Z1969⟩,Z3384⟩,⟨⟨Z298,(R (R Z5110 u51 51) u84 84),Z298,Z298⟩,⟨(R u121 Z1280 121),(R Z6060 u24 24),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u44 Z2266 44),(R (R Z7689 u24 24) u28 28),(R u44 Z2266 44),(R u44 Z2266 44)⟩,Z3651⟩,⟨⟨(R Z514 u27 27),Z5301,(R Z514 u27 27),(R Z514 u27 27)⟩,⟨(R u80 Z1638 80),Z6428,(R u80 Z1638 80),(R u80 Z1638 80)⟩,Z2612,Z4002⟩,⟨⟨(R u7 Z725 7),Z5626,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1824,(R Z6737 u24 24),Z1824,Z1824⟩,(R u62 (R u57 Z2972 57) 62),Z4486⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4870 u107 107),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1054,(R (R Z5833 u53 53) u117 117),Z1054,Z1054⟩,⟨(R u56 Z2047 56),(R Z7216 u24 24),(R u56 Z2047 56),(R u56 Z2047 56)⟩,Z3443⟩,⟨⟨(R u71 Z331 71),(R (R Z5150 u84 84) u106 106),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u91 Z1390 91),(R Z6132 u28 28),(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2346,(R Z7746 u28 28),Z2346,Z2346⟩,Z3733⟩,⟨⟨(R u80 Z578 80),(R (R Z5375 u90 90) u106 106),(R u80 Z578 80),(R u80 Z578 80)⟩,⟨(R u1 Z1677 1),(R Z6504 u24 24),(R u1 Z1677 1),(R u1 Z1677 1)⟩,(R u56 Z2683 56),(R Z4135 u84 84)⟩,⟨⟨(R u80 Z795 80),(R Z5672 u107 107),(R u80 Z795 80),(R u80 Z795 80)⟩,⟨Z1848,(R Z6796 u28 28),Z1848,Z1848⟩,(R Z3123 u108 108),(R Z4590 u107 107)⟩⟩,⟨⟨⟨Z165,(R Z4944 u90 90),Z165,Z165⟩,⟨Z1108,Z5958,Z1108,Z1108⟩,⟨(R u57 Z2100 57),(R Z7348 u24 24),(R u57 Z2100 57),(R u57 Z2100 57)⟩,Z3527⟩,⟨⟨(R u71 Z370 71),(R Z5181 u84 84),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1481,Z6224,Z1481,Z1481⟩,⟨(R Z2451 u127 127),Z7825,(R Z2451 u127 127),(R Z2451 u127 127)⟩,Z3823⟩,⟨⟨Z632,(R (R (R Z5413 u53 53) u90 90) u117 117),Z632,Z632⟩,⟨Z1736,(R Z6550 u28 28),Z1736,Z1736⟩,(R u62 Z2790 62),Z4199⟩,⟨⟨(R u1 Z817 1),(R Z5711 u106 106),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R (R Z1894 u39 39) u53 53),(R Z6845 u28 28),(R (R Z1894 u39 39) u53 53),(R (R Z1894 u39 39) u53 53)⟩,(R u126 Z3208 126),(R (R Z4660 u53 53) u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z4780 u53 53) u117 117),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z882,(R Z5768 u106 106),Z882,Z882⟩,⟨(R Z1949 u46 46),Z6973,(R Z1949 u46 46),(R Z1949 u46 46)⟩,Z3341⟩,⟨⟨Z269,(R (R Z5052 u53 53) u117 117),Z269,Z269⟩,⟨Z1210,Z6010,Z1210,Z1210⟩,⟨(R u44 Z2252 44),(R Z7586 u24 24),(R u44 Z2252 44),(R u44 Z2252 44)⟩,Z3618⟩,⟨⟨Z461,(R Z5275 u106 106),Z461,Z461⟩,⟨(R u91 Z1580 91),Z6382,(R u91 Z1580 91),(R u91 Z1580 91)⟩,Z2576,Z3880⟩,⟨⟨(R u80 Z689 80),(R Z5588 u106 106),(R u80 Z689 80),(R u80 Z689 80)⟩,⟨Z1797,Z6653,Z1797,Z1797⟩,(R u121 Z2956 121),(R (R Z4405 u53 53) u117 117)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z4845 u53 53) u117 117),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R Z966 u84 84),(R (R (R Z5803 u53 53) u107 107) u117 117),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1974,(R Z7096 u24 24),Z1974,Z1974⟩,Z3390⟩,⟨⟨(R u71 Z318 71),(R (R Z5122 u51 51) u84 84),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R (R Z1314 u28 28) u30 30),Z6080,(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,⟨Z2310,(R (R Z7695 u24 24) u28 28),Z2310,Z2310⟩,Z3668⟩,⟨⟨(R Z519 u27 27),(R Z5333 u90 90),(R Z519 u27 27),(R Z519 u27 27)⟩,⟨(R u80 Z1644 80),(R Z6452 u24 24),(R u80 Z1644 80),(R u80 Z1644 80)⟩,Z2655,Z4022⟩,⟨⟨(R u80 (R u71 Z740 71) 80),(R (R Z5634 u53 53) u117 117),(R u80 (R u71 Z740 71) 80),(R u80 (R u71 Z740 71) 80)⟩,⟨Z1828,Z6743,Z1828,Z1828⟩,(R u57 Z3021 57),Z4527⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4876,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R Z1074 u117 117),(R (R (R Z5843 u51 51) u53 53) u117 117),(R Z1074 u117 117),(R Z1074 u117 117)⟩,⟨Z2061,(R Z7240 u24 24),Z2061,Z2061⟩,Z3454⟩,⟨⟨(R u7 Z335 7),(R (R Z5155 u84 84) u106 106),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u91 Z1426 91),Z6172,(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨(R u126 Z2388 126),(R Z7754 u28 28),(R u126 Z2388 126),(R u126 Z2388 126)⟩,Z3752⟩,⟨⟨Z586,(R (R Z5383 u90 90) u107 107),Z586,Z586⟩,⟨(R u65 Z1694 65),(R Z6512 u24 24),(R u65 Z1694 65),(R u65 Z1694 65)⟩,Z2695,(R (R Z4150 u84 84) u106 106)⟩,⟨⟨(R u80 Z799 80),Z5680,(R u80 Z799 80),(R u80 Z799 80)⟩,⟨Z1856,Z6811,Z1856,Z1856⟩,(R u126 Z3195 126),(R (R (R Z4606 u53 53) u107 107) u117 117)⟩⟩,⟨⟨⟨(R Z188 u84 84),(R Z4992 u106 106),(R Z188 u84 84),(R Z188 u84 84)⟩,⟨Z1116,Z5968,Z1116,Z1116⟩,⟨(R (R Z2131 u106 106) u107 107),Z7365,(R (R Z2131 u106 106) u107 107),(R (R Z2131 u106 106) u107 107)⟩,Z3563⟩,⟨⟨(R u1 Z398 1),(R (R Z5198 u90 90) u106 106),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1495,(R Z6252 u24 24),Z1495,Z1495⟩,(R u44 Z2459 44),Z3833⟩,⟨⟨Z646,(R (R Z5528 u53 53) u117 117),Z646,Z646⟩,⟨Z1744,Z6572,Z1744,Z1744⟩,(R u126 Z2818 126),(R Z4218 u107 107)⟩,⟨⟨(R u65 Z840 65),Z5725,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1899,Z6858,Z1899,Z1899⟩,(R u63 (R u55 Z3231 55) 63),(R (R Z4680 u53 53) u117 117)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p23294 ok23294)
