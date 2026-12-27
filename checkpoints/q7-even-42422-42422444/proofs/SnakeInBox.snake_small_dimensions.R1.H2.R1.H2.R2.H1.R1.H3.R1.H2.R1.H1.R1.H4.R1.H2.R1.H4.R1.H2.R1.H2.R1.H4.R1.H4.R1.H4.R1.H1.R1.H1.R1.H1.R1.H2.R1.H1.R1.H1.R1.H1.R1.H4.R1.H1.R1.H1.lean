import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1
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
private def s19641 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 137999715713060) (lf 155653) (lf 155653)) (node (lf 26941055131661) (lf 107764488273988) (lf 26941055131661) (lf 26941055131661)) (lf 48933972254741) (lf 3342673)) (node (node (lf 1695903) (lf 134706147819630) (lf 1695903) (lf 1695903)) (lf 136352328261784) (lf 15772475619) (lf 126454038577176)) (node (node (lf 101715094462601) (lf 7674728314962298044424) (lf 101715094462601) (lf 101715094462601)) (lf 11953868503918762827780) (lf 2007267) (lf 123158724870216)) (node (node (lf 1335331) (lf 936830091722801172) (lf 1335331) (lf 1335331)) (lf 59928820162635) (lf 3260681) (lf 1130485979237498892))) (node (node (node (lf 2483101701) (lf 137999849930790) (lf 2483101701) (lf 2483101701)) (node (lf 8707709974640019669132) (lf 114355115524166) (lf 8707709974640019669132) (lf 8707709974640019669132)) (lf 53332287332425) (lf 3424615)) (node (node (lf 14026940553) (lf 1130517869235929162) (lf 14026940553) (lf 14026940553)) (lf 12685107373) (lf 9076870068535266394278) (lf 116558702215196)) (node (node (lf 102265185853586) (lf 7231790286609372577804) (lf 102265185853586) (lf 102265185853586)) (lf 1468229558850879559) (lf 16712130791) (lf 126458065109076)) (node (node (lf 368677) (lf 828759099465662500) (lf 368677) (lf 368677)) (lf 936861435992506508) (lf 3162391) (lf 1130534357749841932))) (node (node (node (lf 13221666949) (lf 1130514568553513002) (lf 13221666949) (lf 13221666949)) (lf 11745452199) (lf 1558297154291384394) (lf 3473785)) (node (node (lf 7748434236364146507923) (lf 6124985639985762959368) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 864796144299262110) (lf 59930565173323) (lf 9150539918246993887276)) (node (node (lf 6375596055) (lf 828759097855049740) (lf 6375596055) (lf 6375596055)) (lf 57730333745221) (lf 25502253148) (lf 1103464381204840456)) (node (node (lf 3288653861) (lf 101166210400294) (lf 3288653861) (lf 3288653861)) (lf 14966989007) (lf 3391797) (lf 1130500273559961622))) (node (node (node (lf 9887797121270329483268) (lf 134701986283568) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 105564995960976) (lf 778319) (lf 85772107743256)) (node (node (lf 954848893111279748) (lf 747672310840082440) (lf 954848893111279748) (lf 954848893111279748)) (lf 17248559281) (lf 15906480301) (lf 8633995063081749282874)) (node (node (lf 10537345169) (lf 828753600833699860) (lf 10537345169) (lf 10537345169)) (lf 1663051) (lf 17249018049) (lf 1130511267736879112)) (node (node (lf 10994736881380318609451) (lf 1044936280029069354) (lf 10994736881380318609451) (lf 10994736881380318609451)) (lf 941365585509941392) (lf 3547567) (lf 137999044624410)))) (node (node (node (node (lf 548899) (lf 134701180977188) (lf 548899) (lf 548899)) (node (lf 97318390292621) (lf 114361558040656) (lf 97318390292621) (lf 97318390292621)) (lf 134154714497220) (lf 3178841)) (node (node (lf 1140957193) (lf 1130514569895690302) (lf 1140957193) (lf 1140957193)) (lf 172627486793754) (lf 15772442787) (lf 94568469331996)) (node (node (lf 12416393353) (lf 1044909887320539144) (lf 12416393353) (lf 12416393353)) (lf 112713432342661) (lf 2023651) (lf 136352864600136)) (node (node (lf 11208532131) (lf 828753600967917590) (lf 11208532131) (lf 11208532131)) (lf 51132727140365) (lf 3244301) (lf 1103473177566429196))) (node (node (node (lf 4630618117) (lf 1130517866820010022) (lf 4630618117) (lf 4630618117)) (node (lf 4228259887) (lf 1044949469739286608) (lf 4228259887) (lf 4228259887)) (lf 48933972287513) (lf 3162479)) (node (node (lf 1204243) (lf 1130525566220091472) (lf 1204243) (lf 1204243)) (lf 12684992669) (lf 1108016365720846502) (lf 126454307012636)) (node (node (lf 1279072873654468620) (lf 666609716570521612) (lf 1279072873654468620) (lf 1279072873654468620)) (lf 48933166964805) (lf 206716307046488) (lf 136354475212896)) (node (node (lf 11074289796) (lf 882806693040783396) (lf 11074289796) (lf 11074289796)) (lf 1695823) (lf 3162395) (lf 1130496974890811412))) (node (node (node (lf 4899151881) (lf 1130534359763107882) (lf 4899151881) (lf 4899151881)) (lf 16040452263) (lf 794717) (lf 3219847)) (node (node (lf 5704491029) (lf 7674512142180183867400) (lf 5704491029) (lf 5704491029)) (lf 175926223028272) (lf 131407411765419) (lf 128654404042796)) (node (node (lf 1564831) (lf 1044936278015803404) (lf 1564831) (lf 1564831)) (lf 57729796874249) (lf 2105589) (lf 1103472077786349576)) (node (node (lf 7046832167) (lf 999900283486847014) (lf 7046832167) (lf 7046832167)) (lf 16040845519) (lf 3522869) (lf 1130514567211335702))) (node (node (node (lf 112711552966797) (lf 1130534360165761072) (lf 112711552966797) (lf 112711552966797)) (lf 102266595197074) (lf 1843297) (lf 105563317338136)) (node (node (lf 10671562903) (lf 7010555456314998652936) (lf 10671562903) (lf 10671562903)) (lf 5033730115) (lf 13503516619794991923246) (lf 1523770)) (node (node (lf 15100780689) (lf 747678907909849108) (lf 15100780689) (lf 15100780689)) (lf 7181262915) (lf 3195139) (lf 1130514566271811592)) (node (node (lf 102815948431523) (lf 999900284157935664) (lf 102815948431523) (lf 102815948431523)) (lf 1728595) (lf 3342661) (lf 1130534358689366042)))) (node (node (node (node (lf 1597573) (lf 1103478676869480486) (lf 1597573) (lf 1597573)) (node (lf 130304007577765) (lf 936856480001867844) (lf 130304007577765) (lf 130304007577765)) (lf 14967005335) (lf 3359067)) (node (node (lf 5435957257) (lf 138001863196740) (lf 5435957257) (lf 5435957257)) (lf 105015911211163) (lf 61029942616135) (lf 109961632350236)) (node (node (lf 3959676955) (lf 5534689831825006821388) (lf 3959676955) (lf 3959676955)) (lf 7822338331541218279556) (lf 2056403) (lf 1671244)) (node (node (lf 11476983971) (lf 828753601236353050) (lf 11476983971) (lf 11476983971)) (lf 130306155323595) (lf 3211535) (lf 1130500272888872972))) (node (node (node (lf 9463472261) (lf 1103509463195516966) (lf 9463472261) (lf 9463472261)) (lf 7449468971) (lf 66526963769369) (lf 3482023)) (node (node (lf 10134659219) (lf 138004682096728) (lf 10134659219) (lf 10134659219)) (lf 4362592315) (lf 8121032777) (lf 7527109346167288709164)) (node (node (lf 10537312397) (lf 6051207673089068548108) (lf 10537312397) (lf 10537312397)) (lf 57729796874311) (lf 136905775456441) (lf 136355146301546)) (node (node (lf 319523) (lf 1044936279626416164) (lf 319523) (lf 319523)) (lf 7449747535) (lf 3457321) (lf 1130507970007253012))) (node (node (node (lf 83572548509828) (lf 1130507971886301232) (lf 83572548509828) (lf 83572548509828)) (lf 3288719405) (lf 6510321749) (lf 3441021)) (node (node (lf 117108525703317) (lf 6272631650169745866760) (lf 117108525703317) (lf 117108525703317)) (lf 12953575609) (lf 9224435015574619766954) (lf 128654404042796)) (node (node (lf 14966579355) (lf 6125057704176870785044) (lf 14966579355) (lf 14966579355)) (lf 128106595131529) (lf 2007229) (lf 1130496974085505032)) (node (node (lf 7046733833) (lf 909818389160575014) (lf 7046733833) (lf 7046733833)) (lf 12396576851988690042896) (lf 3522871) (lf 1130493676758532122))) (node (node (node (lf 253969) (lf 16443179078) (lf 253969) (lf 253969)) (lf 4228177943) (lf 1585320401457348688) (lf 116558433779736)) (node (node (lf 48929945346069) (lf 855785093397463048) (lf 48929945346069) (lf 48929945346069)) (lf 14161584323) (lf 131407344877742) (lf 128655343566906)) (node (node (lf 15101075609) (lf 7674638249566820237332) (lf 15101075609) (lf 15101075609)) (lf 1053955576194228418) (lf 3318163) (lf 137997836812296)) (node (node (lf 129205167022243) (lf 8560226095687728234544) (lf 129205167022243) (lf 129205167022243)) (lf 1745107) (lf 3260743) (lf 1130496975964553252)))) (node (node (node (node (lf 106663500726404) (lf 1130507971215212582) (lf 106663500726404) (lf 106663500726404)) (node (lf 6936768500368374268044) (lf 8560226106682844512324) (lf 6936768500368374268044) (lf 6936768500368374268044)) (lf 135254830104726) (lf 3408225)) (node (node (lf 11879456909) (lf 138002668585030) (lf 11879456909) (lf 11879456909)) (lf 9224227824150619963546) (lf 13208364209916567371814) (lf 112160655638556)) (node (node (lf 837756402579759250) (lf 6272559594774731063308) (lf 837756402579759250) (lf 837756402579759250)) (lf 954875284611965060) (lf 1728691) (lf 126458065109076)) (node (node (lf 15235113123) (lf 747687704002871332) (lf 15235113123) (lf 15235113123)) (lf 114912724033677) (lf 3178773) (lf 1130514566540247052))) (node (node (node (lf 10000375941) (lf 138001058709546) (lf 10000375941) (lf 10000375941)) (lf 11879702699) (lf 12691900407449987383320) (lf 3375481)) (node (node (lf 10403111059) (lf 6272523563778688778248) (lf 10403111059) (lf 10403111059)) (lf 106115691405487) (lf 15638249672) (lf 105564659515436)) (node (node (lf 2080595991) (lf 738667310608580620) (lf 2080595991) (lf 2080595991)) (lf 57729259986953) (lf 1121531563521933496) (lf 1103458883646619656)) (node (node (lf 126455515504802) (lf 792724799788285990) (lf 126455515504802) (lf 126455515504802)) (lf 6375989319) (lf 3309867) (lf 1130534358286712852))) (node (node (node (lf 109961364504713) (lf 1103492971191943216) (lf 109961364504713) (lf 109961364504713)) (lf 106114751766673) (lf 6241820701) (lf 3383707)) (node (node (lf 7822122132367603810436) (lf 8560027915313891016712) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 12953559225) (lf 7315742765) (lf 9150449853951027707962)) (node (node (lf 10671595673) (lf 7231862348601457147924) (lf 10671595673) (lf 10671595673)) (lf 1044949476249731208) (lf 25636487262) (lf 138001058430984)) (node (node (lf 1333122667527831560) (lf 828759099868315690) (lf 1333122667527831560) (lf 1333122667527831560)) (lf 123709085556937) (lf 3375425) (lf 134702523695130))) (node (node (node (lf 1302673) (lf 138002669437008) (lf 1302673) (lf 1302673)) (lf 12886417560) (lf 17248821471) (lf 126454038577176)) (node (node (lf 84122774184073) (lf 101164197281800) (lf 84122774184073) (lf 84122774184073)) (lf 46734412161093) (lf 1076488969238724782) (lf 126456722931776)) (node (node (lf 1008911880251736216) (lf 882786895523250196) (lf 1008911880251736216) (lf 1008911880251736216)) (lf 128656552321218) (lf 3383707) (lf 1103512759717183496)) (node (node (lf 1053944578930204834) (lf 936853188446388286) (lf 1053944578930204834) (lf 1053944578930204834)) (lf 1728659) (lf 3244363) (lf 138001058660388))))) (node (node (node (node (node (lf 548869) (lf 1130514568150859812) (lf 548869) (lf 548869)) (node (lf 24741897609229) (lf 114361557975110) (lf 24741897609229) (lf 24741897609229)) (lf 12544200349672429731908) (lf 3391829)) (node (node (lf 1695919) (lf 138004682702958) (lf 1695919) (lf 1695919)) (lf 1531963) (lf 15504007363) (lf 136349643374616)) (node (node (lf 10268876937) (lf 882780299661443080) (lf 10268876937) (lf 10268876937)) (lf 117111478853827) (lf 2007251) (lf 126457259802696)) (node (node (lf 2885984291) (lf 7674755343157132083220) (lf 2885984291) (lf 2885984291)) (lf 44535388921869) (lf 3326217) (lf 1130488178260787212))) (node (node (node (lf 4630585349) (lf 1103492970520854566) (lf 4630585349) (lf 4630585349)) (node (lf 8707709976289488437388) (lf 1044949469739221062) (lf 8707709976289488437388) (lf 8707709976289488437388)) (lf 66526963769429) (lf 3457383)) (node (node (lf 1450129) (lf 138002265997386) (lf 1450129) (lf 1450129)) (lf 12685107357) (lf 1071984270166999206) (lf 123155772080156)) (node (node (lf 1286173) (lf 666609715362562060) (lf 1286173) (lf 1286173)) (lf 1468229558850871362) (lf 2040055) (lf 126458870415456)) (node (node (lf 94569074278532) (lf 7674638258362913259556) (lf 94569074278532) (lf 94569074278532)) (lf 1062963875027697804) (lf 3211543) (lf 1103472078591655956))) (node (node (node (lf 13221798021) (lf 1130517867088445482) (lf 13221798021) (lf 13221798021)) (lf 12819226795) (lf 1558297154291384346) (lf 3506553)) (node (node (lf 1220629) (lf 6493920521460625080328) (lf 1220629) (lf 1220629)) (lf 105565935485086) (lf 61030076604459) (lf 123156845821996)) (node (node (lf 6375858207) (lf 792710506137124876) (lf 6375858207) (lf 6375858207)) (lf 48933166948361) (lf 2105595) (lf 1130485978969063432)) (node (node (lf 2617548809) (lf 909828290939273254) (lf 2617548809) (lf 2617548809)) (lf 16040730831) (lf 3424565) (lf 138001058545686))) (node (node (node (lf 95118293082253) (lf 1130525564072607792) (lf 95118293082253) (lf 95118293082253)) (lf 105564995944592) (lf 15101321423) (lf 94568200896536)) (node (node (lf 1237015) (lf 8560036922513145774088) (lf 1237015) (lf 1237015)) (lf 9445602264933595545776) (lf 130307833036972) (lf 116560715481146)) (node (node (lf 12953297049) (lf 7231871355800711905300) (lf 12953297049) (lf 12953297049)) (lf 5167996995) (lf 17248821441) (lf 134699301781512)) (node (node (lf 10994736881380318601250) (lf 882806693846089776) (lf 10994736881380318601250) (lf 10994736881380318601250)) (lf 1008921229322190992) (lf 3178821) (lf 1130514567479771162)))) (node (node (node (node (lf 1161964990027153412) (lf 1103509463061299236) (lf 1161964990027153412) (lf 1161964990027153412)) (node (lf 95119232770189) (lf 999913478834339920) (lf 95119232770189) (lf 95119232770189)) (lf 134154714497172) (lf 3227993)) (node (node (lf 3288473613) (lf 1130517868430622782) (lf 3288473613) (lf 3288473613)) (lf 172627285327898) (lf 1053968771877191842) (lf 9150359765465805717532)) (node (node (lf 1269787) (lf 936823495189987336) (lf 1269787) (lf 1269787)) (lf 117111478853765) (lf 2023635) (lf 116561923440716)) (node (node (lf 11476967587) (lf 6494019608349008805910) (lf 11476967587) (lf 11476967587)) (lf 59928820162573) (lf 3293453) (lf 1130494775330652172))) (node (node (node (lf 2483200005) (lf 134701315194918) (lf 2483200005) (lf 2483200005)) (lf 7449485359) (lf 66526426865689) (lf 3244399)) (node (node (lf 1543675923) (lf 1103509466014089296) (lf 1543675923) (lf 1543675923)) (lf 864795044787617948) (lf 1908841) (lf 128653330300956)) (node (node (lf 10537361557) (lf 8191020978444014092300) (lf 10537361557) (lf 10537361557)) (lf 57729259987013) (lf 25233924200) (lf 126458870415456)) (node (node (lf 94569074278532) (lf 101166076182564) (lf 94569074278532) (lf 94569074278532)) (lf 5436465227) (lf 3195163) (lf 1103478675661520916))) (node (node (node (lf 9740205143287027277828) (lf 134702523875376) (lf 9740205143287027277828) (lf 9740205143287027277828)) (lf 16040583343) (lf 761941) (lf 3375485)) (node (node (lf 83418980732527781374738436) (lf 666607517547266056) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 21475369022) (lf 9224444023324234498250) (lf 1409068)) (node (node (lf 1826975) (lf 6124994653782087483412) (lf 1826975) (lf 1826975)) (lf 57730333745161) (lf 2105581) (lf 1130493675550572552)) (node (node (lf 7046750217) (lf 1044936279760633894) (lf 7046750217) (lf 7046750217)) (lf 1712209) (lf 3359031) (lf 1130517865746268182))) (node (node (node (lf 774704907479523460) (lf 134702926594110) (lf 774704907479523460) (lf 774704907479523460)) (lf 2523172) (lf 53332690018385) (lf 7822320290746845429784)) (node (node (lf 86871620378770) (lf 7674638242969750470664) (lf 86871620378770) (lf 86871620378770)) (lf 5033746499) (lf 131407411994831) (lf 136351925076026)) (node (node (lf 15101075613) (lf 8560036929110215540756) (lf 15101075613) (lf 15101075613)) (lf 12175328513094859710530) (lf 3227907) (lf 1103496267042521096)) (node (node (lf 129204227498147) (lf 1044936280431722544) (lf 129204227498147) (lf 129204227498147)) (lf 696403) (lf 3162439) (lf 1103473179177041956)))) (node (node (node (node (lf 1335443) (lf 1130500274633703462) (lf 1335443) (lf 1335443)) (node (lf 130304007577741) (lf 107758045675588) (lf 130304007577741) (lf 130304007577741)) (lf 16577716375) (lf 3391835)) (node (node (lf 5436219409) (lf 138001863344196) (lf 5436219409) (lf 5436219409)) (lf 102816351084699) (lf 61029942616103) (lf 9150485866255372320796)) (node (node (lf 10404224882845128286226) (lf 5682263784414951669772) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 918844288368394372) (lf 2056371) (lf 136353133035596)) (node (node (lf 12013854883) (lf 936849887898239002) (lf 12013854883) (lf 12013854883)) (lf 114912724082829) (lf 3244303) (lf 134702523580428))) (node (node (node (lf 10000343173) (lf 1130534359494672422) (lf 10000343173) (lf 10000343173)) (lf 4228243495) (lf 66526426767385) (lf 3359091)) (node (node (lf 10403094675) (lf 1130534363252768862) (lf 10403094675) (lf 10403094675)) (lf 532543) (lf 136904835915977) (lf 8633913990591875072044)) (node (node (lf 12684861581) (lf 6272568601973985820684) (lf 12684861581) (lf 12684861581)) (lf 44535120453641) (lf 141303956185273) (lf 2031736)) (node (node (lf 843815) (lf 828755801064947750) (lf 843815) (lf 843815)) (lf 5302214727) (lf 3162411) (lf 1130514567077117972))) (node (node (node (lf 900803498022609028) (lf 1103489672657010736) (lf 900803498022609028) (lf 900803498022609028)) (lf 4362477613) (lf 6510321741) (lf 3473789)) (node (node (lf 117108257235077) (lf 6493992579054663139336) (lf 117108257235077) (lf 117108257235077)) (lf 12953575601) (lf 9224444022773874507946) (lf 7379562422871689527354)) (node (node (lf 12819095703) (lf 6272631656766815633428) (lf 12819095703) (lf 12819095703)) (lf 128107132035209) (lf 1941693) (lf 1103478674856214536)) (node (node (lf 7046832137) (lf 8560199068592405823526) (lf 7046832137) (lf 7046832137)) (lf 12396644407632502259728) (lf 3359035) (lf 1130494776270176282))) (node (node (node (lf 647185) (lf 16845832262) (lf 647185) (lf 647185)) (lf 20804255782) (lf 1585320401323098192) (lf 116558433779736)) (node (node (lf 48929945346057) (lf 882806691161735176) (lf 48929945346057) (lf 48929945346057)) (lf 15235326147) (lf 1076488969238724782) (lf 109964048269376)) (node (node (lf 15101075601) (lf 792714904183635988) (lf 15101075601) (lf 15101075601)) (lf 113263389532354) (lf 3350935) (lf 1103503963624030216)) (node (node (lf 837765199746654370) (lf 1044931877553242160) (lf 837765199746654370) (lf 837765199746654370)) (lf 14295916739) (lf 3342663) (lf 1103478676735262756)))) (node (node (node (node (lf 1089541) (lf 1103489671985922086) (lf 1089541) (lf 1089541)) (node (lf 8707709976289488486564) (lf 1044942872669519940) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 16510501014) (lf 3440993)) (node (node (lf 14026940557) (lf 16845045830) (lf 14026940557) (lf 14026940557)) (lf 9224218816401005428890) (lf 128108608643239) (lf 8265096193911231774748)) (node (node (lf 86871888846994) (lf 6493920523659648335884) (lf 86871888846994) (lf 86871888846994)) (lf 1468216364308684866) (lf 9224480056518695862450) (lf 128657088397396)) (node (node (lf 8338730055520019054755) (lf 8560036937906308562980) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 130306155323533) (lf 3195157) (lf 1130517865075179532))) (node (node (node (lf 11074117765) (lf 1130507971483648042) (lf 11074117765) (lf 11074117765)) (lf 11879702695) (lf 6241738779) (lf 3408249)) (node (node (lf 12013723795) (lf 6493884492663606050824) (lf 12013723795) (lf 12013723795)) (lf 106115691405471) (lf 16644907208) (lf 112161729380396)) (node (node (lf 4228112411) (lf 828753600296828940) (lf 4228112411) (lf 4228112411)) (lf 48933703852101) (lf 2056427) (lf 1130480481410842632)) (node (node (lf 15436406946) (lf 8560081975002093977638) (lf 15436406946) (lf 15436406946)) (lf 7449731143) (lf 3326251) (lf 1130488178931875862))) (node (node (node (lf 1155085) (lf 1130514568956166192) (lf 1155085) (lf 1155085)) (lf 864788446912544912) (lf 6241755165) (lf 3408255)) (node (node (lf 954848893111279762) (lf 6494001586253917896712) (lf 954848893111279762) (lf 954848893111279762)) (lf 12953559217) (lf 7315497005) (lf 8486403096093294919738)) (node (node (lf 12953313437) (lf 7674584206371291693076) (lf 12953313437) (lf 12953313437)) (lf 127556839309448) (lf 25636487230) (lf 1103486371437723656)) (node (node (lf 1400875) (lf 792726998811541546) (lf 1400875) (lf 1400875)) (lf 114912724066449) (lf 3408193) (lf 138001058578458))) (node (node (node (lf 1433745) (lf 16443179096) (lf 1433745) (lf 1433745)) (lf 16644571321) (lf 17248821457) (lf 128653061865496)) (node (node (lf 101715094462613) (lf 1044936277747367944) (lf 101715094462613) (lf 101715094462613)) (lf 97926090784102505085681668) (lf 24831082578) (lf 1572928)) (node (node (lf 1008911880251736208) (lf 7453367392674450538516) (lf 1008911880251736208) (lf 1008911880251736208)) (lf 128656686538946) (lf 3178761) (lf 1130534357481406472)) (node (node (lf 1053944579064422562) (lf 104465953390654) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 1744981) (lf 3178833) (lf 1130507971080994852))))) (node (node (node (node (node (lf 286739) (lf 1103496268921569316) (lf 286739) (lf 286739)) (node (lf 26941055082509) (lf 12348751942) (lf 26941055082509) (lf 26941055082509)) (lf 12544200349672429731860) (lf 3424597)) (node (node (lf 113261375897744) (lf 1130511271360757822) (lf 113261375897744) (lf 113261375897744)) (lf 34638576050203) (lf 15504007331) (lf 7527046286976412385308)) (node (node (lf 12416393365) (lf 936823494653034504) (lf 12416393365) (lf 12416393365)) (lf 117111747289283) (lf 2007219) (lf 1638472)) (node (node (lf 2886000675) (lf 6272631657866327261206) (lf 2886000675) (lf 2886000675)) (lf 42336231399437) (lf 3178765) (lf 1103472078054785036))) (node (node (node (lf 1409392645) (lf 1130514568285077542) (lf 1409392645) (lf 1409392645)) (node (lf 1433647) (lf 127550328864838) (lf 1433647) (lf 1433647)) (lf 53332287332377) (lf 3441003)) (node (node (lf 1712273) (lf 1130525565817438282) (lf 1712273) (lf 1712273)) (lf 12953559213) (lf 1108013067185963174) (lf 123155772080156)) (node (node (lf 15944730714125) (lf 7453151215494289850380) (lf 15944730714125) (lf 15944730714125)) (lf 1646665) (lf 2023655) (lf 128657893703776)) (node (node (lf 11544076450) (lf 792723700276658212) (lf 11544076450) (lf 11544076450)) (lf 1062962225558880396) (lf 3227927) (lf 1103473178103300116))) (node (node (node (lf 1122313) (lf 138000118513706) (lf 1122313) (lf 1122313)) (lf 16040452267) (lf 1558297154291318810) (lf 3539321)) (node (node (lf 1946361877) (lf 7231790284410349322248) (lf 1946361877) (lf 1946361877)) (lf 105015844126878) (lf 13355938164705535475786) (lf 123156845821996)) (node (node (lf 1302683) (lf 936849886958714892) (lf 1302683) (lf 1302683)) (lf 57730333810761) (lf 2056429) (lf 1103466580228128776)) (node (node (lf 7046750245) (lf 936849888703545382) (lf 7046750245) (lf 7046750245)) (lf 14966972619) (lf 3473717) (lf 1130507970141470742))) (node (node (node (lf 95118293049477) (lf 1103509463866605616) (lf 95118293049477) (lf 95118293049477)) (lf 12550824099) (lf 15101321375) (lf 7084387477402337886232)) (node (node (lf 1252017190694215698) (lf 6494019600652427411464) (lf 1252017190694215698) (lf 1252017190694215698)) (lf 1597507) (lf 1957999) (lf 123157785346106)) (node (node (lf 15100780697) (lf 747678906701889556) (lf 15100780697) (lf 15100780697)) (lf 7181279307) (lf 141303889002688) (lf 137997836664840)) (node (node (lf 102816082665643) (lf 936849889374634032) (lf 102816082665643) (lf 102816082665643)) (lf 1008921229322158224) (lf 3195205) (lf 1130517866014703642)))) (node (node (node (node (lf 1204357) (lf 1130534359360454692) (lf 1204357) (lf 1204357)) (node (lf 103915728511141) (lf 1071971072872398928) (lf 103915728511141) (lf 103915728511141)) (lf 1098995421161226388) (lf 3277145)) (node (node (lf 5435957261) (lf 1130525565012131902) (lf 5435957261) (lf 5435957261)) (lf 105016045559963) (lf 1892455) (lf 7084387479601361141788)) (node (node (lf 1946378259) (lf 8560226073697495678984) (lf 1946378259) (lf 1946378259)) (lf 117111747289221) (lf 2023603) (lf 8486457149184428113996)) (node (node (lf 12013838499) (lf 855785094336987158) (lf 12013838499) (lf 12013838499)) (lf 59928551661581) (lf 3326221) (lf 1130496974353940492))) (node (node (node (lf 4630683653) (lf 137999850078246) (lf 4630683653) (lf 4630683653)) (lf 3154468903) (lf 66526963769417) (lf 3285391)) (node (node (lf 1812111379) (lf 1130534362313244752) (lf 1812111379) (lf 1812111379)) (lf 1564735) (lf 66527500755017) (lf 1277980)) (node (node (lf 10537361549) (lf 8559955859918876213260) (lf 10537361549) (lf 10537361549)) (lf 40136939708425) (lf 25233924184) (lf 1884262)) (node (node (lf 11544076420) (lf 936849888569327652) (lf 11544076420) (lf 11544076420)) (lf 5436465223) (lf 3375389) (lf 134702523645972))) (node (node (node (lf 110511187370117) (lf 138001058758704) (lf 110511187370117) (lf 110511187370117)) (lf 8781505959783715651750) (lf 761933) (lf 3391869)) (node (node (lf 117108257235091) (lf 8559955857719852957704) (lf 117108257235091) (lf 117108257235091)) (lf 12953575613) (lf 9224444023324234498218) (lf 136350985551916)) (node (node (lf 10671579287) (lf 6125012668180596998164) (lf 10671579287) (lf 10671579287)) (lf 128107132035269) (lf 2105533) (lf 1103473177297993736)) (node (node (lf 3288637449) (lf 1071957877524906022) (lf 3288637449) (lf 3288637449)) (lf 53331750395977) (lf 3408183) (lf 1130525562327777302))) (node (node (node (lf 918820095555379332) (lf 138001461477438) (lf 918820095555379332) (lf 918820095555379332)) (lf 2523156) (lf 12986944728738600517712) (lf 109961363914776)) (node (node (lf 1253401) (lf 792708307113869320) (lf 1253401) (lf 1253401)) (lf 5570617411) (lf 131407411994799) (lf 8634112156672061128762)) (node (node (lf 12953264273) (lf 6494019607249497178132) (lf 12953264273) (lf 12953264273)) (lf 129206509478091) (lf 3252619) (lf 1130517864806744072)) (node (node (lf 129205167038635) (lf 8560145030894435418160) (lf 129205167038635) (lf 129205167038635)) (lf 680003) (lf 3211591) (lf 1130494776941264932)))) (node (node (node (node (lf 1597587) (lf 134702523793446) (lf 1597587) (lf 1597587)) (node (lf 103915460010125) (lf 1044942872669372484) (lf 103915460010125) (lf 103915460010125)) (lf 16510599378) (lf 3440987)) (node (node (lf 9731940489) (lf 1103509465208782916) (lf 9731940489) (lf 9731940489)) (lf 9224227824150620029098) (lf 57731273252903) (lf 112160655638556)) (node (node (lf 102815008792731) (lf 6051198665889813790732) (lf 102815008792731) (lf 102815008792731)) (lf 954873085387358340) (lf 1859795) (lf 123159530176596)) (node (node (lf 15235080355) (lf 6494001601647080685604) (lf 15235080355) (lf 15235080355)) (lf 112713566560397) (lf 3293455) (lf 1130507969470382092))) (node (node (node (lf 11074084997) (lf 1103478677137915946) (lf 11074084997) (lf 11074084997)) (lf 7449468967) (lf 12691792317210304249880) (lf 3391859)) (node (node (lf 12013707411) (lf 5460866824533992112136) (lf 12013707411) (lf 12013707411)) (lf 516155) (lf 136355080093896) (lf 102266124582956)) (node (node (lf 846763051944411276) (lf 6493929530858903093260) (lf 846763051944411276) (lf 846763051944411276)) (lf 57730333745223) (lf 1153058410315284712) (lf 136354877866086)) (node (node (lf 127005338427555) (lf 828759099599880230) (lf 127005338427555) (lf 127005338427555)) (lf 6375989323) (lf 3195179) (lf 1130517865612050452))) (node (node (node (lf 109960827576452) (lf 134701986136112) (lf 109960827576452) (lf 109960827576452)) (lf 11215908654132681342992) (lf 6510321693) (lf 3539325)) (node (node (lf 117108525670533) (lf 828752500516749320) (lf 117108525670533) (lf 117108525670533)) (lf 141300197744817) (lf 1941613) (lf 8633941019886220738618)) (node (node (lf 14966579351) (lf 6493992585651732906004) (lf 14966579351) (lf 14966579351)) (lf 127557309112516) (lf 1153058959936815292) (lf 1130500272620437512)) (node (node (lf 1333122667527847972) (lf 8781559997477323096102) (lf 1333122667527847972) (lf 1333122667527847972)) (lf 114912858317001) (lf 3391803) (lf 1130496975293464602))) (node (node (node (lf 647199) (lf 138002266783818) (lf 647199) (lf 647199)) (lf 20804059158) (lf 141302345490641) (lf 123155503644696)) (node (node (lf 48929945329673) (lf 101164197134344) (lf 48929945329673) (lf 48929945329673)) (lf 14161633475) (lf 131407344681134) (lf 116561118134336)) (node (node (lf 864778000343957648) (lf 8560081965106489327636) (lf 864778000343957648) (lf 864778000343957648)) (lf 1053955576194228418) (lf 3449251) (lf 1130525561388253192)) (node (node (lf 1053937981860438178) (lf 104465953243198) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 14295916691) (lf 3162443) (lf 1130500274499485732)))) (node (node (node (node (lf 872488965) (lf 1130511269750145062) (lf 872488965) (lf 872488965)) (node (lf 8707655931444491223180) (lf 1044946171204288582) (lf 8707655931444491223180) (lf 8707655931444491223180)) (lf 16510599318) (lf 3490145)) (node (node (lf 1187977) (lf 134705744511046) (lf 1187977) (lf 1187977)) (lf 9224227823600260169882) (lf 131407277777063) (lf 116558702215196)) (node (node (lf 102265185861787) (lf 828743704692031500) (lf 102265185861787) (lf 102265185861787)) (lf 12027736546106405347394) (lf 2040053) (lf 1736788)) (node (node (lf 1351717) (lf 828755800930730020) (lf 1351717) (lf 1351717)) (lf 130305886822541) (lf 3227925) (lf 137998105247756))) (node (node (node (lf 13221601413) (lf 1130511270018580522) (lf 13221601413) (lf 13221601413)) (lf 12819243183) (lf 6375956507) (lf 3424633)) (node (node (lf 12013756563) (lf 5682263782215928414216) (lf 12013756563) (lf 12013756563)) (lf 105565935583406) (lf 1925227) (lf 116559775957036)) (node (node (lf 6375596059) (lf 828755799320117260) (lf 6375596059) (lf 6375596059)) (lf 57729796874309) (lf 2056379) (lf 1103463281693196296)) (node (node (lf 15436464295) (lf 855785095410728998) (lf 15436464295) (lf 15436464295)) (lf 7449862223) (lf 3309873) (lf 1130496975025029142))) (node (node (node (lf 9887652997286160605188) (lf 1103496269726875696) (lf 9887652997286160605188) (lf 9887652997286160605188)) (lf 105564995961004) (lf 1826911) (lf 3441023)) (node (node (lf 954846693886673028) (lf 828753600028393480) (lf 954846693886673028) (lf 954846693886673028)) (lf 12953526449) (lf 15906726093) (lf 109963645616186)) (node (node (lf 15100797085) (lf 738671708655091732) (lf 15100797085) (lf 15100797085)) (lf 127557309112456) (lf 25636356158) (lf 1130507969201946632)) (node (node (lf 10994520702001000833058) (lf 936849888971980842) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 123709085524113) (lf 3440961) (lf 1130507970409906202))) (node (node (node (lf 1695889) (lf 138003608961118) (lf 1695889) (lf 1695889)) (lf 16644513944) (lf 140752589668560) (lf 1245208)) (node (node (lf 10268893321) (lf 8560145008904202862600) (lf 10268893321) (lf 10268893321)) (lf 11953832472922519257092) (lf 2023669) (lf 136352327729216)) (node (node (lf 1008911880251703440) (lf 7674728321559367811092) (lf 1008911880251703440) (lf 1008911880251703440)) (lf 1679437) (lf 3211529) (lf 1103463281961631756)) (node (node (lf 1417261) (lf 107764488126532) (lf 1417261) (lf 1417261)) (lf 48933972369429) (lf 3211601) (lf 1103489671851704356))))) (node (node (node (node (node (lf 548883) (lf 1130517866685792292) (lf 548883) (lf 548883)) (node (lf 97318390292645) (lf 936859785516154954) (lf 97318390292645) (lf 97318390292645)) (lf 12544200348022960848916) (lf 3490133)) (node (node (lf 1187857) (lf 138001460543550) (lf 1187857) (lf 1187857)) (lf 172627486793770) (lf 15772442819) (lf 7822194192156302082076)) (node (node (lf 101715094446217) (lf 74772696842248) (lf 101715094446217) (lf 101715094446217)) (lf 117111747322053) (lf 2056439) (lf 136352864600136)) (node (node (lf 6644129827) (lf 6493992586751244533782) (lf 6644129827) (lf 6644129827)) (lf 44535388872717) (lf 3195149) (lf 1130493675819008012))) (node (node (node (lf 2483134469) (lf 1103496269055787046) (lf 2483134469) (lf 2483134469)) (node (lf 3288719403) (lf 8781695125257353756746) (lf 3288719403) (lf 3288719403)) (lf 66526426865737) (lf 3457387)) (node (node (lf 14027202705) (lf 1130534361910591562) (lf 14027202705) (lf 14027202705)) (lf 12953559197) (lf 1108016365787996326) (lf 9150593952646429409308)) (node (node (lf 1279072873654468628) (lf 7674512144379207122956) (lf 1279072873654468628) (lf 1279072873654468628)) (lf 44535120453701) (lf 2039929) (lf 1835104)) (node (node (lf 94569074278532) (lf 8560081973902582349860) (lf 94569074278532) (lf 94569074278532)) (lf 1062963875027648652) (lf 3277079) (lf 1130494775867523092))) (node (node (node (lf 4899086345) (lf 1130525563669954602) (lf 4899086345) (lf 4899086345)) (lf 12819226791) (lf 1558296054108602394) (lf 3187075)) (node (node (lf 5704458261) (lf 666607516339306504) (lf 5704458261) (lf 5704458261)) (lf 1581121) (lf 13355938164705535475754) (lf 126455380754476)) (node (node (lf 1302679) (lf 101164465717260) (lf 1302679) (lf 1302679)) (lf 48933703852041) (lf 2056381) (lf 1130488177992351752)) (node (node (lf 3288653833) (lf 101166210547750) (lf 3288653833) (lf 3288653833)) (lf 16040714443) (lf 3506485) (lf 137998776188950))) (node (node (node (lf 112711552835717) (lf 1103512762401538096) (lf 112711552835717) (lf 112711552835717)) (lf 12550824083) (lf 123160269275294) (lf 102264782405656)) (node (node (lf 10268893331) (lf 828759097586614280) (lf 10268893331) (lf 10268893331)) (lf 4765294659) (lf 7449960551) (lf 123157785346106)) (node (node (lf 12953297041) (lf 7674593213570546450452) (lf 12953297041) (lf 12953297041)) (lf 7181295691) (lf 3162371) (lf 1103492968507588616)) (node (node (lf 129204361732267) (lf 101166881636400) (lf 129204361732267) (lf 129204361732267)) (lf 1008921229187940496) (lf 3227973) (lf 1130525562596212762)))) (node (node (node (node (lf 1335429) (lf 1130496976098770982) (lf 1335429) (lf 1335429)) (node (lf 97318390243469) (lf 127555697705048) (lf 97318390243469) (lf 97318390243469)) (lf 134154714382484) (lf 3342681)) (node (node (lf 3288473609) (lf 1130534361105285182) (lf 3288473609) (lf 3288473609)) (lf 103916399648923) (lf 57731273482311) (lf 8265042150715703230492)) (node (node (lf 3959660571) (lf 1044909887320686600) (lf 3959660571) (lf 3959660571)) (lf 954875284611965122) (lf 2056419) (lf 123158993305676)) (node (node (lf 15235063971) (lf 936849887629803542) (lf 15235063971) (lf 15235063971)) (lf 114912724082885) (lf 3162383) (lf 1103478675124649996))) (node (node (node (lf 4630814725) (lf 1130525563401519142) (lf 4630814725) (lf 4630814725)) (lf 4228243499) (lf 53332287234073) (lf 3342703)) (node (node (lf 1812127763) (lf 134705744511064) (lf 1812127763) (lf 1812127763)) (lf 4362592315) (lf 8121032807) (lf 136349911810076)) (node (node (lf 86322065875085) (lf 8781316788803793485836) (lf 86322065875085) (lf 86322065875085)) (lf 48933703852103) (lf 206716307046488) (lf 1917034)) (node (node (lf 1368103) (lf 101166076330020) (lf 1368103) (lf 1368103)) (lf 6376005711) (lf 3440925) (lf 138001058529300))) (node (node (node (lf 110511187435657) (lf 1103486374122078256) (lf 110511187435657) (lf 110511187435657)) (lf 1450033) (lf 761885) (lf 3416479)) (node (node (lf 117108525670547) (lf 6125057697579801018376) (lf 117108525670547) (lf 117108525670547)) (lf 106115691389105) (lf 9224444023324234301610) (lf 126455380754476)) (node (node (lf 12819095707) (lf 6493947549655459119124) (lf 12819095707) (lf 12819095707)) (lf 114912455598217) (lf 2007277) (lf 1130494775062216712)) (node (node (lf 7046832165) (lf 8560145025396877279270) (lf 7046832165) (lf 7046832165)) (lf 101553310987325458780586000) (lf 3424567) (lf 1130534358420930582))) (node (node (node (lf 918828891648401540) (lf 134703329247300) (lf 918828891648401540) (lf 918828891648401540)) (lf 20669825044) (lf 1585320401457348696) (lf 8486421091800106762264)) (node (node (lf 13745439023113) (lf 8560081958509419560968) (lf 13745439023113) (lf 13745439023113)) (lf 13624713411) (lf 131407344877774) (lf 126456320278586)) (node (node (lf 15100747921) (lf 7231916391796985692180) (lf 15100747921) (lf 15100747921)) (lf 129206375243971) (lf 3260675) (lf 134699301928968)) (node (node (lf 129205167055019) (lf 936845485422542896) (lf 129205167055019) (lf 129205167055019)) (lf 679955) (lf 3227975) (lf 1103475378200330276)))) (node (node (node (node (lf 1597603) (lf 138001058676774) (lf 1597603) (lf 1597603)) (node (lf 130303739076749) (lf 936856480538820676) (lf 130303739076749) (lf 130303739076749)) (lf 14899888278) (lf 3318163)) (node (node (lf 1187981) (lf 138002265882694) (lf 1187981) (lf 1187981)) (lf 9224227824150620029082) (lf 61029808136231) (lf 8486421093999130017820)) (node (node (lf 102814874558611) (lf 6124985642184786214924) (lf 102814874558611) (lf 102814874558611)) (lf 954875284410613892) (lf 1859763) (lf 123159530176596)) (node (node (lf 12013887651) (lf 828753601907441700) (lf 12013887651) (lf 12013887651)) (lf 130305886871693) (lf 3326223) (lf 137998105100300))) (node (node (node (lf 13221568645) (lf 1130500274902138922) (lf 13221568645) (lf 13221568645)) (lf 7449600047) (lf 12691900403601361141784) (lf 3252619)) (node (node (lf 14161191059) (lf 6051162634893771505672) (lf 14161191059) (lf 14161191059)) (lf 4228341791) (lf 16644907238) (lf 105564659515436)) (node (node (lf 1302559) (lf 828752500785184780) (lf 1302559) (lf 1302559)) (lf 48933166964745) (lf 1153058410315284664) (lf 136355146301546)) (node (node (lf 11678310562) (lf 7010555472807673069606) (lf 11678310562) (lf 11678310562)) (lf 7449731147) (lf 3244331) (lf 1130525562193559572))) (node (node (node (lf 109961364447364) (lf 138000521019440) (lf 109961364447364) (lf 109961364447364)) (lf 106114751783085) (lf 6241820749) (lf 3359103)) (node (node (lf 702645114753925252) (lf 738665111585325064) (lf 702645114753925252) (lf 702645114753925252)) (lf 17248559295) (lf 7315742797) (lf 105565599039546)) (node (node (lf 14966841503) (lf 828752501322055700) (lf 14966841503) (lf 14966841503)) (lf 114362699776136) (lf 7449862207) (lf 134702523547656)) (node (node (lf 1333122666856742920) (lf 1044926379995103270) (lf 1333122666856742920) (lf 1333122666856742920)) (lf 123709085573321) (lf 3350935) (lf 1130500273828397082))) (node (node (node (lf 1216014783430770704) (lf 134704134553680) (lf 1216014783430770704) (lf 1216014783430770704)) (lf 136902151184537) (lf 15101321425) (lf 123155503644696)) (node (node (lf 10268893333) (lf 936849886690279432) (lf 10268893333) (lf 10268893333)) (lf 1613893) (lf 131407076245678) (lf 123158187999296)) (node (node (lf 1008893188419813520) (lf 936849887495585812) (lf 1008893188419813520) (lf 1008893188419813520)) (lf 128656686547147) (lf 3547567) (lf 1103509461182251016)) (node (node (lf 1053944579064430763) (lf 909831590682116158) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 1728707) (lf 3195211) (lf 134702523777060)))) (node (node (node (node (lf 1409359877) (lf 134701315047462) (lf 1409359877) (lf 1409359877)) (node (lf 8707709976289488486540) (lf 1071967769371164742) (lf 8707709976289488486540) (lf 8707709976289488486540)) (lf 135254830104726) (lf 3514795)) (node (node (lf 11879456905) (lf 138004682096710) (lf 11879456905) (lf 11879456905)) (lf 12953559227) (lf 1108016365787996386) (lf 8486457122796149047324)) (node (node (lf 102265051635858) (lf 7010429357724455305228) (lf 102265051635858) (lf 102265051635858)) (lf 1468229558448218178) (lf 2007253) (lf 136353669906516)) (node (node (lf 303139) (lf 765702102512386084) (lf 303139) (lf 303139)) (lf 1062963875027697860) (lf 3326229) (lf 1130525561656688652))) (node (node (node (lf 11074183301) (lf 138000118366250) (lf 11074183301) (lf 11074183301)) (lf 16040468655) (lf 5570650139) (lf 3449251)) (node (node (lf 14161240211) (lf 6051198663690790535176) (lf 14161240211) (lf 14161240211)) (lf 105565935583390) (lf 61030211084331) (lf 116559775957036)) (node (node (lf 4228112407) (lf 765688908372852748) (lf 4228112407) (lf 4228112407)) (lf 44535120437257) (lf 893021) (lf 1130484879457419272)) (node (node (lf 126455515504802) (lf 882806693175001126) (lf 126455515504802) (lf 126455515504802)) (lf 14027448523) (lf 3375413) (lf 1103478675795738646))) (node (node (node (lf 9887797112474236461060) (lf 1130517867491098672) (lf 9887797112474236461060) (lf 9887797112474236461060)) (lf 97318457409680) (lf 794719) (lf 3539327)) (node (node (lf 954848892909928580) (lf 7010510420318724866056) (lf 954848892909928580) (lf 954848892909928580)) (lf 17248559289) (lf 15906726061) (lf 8486421110491804434490)) (node (node (lf 15100797081) (lf 6494001592850987663380) (lf 15100797081) (lf 15100797081)) (lf 1044949476249731208) (lf 17249018081) (lf 1103489669972656136)) (node (node (lf 10994736874783114616866) (lf 101166478983210) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 1008921229322191048) (lf 3522881) (lf 1130511268944838682))) (node (node (node (lf 1433759) (lf 134705745166440) (lf 1433759) (lf 1433759)) (lf 136352328261784) (lf 7181492323) (lf 136349643374616)) (node (node (lf 12416393367) (lf 882780298453483528) (lf 12416393367) (lf 12416393367)) (lf 11953868501719538221060) (lf 2056437) (lf 8265096218100487585864)) (node (node (lf 1008911880117485712) (lf 882786896731209748) (lf 1008911880117485712) (lf 1008911880117485712)) (lf 44535388921925) (lf 3227913) (lf 1130484879725854732)) (node (node (lf 26941055131685) (lf 936856486981271620) (lf 26941055131685) (lf 26941055131685)) (lf 51133264076821) (lf 3244369) (lf 134701180829732))))))
set_option maxRecDepth 524288 in
private def p19641 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x2e164198233111d2e0e2ab883a9703051c0a5850a8c6b01fc27a44fb8c9e18d427d4b7f9092081c4064b35845e089c42847a7803a007c3c58b350f4d2df611b884895670ef45594b7b80f201fc13046d585661b525bcc6170b71081e0c5820696ef020c1f245e78c6e179a5bac18b043d2c860588b208be7175c2f94b738a7614f410481f696e308fc27a4b6f82622a3a581cb0300ed2db601d820b16d7062c0d14b698b2201da5b3c837050a2142103c53b0a7a081c0fc4b65811201740258b638afe16225b0c28503b92d7e11e82c096bb028c16e8b5296b70ac41644b598a8e151429d853d0446088411c81fa969f14ec29e8b4e8bab193c2ea4b57814609825aac6010bae16322c5c5b90c2e162a5a9c23b04c12c1e04c820f160d2d4631e85dc969f064412081fa969b0cb43ef4b4b847606da5a4c52b168f150431d864f0c992d162e285b18c6216c259fc5070a22105255bc077156e012a3fccb3f056a1fe2562c14701d52af611d865687cf0f9c23747f98ff22d0407182be8ff314f415e8b45029e0b14123823d157a2b1440b884d03821fe25a2c2d10fb52b163ed8149159e2b1456c8013001a2b5c0d146138c9e184a54dc52b04e6072416445d39536174a31ec63f0c792d0e2ca807696831f7455c87c48c07193c3014b3f8a7614f43784a9d85922a742e94b3d891a13ba59dc889076e223a59cc53b0a7a07e40fb801300fe2aa255cc14d15712cd629e8b34966f14f400e801f0f2a1ec459ac0b3025e047a573c09715cd2cce1e184f48b37166c324857c96631f5426187e28d9f2ac457081ad0a1e141c3674b2f813a03f40284a5394a61d1a596c53b079213d2595c3c301092ca60a782c4964f07343f64b25812a2c02591c53b09e92ac61258ab09643054c0754b0d810213d22d9c6470b651fc63f88b0d0f192c7e04a80508d9f12a43674b1d8a760ddc588837d003a017a58dc08f01161cea58cc1c1038e1d2a3f8c20504021fc2080c10100a115fe31b857e962f130c4124b15812601da32cc6590ba52c4e04082c4962314ec1bb879707262262587c26b0c3318642954b0d83fe1e1a541c03315052c2e4128497112d2c26324858694831f4c24b87e08c6713ec2a08a410c6515e62bc855c960f00ec0354b058c9216d2581c58f0c8e1612580c03100d52bfe2a38031006604d2578c3bf15e12bf61db83bb112d15ce2f980770ae6165a57dc59300ed2be61738af780ee0c742c98af58c6e17ba579c49715dd2bc629d8abe95df0bac1914aed802607ea368c24303f51b3e29d86cf09ce1b4212ac093076209522b8c57107621db2575c3bf010916f631b85a48ae308ac575825580ee165412a85710b792bae049808f0ed92ba60c481a695cf04c455a45a18c8e1682572c0ed00a12ade55b857a95c7091c0db4ae1848e2ac256fc53d059e0af256ec24305892b6e12382c495b304b45654ad78a8e151429e853b043e088c121818b03f52b5632385ea95a701dc2c9856d8ada2b462f7831a959f052429e8acd847a0b4c1604acb8a7a0472564c077158f164c2b685a501c92b160a78aa8958702c40754ac18c92166a55fc39306ed2ae629e8ab8835b2af444141a5834a003c0d64abd8a7a2aee16882bc957302e40904ab78c8e163a55ac03900d52ace1dc889e956314f4162815702a6142e288850a955f14f4556c07900f60b12527c2470caf06240db464b806e293a2bcc6570af2192c2a04aab813a0142554c53d02410afe288850708350af615f807f0579174628f8307081115de2bb85d0954f147c29b4aa58326065428d4aa38a3a2a862598534824f043c09346198c76170632785c088e3150423886190c992a7e53c8018953b15e42ec41a78076069a54dc5790bb20b2a54cc5d90b9719642e546198c9e18622e1c51f07e2034420545758b860b2c2ba85dc952f195c32c85be952b09b453dc54114f6170a308c1b304e5181631f86048b5b184432c85ac8b5f16bc30dc63f0b85122e00980150915159e12081f487df0fac1f782fb0016178c323856687cf18f431f861a87bf0f7c03e83e69527003400a83109523027c0284a8f81ee02c406b4a8d951a242c1988906951b2424486833512092a2e06b801303510a6e29e82a105352a2629e829a950f01e403e84668a73148c29c4a85854a1552484c345065e2422541c09d0206014a000c00300020eb4197831b01ca2a062f88a7f8c5a169a53ec14b08cd29ee31f865094f306340c7851a94ef0f141bd4a758a4614d2539c09d028e03f40ba4a7187920212537c5210a7129b604e814701fa05da535c09d14d30424028417f81ee02c406c417982fe01e40bc4a6788ee29961e083e494c70984530c07f02f5297e04f805494bb0d4402a4a5b81460b741304a59879e17ac52bc6470bf5295611f84f68a17141c20c441d883a142c20b447b88f6155223ac4750aa9294e3b4843d0ee929460a5817502ee158c2aa4a4985de2922527c0a1069e0152526c14b08ee0f042334a4b81420d3c0294a49871e0efc1b94a4789c214442818a4585521552521c4410a821844520c6590c9528fe0c881f2947b14442818a3b89c215521ebc3d707ba021251cc4a5095212ac2728a378a5628d62ad8a338c7228c632c8656945f02fc08d4a2d849206da1fac3f307ea0062515c2af050d06fe0c88241037d) (ReplayFast.packedGroup 6 0xf240238045035a0f141d4850f0a0e12a41b18111178e0d9e29e86ee86c708d45df424d838e209211ac22b046a204a023c045008e2d3c1b34047808a2cfc1e481ad078a0f0428785070952011c126810d06c62dcc1b3cacf10750d8e0228acf0f2904362a2805b07060e8c086424d8a7a13e2086c53b0a7a1b8427386de808f01141d48083170214f4088810f049a011c0868b7310760b041678838821b011459f83c9035a0f141d4878d021a1e2a126c045167e0f240d683c507522104412810d846a0d8a023c01d05d60e0c02f85890c6e17bc5ea4045967e0434048843f167e04340448091103a023c3d08367050a021c5c080450a1e141c29d853d008e226c5e4824d172e12a4578837710520e5424b82ed06ae1b6a44dc23b0109011e59f83c5008d2076526879a849b2f2452688a1115a130c12647a1949a217a1b3ca4d0f362dcc421418790922dcc3d04047821a0244044808f00e62cfc1e08af31142217c3cd82eb16e6210c0c386490bda011c18d41878b6a17dc0c3424d8a1e141c29d853d178a20a2086cb3f049a0f140868367103a10fc448c53b07622e7444f481d967e0f14410881d17922f3240ec89f076210fa1b3c10d167e09341e2881d0a760eec1d68367173a14ec1e2837b05de2e042338377050a14f45e4889107b20bb436e48919052071c42f436797ae2cfa086cb3f170209341e2846708d214ec1bd82ef05ca0ddc1be881d045e04ec03b858f0b26191c31b85850bf617bc1b3889100460434410889310ae2264588820100c1226619f83ce912714ec1bd82ef06ee151411d8bb5176e0212086c24d0a762cfc1e2837b05de2e04233837706fa0b9440e822f027601dc2c786470bf6164c31b85ef06ce224401185910c9215a42c28469030a002c0868b1d11360d1c1e7436786360bb619b832d1125093659f824d05da225c40e824d050a14ec29e83670de110fe526889885db0ecc1d68bdc849b2074117813b00ee164432485b50bee09341768187112d0bb61268b3f05da227c21f84bf8a762e7221fcb3f1042227c5e6823f05da2c8c44f42ed8792227a126c81d045e04ec03b85930c6e17bc2c886490bee16d41428b3f08ba09340c3836905da0c6a1b4c33711450bb62da85ab000e0024176811303c6113c25f8a42830f0a14117843f08760da4261818689f32c2c377424d967e14ec12684f9114e0f245ce44f9903a08bc09d80770b2618dc2f785910c9216d41b48b7104922f4a126c8b117822074117813b00ee164c31b85ef0b2219242da81db055a2cfc29d836917aa2bcc27c824d167a0c8a5b8c81d045e04ec03b85930c6e17bc2c886490b6a2cfc1b48bd509f122c659f853b1162229c1e48b7091632074117813b00ee164c31b85ef0b2219242da8b3f06d22f5427c823f17a513e629d8af306360c8c19b848d09f222c2579c3c1079222b240ec13b167e14ec29e8af3078a0dec00b881d17322d3c5cf81fb04722f3c1dd8bb2973320fc1d68a4d108520761e2853b06f60bbc1728017055a14f45cc8b4f173e07ec5c2823900ee164c31b85ef17662f3c18d8323065a125c40e4b99878a14ec1bd82e5107e2f6c2f786370b2601dc1128ba916f92bce59f8b9915e60ec41db8bdd949a2282579cb99046e04ec03b85930c6e17bc5798b4f108220fc5a782eb17b70c6c19b884497ab0ccc18d4af3973208dc09d8af306c62f545e74bd9812e02125eac23702762efe5df8bc1904a071c42d4bbf80ee164c31b85ef05d61e1c18d833710591e1e17580770b2618dc2f78bc086c701dc29d853d0472081c5b981f703f607f40c0878706c6225a400c0a301090d8e2c886490ad2163c323858510021e5c01083628f0f01dc2c886490ad2163c32385850f0e00840e188250f160bac5df47878b2219242b4858f0c8e1614401878705d600745dfcbbf00b92bce11b813b00ee164c31b85ef1082203c579883e97332cfc5cc88a717aa0eac5ebca4d11592f564248b4f055a2e1409d80770b2618dc2f7889f05d62f4e18d833711612e6629d83c917322e7612484f497332f2c5e88b9917a6225c41f83ab173a22625e9c3b3075a21045ce88a097a308a4119881297332f2c09d80770b2618dc2f78b99179f20845e6c1c710ad2e661e4853b17320bac191831b091a0cdc27c824510892f2e1e48bc98a762dc25e3c53b0a7a139c3784bc589522f0e24b86ec96e708e45b94bc1892e0c8a1b1cbb100ba0d8c5dfc10d00152ef603b858f0c8e17ec2c986370bde2eee29d833307a20df418d82e506f121ce44382c1059e21ca5dccb810a7a223e40c888f05812ede04c83a6976b0efc0538084911f0b3c40b41ad835a223a5d9c833038e21a25d8c01d00c12ebe03e8260975b0b144444bab8afe16da5d4c3c716452e9e1d582eb06660c725d2c48d09e12e8e04780890f212e8612582c4973f14f429d824503f6005c1e3837a973314ec29e8841169e09145cc4b9d878614ec5cdc24509e92e660fd88250316070c4014b978f422bc4456418783c2078c0c3836a972b18dc2b54b9396fa20ec118888e972303bc0724b8f80f201fc12f4b8d8ff22cc43f44b7d845e2df25c5c57f0bfd061e0c384db0c650da6117828500120da40f14b4d85ca0bbc5a6831a95fb2bf444f83b3114d2e262c78076970f2cd4114883a970b2e1411a82371031)) (q (ReplayFast.packedGroup 6 0xe061c0880195720afa36dcb8115b22e8a1c0c381097e0bf42d3c0450fae071c3e94597966a2e1c41b438185fa0f24459804507921f341e18af107521f5c3f187e50fc208a436d42fd808a1fe45c0853b0a7a169c17e87dd168206b40908b37002a02cc3d880ef070208c4261888906f6221c1d483bf078a2bc4445888d0666050455b438185fa224c11c883a85fb2e042cb82fd0476200217ec597008a2e0429d853d05fa0e041bd87e1002a04821c0c2fd0b4e165c02287f917021f9c4008239113e0e0442087bd957201143fc84c30f790bf62d38597008a2e0429d882106ee0dec1be801505ca0bbc55487df0fd22904011832d07760c8c2f586470bc60bf2410c5a70a0e14444108ab9083520b60228b8c8b2f165c41680830b4e2d3c439888f8a7a2e045704873808a1fe45c087e50fd22ed4598482d8b2e20b404180450ff22e0429d853d07822bcc1e287e511420484261801303f6210a416c5070b2e020c0228b810a2220b45da8872905b169c0418b810a7614f44108ab90242004c0fd882c904301143fc87e90fa6223c5984597970214f42cb882115c21f9a410c5970fce2ae441082710f8d20b602287f90f7a20b42618a42905b1f3c13888328f7b203c13887bc8fcf01143f045978106169c02287f9170214ec29e87e71572048400980b303f62df42cb81b9091a2bb41e28adf066602441d4882d0f921ecc00f80ef156d2bb62d388b30fcd165e29e80830a762e04090801303f62ae402287f911660f142cb8adf827e1f3c3e48ad389861ef22cbcb7d008a1fe456988a30b2e125c13887ce95a702441d4882d1487290c41248b39572142a451c849092e203a3f3c091075201143fc87e9046e1f9c5a78b31078a1f345de47e7808a1fa43fc87d311462cc41e287e691470114447c20703861f423f3c0450fd2155c3f345a7970208fc4518af10b4e222c400804516821f7429e8b81024202cc3d880ef166e0ea41e38889110e0bac45945a78a7608fc27a88a3008a141c28883c9111e169c439c8730fc9223e02287e115721f1c57682711041169e02283c9078e141c28885a70fc621ce55c841e8b4f21cc5a7804507921f341d488a315e208fc5c0853d111e2ae40908013015202cc0dc848d174e20b42f8822f0c5a1ef43d485a71721223e4398b4f008a0f243e683a911462bc411f87d5045e223a439c045078e21cc4128adf0fc521ce02283c90f9a0ea411f8b810a7614f44398121002607ec569822f161708cc4074ad385d60ccc4518af115a521ce02283c90f9a0ea44518af1047e14ec3e9823310e52bc60228b81011202443cd8ad90fc91ed65c887b495db01145c0853d0fc22b86090801316952b7e55c8a4384e21f22459c33309f2012a458cad50af5228e1e18bc8912701145c0853b0a7a1f7441d8aed02411f3609f81430f9a2ae43f3488f8a7621ce5d2882d8ae62e9a3d0c3c9167d1b8652688b28bef020c1624597962e20ca27cc57b0c8e17ac18d43818986225a1b8c13b027a22321b4c6490bed0d8e11c8084808f1e545b9883a808b2cfc0228047011e02441b88acf0f41011e0238ae106c5011e0238363159e2f3a1b1c047008a221a023cb3f008a0d8c0238ae106e108d603b858f0b26191c31b857b0bde000e02580030635011e1b18381008e011459f84f9035a0eec1b482350bde18dc2c9807702222934283850f095220a424b836689f30d8c0238045167e2c8c1258371949a222a1b1cb3f1702011c2338469008a0eb41998363169e12fc0d68ae1107608c41e985ff0c0218dc2eb85ef0b2e0c8403b8111178d0d8e19983ad07022cfc5c0804708ce11a402286e1035a08d41b1811100ee13e41b84363978e0d8a370cb230496206421dc1c710a10e0659f80450dc210ec11d8b81008e224c022853d175a011c59f8b8108ce11a419983ad0701207604c889a8877011459f843b0dc32934567888a86d30eec37082e505d61bbc585836906411bbe29d837a8dc30eec18d8323066e125c416443b808a011c5e481ad0876125c56788188877011c59f8b8108ce11a40228bc9035a0ccc1b1c3bb06c60c821b8c3bb0a76163c2c986470c6e17ec2f783cf06360c841be82e506e22c2a1c0c2eb06360d8e2f58647058317ec1e94047808a011c44382c110ae2b840e3882085832e04041853d008a21cc023c045167e0f04023888b0582217c57081c710510b065c080830a7a011459f83c1008e222c16082cf10f1011e0228b3f079206b41e283a908ba14ec29e8333008e08c41b18ae1111210ec26186f1022201dc2c786470bf60f441c0857886c72cfc1e48363008a06b40238231078a0ea429d853d1782130c27c807702221bc21b1c045167e0f141b1888915be21d21b1c6e106c6011459f83c9035a011c1188333075201f404182eb09861bbc0dc818103c615b42db46ef891a2e9c2f6825f0c9207f42da81e08dc32cfc1e28083008a2e0429e8bad0752011459f83c9035a011c11881110db701dc27cc5930c6e17bc199843f85d60c6a1b1c045167e011c1e28083170214f41b1843f11120b041678874887f2cfc1e485070a1e12a402281ad01062e0429d853d09861bb424b888e86c7011459f83c9035a011c11883c50752020c5c0853d022201dc2c986370bde2ee424b8ba71759011e0228047169e2b8441d4047967e) (q (ReplayFast.packedGroup 6 0x3c04283c90bee081c10541118a76044404086348223011c5e8813b008a04443b48825108206141428371006229ac43a441f821221d21b8c84110b61e64100808b03ba16d4324859100ee11844528a4d11420eb444b4111822208ce5268b3e8223011c0888233101e0a141b8803114d6205a1b8c813101e20a42a385450a7a087c1d1878b0706080435842fd887a20ba119c04702222f4409d81870792119c119803105fa0a140c2841f03fa0dc40ee8a6b0b72185c2ca88790a170eac58a441f8062027428785070a8a14ec580806f02ca0e7c0298351094a13ba1b8ca6b10990bf65e8813b106e210c422809305f908ce1e4846708d22f442a385450a7614f410f83a306e20a14119885f0f36080435983650d6108ce09d83ab083e1e443ce809300ee164c31b82330f2d107e1d58285013a04ec29e808d070601dc13886b10b1e080410186470f821fd42fd80fd006a0f3c192805286e32f4409d88370f1a210c422808b05fb0eac03b8593107e18dc119c2eb065e2b420c3cbd10276061c17e8285030a10f445483ab013a218c04980770b2219242d585b503ba07f45808ae702461edc0568112840f042458f41878a8e151410f83a305fa0a141038187087a22a2103c43d0f3d06b601a8a6a830f14f41c186b1040210f4431411197a204ec022874f0eda1d443aa809307560a140c280770b2219242d585b503ba07f410081ff0e761d2c01d8ae7012e1cfc03580ad0246044a086c1470831040626186d4808f011c0a5850b028e011e02387d30fba040413887ba8203011c02287470a7a044429d823903f604043ed40478222076c0868047040e1fec01388190bde2cec0d688890a7a14ec11c81fb0302221c1758497030e1f14057800b0ad219242f68aee830f01143ae81110a7a14ec11c81fb00261b42080c09f0201043609d85ef022208e41b8841f0d9e290c5b98207047214ec29e81f703fa07ec09d82330a0e143c254818103b6061c08685a7102d043613887cb0f020ad408641878f9e22b40c38b7f113e02bc2f5441f8276141c2888371083d08ce57e80450ed208cc36785f686e317bc57e853d022214ec11c81fb002607dc0fe8b73040e2cfc36783710da303f407546cf814e1a361e080848bef011452945ef82221e8429d823909e917ae175802707060234030800b172a16221b8c04504661da2080c00f020108ce022874f0eda1d2c39d8233004e0e0c04682ed96060182088c50f0a0e14ec29e82ed06e22e3409d8889103220ec0d684c30952221c24b81110dd90dc61b887dd17961f321b8cbcb06e1169e04f82dd021205d457f805085db0bb415f438185661a32176c2ed07022e3421d83b781fa0eda25fc4c30de110ee022850f0a0e14ec29e874f0eba1da43bd8285098612a45e18764876f03ac0068b2e87031e845e442ed85da01143a88841070221241db80fd097e01dc21d85a58b4a211a25fc84110920edc2c986370bde12fa21dca4d0876210a2d2cb831091165e07c8050897f20fc17588a306450e065e483c9070110ee046878d075300c458f438190821f5417ec43d108d0bb6176822f045a2062176cb0b1075093643a820b887a21f20d1c23f04c1011629e8b8104162b6c1058b810a7614f402281a3024200542fb837a834709342d3404584162e0429d853d05da048400986d10a7a0bb45c08121001a004c126820b008a1fe417e836715b22b5c36781a30fe10bf6558820a85db082c5c0853d15ba082c5c0853d174220b2126cacf041701145c0853b0a7a0bf410587dd16822ae409086db0026005405480b3049a22241bd8379110e020c1d483c7077e0f141be81fb172622340a085a500ed0936022820b0fba14f45c0812100261fe41268819169e20ec2618a2d03590ade1e484be849b0bf421d820b85fa01145c0853b04160e045a785970dc2093403880750f9a0f1423386ef06ee0afc17282ef06fa2ae43f082ed08ee0c6c3f285eb14ae1eca126c53b008a2e04283853d0a22093415b87e0849b14ec5c085070a7a14443d3824d0f0d16962c785930c8e18dc2fd85a50f661ed43e547b386660f423c3c0450f0d1e9e0228ab90f0f1f5c3f4808f077601dc2c785930c8e18dc2fd85ef0f0e2d343774787808a1fa41dd87d7011e0efc5dd87e48dc30f1c25f438185fa082c29d8b810a0e14f428885a7056f2ae4126c121002a0dec1e2841e841701143fc838104162d3c4168ab915be0e041058b4f105a14f45c08121016602a417e86db15722df415b824d0f921ecc0778ac700ee0ea44488ab311422934452424d8702082c5a7882d0a7a2e0409080b301520bf436d8ab916fa09343708076849b01143fc8b4f0f71082e15b87e71572082c09f87c684170bf415b820b049a215a105c381170a0bf415b87e70f0e082c370c3b5076e0eac37088ac84172ce40fe8b811596048c36d8ab900ee163c32385850f7a071c3d3805d0f16082c59347bd8f8209c440947878f7a227a15bc38105fa01143fc82b7169e20b455c86db15be2df4416853d1702048405980a915722bf402287f90f0e01dc3dcc5930c6e1694400882109862e443dc482197221ea2400cad30f9d1e1e3e487b301de2b221b3c85b106e130c43442b785fa0e045c288010a0e143c2548afd008a1fa43f187d3092e1e1c15b83668f0f01143eb808f0f0d) (ReplayFast.packedGroup 6 0xede24483b68e9f08f4161439b847a0b3c3a3413382660b6e17082db0aa904ce099847b04c2098c041806907c50b4e1f88408850b04c4142421384260e6a12dc23d01460b4c12d474b82a60b0a3a3c0a704c11d0e025873f96c6017a39dc0b101f6035a378c15501d51bb602183168dc31374268428581ee05d2089c23d16ad011e1188afa800b0a1411780470b66044c00281e282270a1409d811285770aec042424b82ae092a36dc3f10ba11b5e173831a8dab002418d424b849629c2368c48109491b3e1c3805e8d6b15ec2d0821c8d67005c0d4421794f206a2005c0e514fe002a10ac217042a155232ac0170625194e12584f68ca31004065462f811e0d1c317464f806a01422a9c2e706390e6e1cd806e843b04e405780e4843308742a982188c9b13742aa464981360e64037464789be087a2c5c05d0b16077a31fc2d104f118de052817685e715042ef82ca85e30bcc178851a8c6b04f430046318a6609ea317c3b107a118b612582c28c53168407246278b9616fa311c09d07df040c019805087db0fb41f746218122226229cc51d0a71187e2558a8c8c3b00fc54546178146298a307c3471211183628e8a748c1718fc31045cf8c7e173a2d3c64f0b4d15ae31b856a8c0f18dc305459d8c6e1672300c647171117d632386288bc3191c2fa45df8bc2177a2e4c5e10b9117de30f861c8bdf187c30345eb8c62189a2f4c6310c45175e2eb862e8bcb175c30745b98bae18022dac5d70bd116ae316860c8ad319242b445a98c9217922a0c6550a81169e32685408b4b194c2a0456f8ca21502005c56f001515ae2b5800a8ad315a400545978a422a8a2cac523154d164e28e8a6e8b23029453344cd8a76133214bc53d052d14d628e85348817147c20544d18a761342207c51f081d102628f8408881b147c20644cf8a76133a269c53b09a5132e29d84ca8a6f147429b429d8a7a0a7214cc53d05310a5629e82948b1f00d452f4045808a1dc22c3c0450ed915c602287648a8f01143b0450b808a1d2a25fc0450e7d11860188b2e8877051c07f80ea883f051c07b8ac2876f121c00c43b5828e1b421b8c4e104350d9e0a383b685fb158c1528a3a858f00c404a8ae4820300d454840778066165a023c6470b51006e03b8875003601dc436401b803601dc0a2810b0ff2011c5a7853d0242004c0db82490201011e00d8ab900ee011a0fcc08b040a009c02e407783f2006c022853d028a04840068a6b0ed21d740a28acb0256048c56c8ab9008a1d543a18b1b0e761cfc114813f004a0b1c02e85870c92164428580770eda0ed45268774858f01140fe820116721d4215fc221056f026413041f983f2223c00d424d802a0c5a0fcc53d00360514090800d014601140fc824d0eb907e629e81450242003455c81f9008f011c3e14255808a1d620fcc0a314d201143a782710e85040641c84c31105011e13888168037011c08087e30fc20ecc0fc87d70fba1f6c0228747013a2d3c3ea822f021206b402887d1001a006c018803703fe2b143c187df0f76022c1c2813f05d90406080886d0202011c15b8851008a1d7404e8b4f107622242a38545021206b402887fb043600cc0188aff006e07fc3d8879504aa221215bc0450eba02745a785470a8a2af415f822100620936028810910d904061638047056e0bf41b3824d0202220a126c249165a09321b3c09d09fe141c2a1810900b2014457f817902ea0a040a5853506a611f217ec2b7013a011c0fc85470a860b8c084805900a2003c27f85070a8609f455081ba856f011c5a782fd008a0adc52942fd808a1da41b3877a858f011c5a781f9107201143a8809d108220dc2a38545021206b4028821b006600c457f80370f521e343f8883d04ab0e9409283850d090406080887483f3011c5a781f90a8e2af42a282bf04aa088215fc0a30476097a0fcc0a3047607e4130425580622cbc15f4233828e0212105c017062d07e602282dd0eb10446074841a808f044402387d30fb61f5c0228747035a07043e84111808e044440c8851008a1d740e087fb035a21b20fbc0371495061e01a80548223011c022813b17a204440c3814b149a07dc3b4882510b6229c45083b1012601dc2c786470bf6082c20f809d02ea05f457f846903f1082e42d80450ed2151c2a182fd05c507de0888047030e07dc159853d040f0ad436b41018a7614f4142810083f3014c19283d283ef150c526813b0a8e0b1c17181f70416081c0fc8109075206b4084809d0a8e151429d853d046507e6022853b0a7a1d3c2b881fd03f2062c58c420b97a2150c2a382e303ee151429e820b06ce06b410d8255101e1fb414281ff0d6909565268367035a0424163813b07521fc412a81c1100d0d9e022853b0a7a1d4414284be841714ec29e836716ce1bc20fbc0450ef607dc43441878222061c45385571149061e0228187087a1dd443e809d0a7614f408481ad0416014217ec1ad0382200a119c22303f2003c02841f7835a07da103c0450a7614f43aa809d021206b4103820b801e00c45ac81f8840f01140288754830f0bf408880470b4a10ec119818683ef20cc0e0880c8223011c02285470a8a14ec29e8111048a07dc0fd800f0316088c1b8820b0ed2081c43a43718a7604441228b0c841715142a380470a760444122853d03ee07ec0c58223012e)))) (q (q (ReplayFast.packedGroup 6 0x2bc656085ec95df00f409a431995120c6414b47b79512090c3db4aed878a0dd23ebc0c70fad2b1e2158ac695cb0d943bd4417883e105a570c29515bf0994133801895bb04d404b817c898f11fc27384c70ab50b26164855a95b709242524ad98216111a569c1a104d5223e29e801904ca223a1bcc2ef06f1294e1f88a5281a303442074ad1938a071c47b4acf889a1c3a1a0c34506820cd45084acb8a2e0a521f3c3e70a5929be02083128d2b030c136465f8596197c2ae445594de114c22a869494df1c3c22d86a28c4b030c205460b8c4a182c24c461588be185432e84450f33157408587988d371124227869a902729bc20a47978a7a204a27dc4fb0f2d2b1e06387de958b025c0354ac389fa140424f4833813e20ca3edc00f169515063ed852c84df09bc2a04ab98b4a17ac262c47f09ce131255bc423156703243ef4ab1807601b2179c2b305e52aa626b8712954f12bc30c4aa386aa00dc1ae4aa1828a052414c4a97852a053c08d4a9180ce087a546c5250a351e4629e87909517107c20e47958cda1c0421986748cdb10b4218866c861b0c343ca4a85854a038253ac10b05150f6e1ed808494e314742af855494df145424f4a6982b20212239c63b0c86180c2fb847294cf149420a48018a4a12a23bdc4230ef62002519ca330cb9298e1368a5f952e156a52ec14d14b702e408d4a57814a0f92529c5230829292e290849e90030fac4004a438032099c307c3f90a350ce619c860e9483117c3d34a3f802206a251dc2590445038628e80e0946718f42954a2f828a0212349c42108461a4a516c23904c125e625484b692eb02cc06f493d828a05ea486c18b0351000e04880028fdb12bc3f6488989be222242bc02710ad20ce11d88328faf112c3eb46cf811a1b3a3e5c23d0f9511162248444921308bc5b048e3803a2d920c9c1930375222e0a8888a918f054408d48b3847e296a456c2b30ab918b60ab862c8427026c10948a981122ec205fc151017d221e24d8886914f157c3e945d78062175a452c2770fa1228e0a88a2e9143090451f489f847606f244cc013001a06a244bc1890375134e26984cc91270b9c18f489182ae119a426c03f01bd187e39784d70e210ce619c861e8e07027c130460f86722434307890e86730ce442644ad8e0e12b4381475d812a1d72093c44f024d223e28d82f1111b121400c42c5858a0b0c14f8a888acf06442b340bf817e0482142c147012e0a12445c3c508cd1a260d0868889e3149424f44ef89de020c278488983da086a443c5090a02143c28a8aa5047606e2212c33b070e00a404683ad05ce20b42f68af50b5217fc17d8425079d221617383ad0eaa15b42c44883806e0d44029487d82ee201c0ba4875825a01b2201c44b07d6100a439c559146614b2436c0c30f3921a605580e490c70504072463185be18c242fc79d0621216e29284a490af0814030426f8b9209ba19cc33706660ce451447a78f4e14aa30cc61904d91016225840490a3070c4d6484d909a0d1c1a48a24909b28841a58a2290771454284841a894f20ec47144a3894e142425147e3864a12ea297c7e30a5d15d62ba826c90930ccc19f8978908f231c19388c4908b11242bc47698ed2017a3b0c2e70ec1210e0e081c311d921061f8841a907f05f41538176907b0acc2ae82c98592197e2ef865e90770704477483992ea230c0e5895e906f071c0e189a09067014400781b6800716042f88333000520be1508296905b0b9c194831a905313ac240849e904b0e54410c2ef06e5206655281b690270a8c2aa480f82822d0a2ebc09500a916ee0ef85bb0bae13a2330c3d708f916b62d68661018e1a722d6c0c5019219c2094c5ad0251203629e829f0aa9201e2b18a84900700cc02b48018892117c22047fb85521384034821e849b003412647f985660b2a3fac8dd137e0cb44e047f19366270c26189cc8fdb06cc4e547e98ac218323f3c20512791f96272855a8fc718ec3f0c5c104d91f7e13685c90c8a14b23eec52508351f6e31d85c104d51f5e212840587d610122bbc5770c891f5600e804b16c62ec23e9c5230a6d1f4629185610a6d066601e806e832f065c0cc851a8f9f06240dc47cd814e0f8a3e5c0a3029202123e4c2dd04b91f1e05187c58296021212fc23904bd07ce0c581f28c9f027432744ad895a1c123e1c38306fe24823e0c92901e62442269c4d309ba0dca3dec03f01b9194601686508f77090c04247b9880210d22cdc3430802012c2cd80ca8f6f052416147b5808606a23d9c04300311ec6113818303fe077a3d4c3bb09220c72263c4c7055a076c14a4263813201ba12ec26300f609722eec61b0bb91e9e519855c81c315842aa40db81c2003406d431984860b0a187c30f00220c623d0c45f089211ba3cfc56308f91e761f8840a8f3707b414d4799855a0a5a222c45f08891e5e31d852c8f2b035420644738846100c17b83a7079611ca3c8c2a10aa91e365a882ca82bb05a40ae80848f170344205478783da1332294cb470a511e0e0f6829483eb062c0fa4781968e14b23bdc6150c7a14b23bac24305222ca23b8c03d00d91db601f81a88ed32c242f6468d8296029434647658902132a3b0c023065a0c74458804a8ebb00c4036475989c20e922c5c03714b9061611681850b151d560468029070e01823a8c08307c1) (ReplayFast.packedGroup 6 0x10d430485ab15aa16040258073105a21c2344c4fd0a06106a11ac87f0a0a15444378175064a19841a68871044a21dc1d68a5b012208d43ec831902760af4435467580861acc18a466983421b0a333c1a10a3e1af2221c51d096d0ffe5b1804a8503147428f80c90d261a9c213868e82eb147425d416995aa1822086c3ff02aa19a4215843101ea15442a786750752193c04e80590886199c0b4810d0cc205d4041828113b2088a140c0c50d1105a604e8059075214740b58169050221fc3c9835310ee109443846678a3e1c52221c09d00b2110c333467587fe03d428e827d0ead19a628e851f018e1c7a333c0510c9e00dc3fe44438752193c3c2880b06a6201421287fe82d314740b5828110fe21bc3ab816911050ffe1ff851d0d050ffe0aa85050aa2147c2d6867107fa0ffc21186750a5622c422e87a70886199c158816b0cd122c627e850308291bfe458843e8cc3152433080848d1f1bfc064868e95b72b542f14aa3875a296652c843e94570e5418b409586b60d7404a8a2787321dc23b4c08d087e0e0c3b449db827e21a24cdc09113b51dee159878c8cef13f4281868c821b13f4281814b02191986231866087bb108c215867682ab289c28e8155084e1cca0aaca270956140427e851d0a06055406380c90cfe1abc20a8a9d093e12941e482490ef5025604d809506b9055651384230e0a140c27e841508360554255850114560f741e0808513362a7628e8b7c87bb0f743934a2b86ba2a8c5974a278a3e1c7250fc02d165127b65a289ec9377116454a42f585ea0dea4d3c1e90535266e56d849e8cab003c32a48d9813a05da2bbc2b5095e18442bb852a894f266c25388d89337266c0e381c3134d266e4cd81cd1375287600b800f05462b824f5c1890ed9156622f855893ab1bbc177801a93a70fc43ce840900821cea4e8c79d00821022157ca2b055e2a7224ac495136227ac0e089ca892b12540e781c5136912564d081c9132d124e22c85a6892312444e98a1d092e289a248c49313a212444ea4493892a124c50f46d189ea1b4427b4b7d8e662dce257872c96e3004c06b4b6781f61bc25b2c3c510412d8e2c085ab08692d8617583b3063922b600e804a8b6b005c00a88ac8b1b16d42c643a581420d4c1f285d707be0efc1d24b59832209040db4b5180f6014256ec14715b92d3e11f8baf14a9082e12481bc8357010c10581aa969b010c0d54b4b8abe1832267c36109ca076c2674b47878a0dca5a1c53b09ba0382372c2b50dc90fd61fa8408968329dc20a4b3f80862c52346c68d08292bae0a280a515d52cf6097811a96772a940dd4b39828221a259bc3b910592cd61d6882c96630904042443f876610fa3a1c343070a1d0a596c0b9118d166e00f859a859b0b5c166855496530b9c194840105f52c9e04d83bf072601b4591c01106e5297e52f85da963f12043c3465f8566197a58ec2a3052d2aa6264837494bf175414443e788a2108c1f3478385421e0a51dc0ed04f9277e3c381ed15951e1e26f878680070eb4001475980d21d6234dc44b0d352226150888890af022c42b4133813604ca19ac02b066a0b9c20082fe93b70cfc011804a93b3096412b8084933f0324136499d80820c422d7c0a51655049e09385af04d91e363c6852a89331264581473795521cda031c0631475251e01b80569143133445084a892870ac452f826a8c1f149430747e793b21f9c4ce493f93be279c1008946927324e44ed89430406269249cc93903fe081449f4939927208044cf4b1b847208fc26646cf80521b3a58cc14d162f02e40754b1585de0062588c4c303bd1bbe377801a961b0bd41b94b0b848e06e2581c2b105951b6615986d891cf007c025483791ce235441b899693db06840ea415782ae10724e7c9e7135e07fc4ef4649807a1922473cb0311cd23f64f688fd038e273a36cc2b50db12c0e0e681c111b929a647d89eb038e272a519c3f50032033c20543a380d20e8a473c9b5106e239a456c26905e1223e03e808102f91dee0b08a688cf719ec4da81cb11cd1b2628d80bb0835196e1e6865a8cf707240e988dc8cb70be42108a168bd728cc2ac42bb85720aea2d2c4df0a76201a2bcc41b0de21052263c30707b2174420783f3098e152c09883a6898f11f40988a7707411306095879c861b1c9c18684c10e62131c21184310e36170c33d44c7861a130439886c903421502260c4490982146444785790b86131c336879d081203541818ade8af32c04447878109f7108c38e44c18892130458084d987e222b2263c88f16021e02260c449111e0a8c26084230d7a117c26c85a70b4a2d2432d85eb0956131c2ac85790e3213942b384a289831e0426c86bd07d61dec26084fa915b102c0618a94911b149428d8483890622323ccc3eb088718ec31c861314621e6422148a589ca128a447c30d0e651f5e04983d08ce7145c2784605886219ca186c727115a22942b0851d111e0c342248604861b158428e880d061a138a302c56f0c0a1c743eb867c911f13543cb430d8a3a148c36d83f105a60c3429a879d060a12e4067888e8af3117c2248295055a15e2456cb010df6117c22485a70cb622b2580c72f09b21b2a24cc5dd04d90f6e0d9849881a30c1c06843d587aa0f6a57fc0c715292bf604e805895e7092440c4a35946a14b23f2ca310fc9)) (q (ReplayFast.packedGroup 6 0xf641d342e9898a11fc305427192060cfc483426194f62b4a120c4df03da1342117c51f0aa906e627083a2836b0ebc0a18600834702cc59e417d85660ad4332416d89c20e9a0abc4ef09ee0f1c268413786da13743b24101826e06e408088b5039a071c0ab89150312245a0abc13700f6040445a81c705d104ee1df817c826f055c0b681571066040445a822f044a09241208247125e246448f81b5124e0ec44918333039a24540c4813b034612342748557098624ac49287b5026e24b449041a38202068c45a41b5836a248a106c1890f6906d608088b5036a068e0ab8897034506d61178249125e055c0da8101116a073448a891d0f6a24841068928845f055c08088b5039a17d20d1c1cd1229055e48d87db02ae08ba0bec34d1165055e0d18101116a055c3bf877d03860e6c12e891502fa2472117cb53122d068e4918927075a040445a83330c561f240d187db12222464130891d047a247c1388935045d24460ab8362919f2d6455e82208f93020c48941a38fb6068c49787c9122e125c49147c9891a227a028c03700a11f061e3823f130d154e1d683270aa518fe07680ea8423029c108416d82da245a1cdc39b12390c7623583af119d09c648f813f0c7e2442108c23f165508361088917041a05b448d421180460b9c1dd8329091a0c742f9858315ea2d7448d808f039a012c48a87c1149e247c5ac863f045e2462106c101116a029c0ab877f0efa245c0e1891d122a0e6c3e482dd02fb0844106891f08f605f407f8271122124b61938af88faf08c4588462b81221f5a0fdc3270dad055e0fd862b02ae09c448b41fb8292247a0cbc19703f522ce1c783e09067023c3ebc1011169055e08081568c57051c4884157916a01e403f81b7031224540e6891b04c222d448e81cd05ba246a0a9c15302ad0ba60db89168373028c48d41ad87560ba41b54113875a17fc57a882c82032474089892d035a042408088331305040648b8113125a18ac48d87d70202071448a41139246044c49781b9123a22cc48d485f806e217a4c3c09f010908be1178afa8f670bc43d94983922a073c48d41b98372245c315c91d035a070448a41b9822624bc124849d0372003c315411386ce2444089891b0fae260a089c1130476244a089c917123a09c416e8113123d260e04e8051013a220c49083bb002200d448a81c1122e0164494832506a620b449385ed15ea024c58285ff07a20f4c1be896b08d624ac0a583c515da2cc425e87b1123125e61a9805892272d5c3edc2dd12391f5e084891c8c5729ac48e413b8276245c0c4862b15ea1f5c24681ba8faf0ccc3a5c3bb0641195e3ed80548beb195c48a45bb846216ea17ac3c505e905b60e089150277071c45a81ad123904de1d681370c5617d457a85fb063a1f5c173837d16ca248209bc3c5026e08ac04983ad09d212f44bc831d15ea17fc3eb83d306fa11a4576888b002a244c09d8139123e244412380850e9605b4075497985ca29da49acaf5064118fe21d80ff0172244c09d863f123d242e14181dc9207242c4818333142d242e193832d1215081e15982068f0b0a843c249319262080c0ff8934926324c410089868f871f0c4be496b92d6260c1c2892692d70e1c1bf8924919b233443d47a3901204343d148fb826223923eac0890fa9239601c80de91b700f428f88d091ab010406f48d185de28aa467c091068e0f4c5c5804a919b04343d648bb8ede043439e48b996aa0f4245bc51d04f621fa2b9cac90ae622c6003831a907320e44d889cb038623ea41cc8390396071446a4839932e074446e47858536053c14a467b8cf629a2353c8390d4e23340e3896a8d4f1e140e488c0894f129c45b86a71162129c45b86a711a519ae20083290cd522de25381cf03a2071446d48b18392233a455c03700a90cf619e8a20910f027c02c4877862a005c5a64805801e005c18a47e388b2116c38647d987e22a323c9c0c913751e160e581d312bd1c7e101820112a91ace2708a448d4f072c0e981d113291a4e57a843e8d131a2434988b703fe22ea349c2010406234a347c29f05311a2645c88d1040a239233bc4d708b6169a333c22106c6088a04cc1ed05422224110809900d9194e0df888709990b8e1588a5f160505be3bb816f11550a061e3865282df0ccc44e41558122023c42e410d8d1204340aa80ff10fe1c7c08680ff01fa1d5c076801f02de21dc048804b0af62b540aa868e82df0434349816302aa03fc43f816f05c61004140834d10dd0b8e086869301fe03f43ab867705c6069433387f685c715442a4825705c6212c12381c710291a4e08680ff01fa1d5c00f815510fe05bc076869302c21acc38f878510ee02443ec86a68f0b043407f80fd02aa21fc3ab871f0d66051c28084fd0a3a19dc04187850fb202240478793109608fc40e89788fb3048c08680ff01fa1d5c00f80ed0b36012c003857d0b520bfa3c2c51d10de0d3425d471f8a3a1f8a359c10d02c203fc07e8757003e055443f816f01da147420087e30d4f21fc35388770122012c2bd8ad50d1f21fc28e868e8d4f21bc33b834d16ed1a4e08680ff01fa1d5c00f815510fe051c0b780ed0a3a05ec04380a510ee0d1c025857b15aa1a3e43883ad064208d624684b682df0434076815508d205c40b2815f02de1a2407f80fd0eae007c11a84010686) (q (ReplayFast.packedGroup 6 0xe7a2e4c5f50999166e29e8a428527148c489428f851e0a4a174c4e705d114fe01487428a1f093c3ed44c781ea166a04cc4df0131124e2248ace88e703445a444518e3a124c356427585ee1d62068c50f0b92131c49b84ab0a4e1c9c5be845109aa14fc30f8b0101a201a438e84fb0a5a18e423985cb07d21f7453380e308ba09d443981af114911462e1872709f6114438e45db8a96153410d45c9898e059428744c7898e1734451879d13a21a0406184310fbd131e25589370b9a172428784c70f3a030c388844d1529173638e8ac70cf9098e10782628b93187c1ec85da89f713ec393450f8b9a12ac2e489370a1e176c3c945cd8a4e2df42e488a3126e172428784ab0b9a176e18383548b9b1a6c0b886fb0c3e169c2e685db0c761a7a340c4af0d0117262878937095617241ae8355006e2aaa2e4c69b0e3a1ab44cf85bf0b9217042e586450bb605c437d869f85662a6a34dc7e3126e1a7c34d47e3926e1c0436d861f09b21c0234fc6db08a91a5e34f87e30d2d1e4e22d87108a1f143c49689370a1e0f6430f87258e3a1e4c356445b88b61ab2287c9370e021b6c559852716662df429284ab09e22b0c25185150a1e206238ac71b0e4a2adc355470f931a03cc478469d8a32143440c89108ce71414339445788ae1a72384c7090e2a1c3a34ec9df0d391a7e3f1869e91471494436c3f1122a1e721fbc01507ee15e2088c52502211e06451841c82f705ec10d445188a21e02117c4e1045d1c1e43687de8d33147c383445992461e7222bc45908ae1a6255cc2f90e211cae21984270ce118162e08ad287bb0f7430287168e4312bc39584230e412ace03d808307c52aa603d806c82f72ac410f408180fa02040bd469788ae1a5a26bc4d706ca2ae2519c3031465277e22d870a8e2b115c38a49d1895e1c8a482c9d10031211610d8a2b043d0c4e482831305a51e360b980848bbb09ac2ee8b5a8e13114c228870a8e031c7439385270846249a379c2a113bd1b7605980d88d2b170434a879c8d23172c139428985121c22336c45f10890a26512866d0dba0ad4295863b0baa1a44144466d944a1bcc29586430bee05ac0b1866d0f421c02379c6d30f1a1bca348c10f0d21298627584ed01091b4e15982b50da5111e10f8a79145504a60948446911b099c2bc470787e22232336c7070cda1c023a8c07b0ea1252603d8a60822b04544ec4185929200740448184953f0aa454f42bf857e086a2bacb1915b903160628574950b13845424759855201a43ac813506c22b62450c48111410a9e1538b42953f13840348220945b07b456582408ba3137c2aa4305860a102205bc6650262035c06d80b70ba1257e0518a2c92ab0b9c17d493983821d32461c4df099920364af88c303862552344c689127203cc4064a99855201a42708222952301c402546b58d6a22b2546c1cd11c129ee0f88a8894d3010457746738a2e14342898519094a2bcc33946278c4e09d2514c03300a92896399893789621c120ffc1ff126d0cf6171822286570cac19e4a1b943628941938a2894c70a8414a4a5f87560e0c1e78b5500c1296e17383bb15ed0bfe200802d05fd030628a80c086db13841b64a4f8312261a1d8c3b107a5261e01a81a88e8f1d1c0418986948b052c23e478784820f1c3c34a2b807606a2513c99f0e39288626f848903d61332323c2a103da191a137c459019209ba508c3c715510f9603c808107c9283e2438489124526ee14f8294895b12b425a8a0e8e3f1c7c0804319857a2b7c18c49b1857a27e24caca810439262e1138afa930f029c1f249118a1a145c2504821878e2082165c911059526160a8811c85c726144c382a505c6049c06180c90f3a1bd2171c987130a043c171498785521ab245ac26d0b92191445a498585421ba21d2c64b0749260e04e818692f312bc2954935935e279c0e089c692670f1c1b949318192049a1c0c2b5070124be23b841c925b11dc48d492b814225e2060c0c10905177e2ef87f892530ef42dd49278d5a1c745598732924b0ad45314923819a034c00c4797920e1e5a3ecc51f0fb1018e1538062835b0dfc0d6477f8a761dfa0fdc3ad03f5195e04f8656915b0224456492181e22ce2332c1310cc91d960958764920b0fc44e849038136289a442c3271109240604b877091ff170c08d4875812e21d2459c03f153d11b61df88b2848b091426481f484e309c44818337065e0ca4480427184e211b41a1833b120911b6508834711fd09c61388a128883091c0de439f88da11041e58361073d244e48985948f2f1e5c18645cf8b9e09ca3cbc4e10f2d0a4e270829315222b7a48fc0d3123b0c2c20648138a4a204a3c8c4e10f21246e3ce83f1082d09c61388a20923312cc2c9491782120162406c80d126224ca48ac41b016215e2489c3f10f3a10240208313002a10545b3841a92232a64139490789ba1e5a1e8c3ad07a1163601482fb0b1a017a45ac42d0a5920ce24e820a901b016c4988985040a262a3edc05b04021f9a3e4c56310191f162f6857d063601cc025459b815a166a3bfc4df15091df6059811a8ecb02cc0a2811a8ccb025c315c03900d9182e041823f0472134a2fac4d104420f1c41244ad895a12c439942fd89fa141c17e44e9806a015a262c4df03da0a8411044c387ee106a1d1c3bf157d0e6e1e287c486db) (ReplayFast.packedGroup 6 0x15b42e6813d0282264405c898887630df41c38a1105de26fa148c9cd07620a422facaf50e950ec605289c5075e0d04043807904560ec42ff85fb0afe180431a809d0282264446e8989115a02e431f4291814626d20f9c097127506d646e801d136a02944e283af0682021c03d838313aa0f3c0fe82010bf620dc4d98635036a07cc4c8829113790d0605289c5138e0d1c04e88dc854b2dac4d942998faa215c0fe8201132e091612289b2851f04d40ed8a7485170a943c181ed0de617d41458299078e2954147417b854a137c0f686f30bea0f1c1a08a5502f5055e26f878303da145c0ab466d856a19b2390c09d122d105620a841d07f210ea2adc49d04921f3a243c4870ab51b360078b7084ab068436640a18022028412a801101421c1429e87211576006a390c011002a005c58a85710a8e0ca402240a18a7a175c02a807d01422ab4452471f88be197a313c1b30c4e2b4a384cad304a627b2380c19d021d1b8626286fa8b1702742c546c18fc6012a35bc8fd0d6e074c0e589b68d6f23a40e488de8d230ecc57d42358b122bd411a8552874f152c1d3468f83421ada345ca87083919661108223047308e4381462186a2251a2e8c54d0a9609745bd83630441135e0d086bc889b113426b45cf857a006a2e6c08b13150f461d5837f0c410c9e19383d08b7f168456a83b91162218a2d2c083175d15760e488ec8a832d6444f821889b71edc41744d9879212a2267c9c107722722262c2530d950e7e17b839e89331b04064868a890f040438f820512d91036424884687eb11bc1fa40d581aa29a4206446f81aa247222dcadb12a90db60f48a1c861314ec2e8406780ce0c241b643f594660fd222ac48114c213c2227c4451165045608a8646889712ec4574445802e28fa218c2a50ac628f4204414f83da2c7c276814e87e71c4404cc43101320fcc3c984d887e702641f9879d018612644af85a50dd1026604c8431821e11fa04cc72507e6136c293843109561ab4365871d124e032421384990e0a1ba426280990eba0d6a218c6ad0e3a032430c43f3821e1bea155c2e305550c163ae877106ad0a2e24386e084e70fcc18241c588961e62094c44f025102de01c80b683630684365410f84c2043c0d880d10956149c139806316fa1c84393871d0dd2108c15a852d0a8218e40e2869084e709cc293810f01a212ac3908b7c84e71c040d8c16b04c2043c14580d108ae12f40fe84af0dd2169c38e86ad0b7e0ad40648a310b9619642ae828704e606c4492428b84c2043c06884ab0a4e131404c875d06b62892087c28b021e111429586430bee170c218867c85170a2c393444585161c2438e852b0c8617dc3938117084611ba08bc45f0e4d018e26f8889098a018c032811505761e1c28b83b7022e1e6a145c16b021f116c2e6852b0c7228c431d86130baa11545a4861f0e4e1354374810f0ab20a2c26784448b9b116c2e6826086e709043c383728b9b11543808b490c3e169604c85cf081d116e13085cd0e22147c2d2845b0a5117360b885cc8b4f289c35645298c3e2d2222bc51f0b4904560f685f50d1e1bcc1e3811484c314a42d386cb01a212ac39084570e12257c130445792be05ac25580d108ae1c8633987d888af115c13045a78e4214ac31d85c10b4e2b4c35d45a78a5618ec2e085a709b61d64361c66904d5169e3618453137114a62938b7d0a521c84295863b0b822b4c29586430bee198c361843188621e82294c52b0c7614a4390895f0b8611542d3472182d62742294c9e70a521c84296863b0b8212bc56986c68a53279c4c089e712be1c2429449e782d6115c4af852716fa2d224c0c52b0c76170456989810d85277e0d089a093ab023452f452f819214ba4d7c9af11f207344f34099813200f426249d18f2626e64af8b489333072c4dc45c983d617221eac3d5074d263627d87329303108c35e492b875224ac1d049538c460d72343c71306ca1cc232ec1ef0109098e01d82628183145c06043d787ae0d5a2e7c099007213122adc71f12a513de227844b0d0d0b0e224844b0e2d053e14a82c3052a053c544434180f601f427b43318ab6173c32e432b86560d044c08a19065e2852195ca1b0656285c1988a1293030cec1948a228e1f1c3c4fd497b8abe14da326c53b0c9925ae58c8b21052d1b861b786e0880b101438e495f8d96136c388493795721c72452c5450a76006c4ea88a4925b0f041f048c98af200545a04849909225f41968980908f211c46447c392d61f0c4bd47d98a7612043ec48bf917e0704460492986f2006c56b8aaf1561210e42188dc9227271c07989889087270419989c482af055c26646378c6e210c46b81c7134918de4dc8a8d13310c56020831488f711ec31b4911932e24ec10189b2914b0e9c1bb40d9802a004406c487380f601fc0bb47e3803e007408047df814201623edc4e110f91e160418b128efb02941f1468d87e21e742918914821f043c356419795322a7c11c819688a32c04068852b0c761a342284275880a100c061827488ff1bec068877a87b711fc27383da8eb3114c5a4449389262d223a1c2a104ca07a454487850ef91816302863a8d1b1a34295469f83d22b820d8c1b112511a6e54c895f153d1a565ac821a8d1b1a5431d468181061a3229fc0890a7d0ec604983b08beb0a84516439f8892))))) (q (q (q (ReplayFast.packedGroup 6 0x2402f82ef04e6270c3b8893b011a0a4202fc3fb1382271c19783ad000611a403e84350c12181c56a85ff087e270c54583c5168e20941be893b011a0f3a019c02912062714004862b138e000c2348091068e00ca014c0290629014619b89c680670df41ca8227079d00a63118029137e000c09589910066014423b89c9087a29244e14051815e04e403e8629138a237403e857b115a0d1c4e34029938e00a4019c41f131100a600180330be200a44e0403380fa0912014cb35166e271423b89c8800701f40048003064a037407589bf00660144091817f06fa0e4c49d8029036a237403b89c1131201cc02f85890b0a16f42df821d1392222c4c840738006037403e832500a2048c0bf837d00660e4c49d80eb137e00a40da88dd1382271c0048077131201cc41685f1048b04ac53f818c836b22b4044873e82ff03740da803280a300cc06e800900a20e4c315405180120144098c3ef11b9014649d805101662644001832500fa22b42bd85a101620b1a028c0dd00660efc0018051109a0c9449d807d115a15f45848009132e0f8c1be87d510ae07f448889b5171e0d8a01cc0b111c900ce004803300ee23744e18003064a01f44e08285026200e4028817f0067270c06e8003064a01f44c4803306a6270446e8087087e24ec2f88a7f043a26440a281a28067271c1228033007e20e2122c9891386000c192807d048a270421f85f114fe08744c8812b00fa000c19289c1087e17c453f821d1322014408186dc848b26244e18003064a014403e88dd066a0d042bd85a1043a09121a0c8dd00fa22b433d8839160e24ea19ac0eb137e01f4091853f062b04c449d40eb81ba000c192807d069e23744e080eb13120c544e18087087e24ec2f8890314fe04bc0c6431591ba27044e3834103690a16043893a81d7014418a40dd80a203ac4df804101ba26244e280eb137e000c4e0833506a20a1446e433592a6000a18ac04101bb02c406e40f7870624ea072cad50b420c6c00380e481bb03dc06e40eb8c46002400182f7062a26244e2807d01d6237218ac07706ad07ee4ca81fa82ef00241be83870c5624ea001c00302ee26fc4e388dd05cb0d0c382424592ea2642001c0031382014403e89c7066a237419b8245068227141d682e50be6160c45688fb12750b964e0805106360b9418a434180fa0e641c7893b026a270a122c9c100a201f44ce82ef048a270a19ac04100120152001c9c100a201f405880b3152626244c8821d14fe271c19a858100fa0cdc00188ad138a0e6449d40eb933615ec2d080ea82ef002451440519382107c0bb89c500a22624142833595062372142c07d000629fc075c21d0eca2642028c051064a271c0bb89c507f601f400483f113820a143c580cf05a6220c46e800314fe16ac21a846b1392052c0958991043a03ac4c4428582ee01444e086db064a271c4e283fb00fa0024315893b050a26fc181835111ba000c09a85ab138610d4183c46b168e2722163c21d13110a160fd8029070e116a028c17700a214e41f889cb06ba03e43ee8b7c80a305dc1ae805105a505de0bb82d2836b0024142417782ee00240da8285877e0f8a0dac1b5069e23740bb89c1138e270c03e8245826a199449d416982d210da0dac3df02ef05dc4e0418d843a26420bbc9c700fa0b4c1cc8307071e24ec4e18a8311ba04d619b808785d60ecc27c88ac80fb063404389c5026a11dc4e489c701da07dc4df807d06a6272c4e08b370bda16a4311864f12c20cd44cb4135826a188c4b0413581da030c4e380f1131229b40048147107e05dc58c813482ef0b1c0bb41ad8eba1f6c5924087835a03b41d4808682ef23741228961122600e45b74087835a09144b08ae7007204c433288dd010e03b40048341028e0a140bf843102ed021e0d68009102a205c0da808712c106d6076866502622b9c1ce81b510f90d0648988dc80a30024028429187062962128c23f078e08ca122c08711b906b60d689bf01da0024028818d91ba06344e341f586921c120f9c08d1172017a0dac147122506b60d6893a80fb03b403e40a38146178a0d6c1ad138d04f61c3858c80fb0164004c07d0011021e07a89c680fb04f44df80a5138a270403e807900f62f6449d8387010d063648980f5083e258209ec07d00f602743e3813d106e06343da413d83e6271c05289c5036a26fc09e81ad884a270209ec1b5137e04f403e800900f61f1c4da809d11ba271c1a080a5138a22b43ea857b0b0607f410282010bc216e44cb89b30c5e07d44e684bd099206b44e141b5827a01f4004807b0f8e26d404e88dd068206d43ea81fd040a08044cb89b300862daa113c3ab138506d603e800900f61f1c04e88dd138e205440b891301ea2584058841308220bc44598836827b0df400480a5138a0e0c4e1838716ca26fa043c0a5138a021c19385ff15ea07ea051cad503f5002605289c51392002423589c6801302944e289c90682270404b893b013a028c46e89b5003a00244e181b504a22752004c09d11ba028c4da8291014a27141d78341010e00241e785fd106e2c2445481fd04020912004c0a3136a027446e80a5138a0ebc1a0808700fa01e41be8387076226fc4d982ef044e0dd425e80090b6e2c145bc857f16d2203c456813d131203b458b89908013080411381df0f6206040048997167e) (ReplayFast.packedGroup 6 0x2440a83090736079c4d98005137a0b5c15e406b804a01cc49d4053878a009449d89c7000625840048825137e0e6c02983a306ee27044e2837d00bf028c50f4053897a000c4b089c7004a24ec1e28825137e10040168283002a2644056807d044a07bc4d98053019616642d9807503c206040c181fd034e265a029c02512760024091805300da00445a34053802a009449d836f00a6145c56f860b006200ec41b405383de0a743cd823d05721b844da4015804a24ec004805f13920f140a8808500a6048c463811d0026003400a80bd00da01ac53b8783072e0794150823d1089014e02989c5138e009449d805f13920f1441289bf0006258403e8071131202ac328859915aa2cd44e04075897a089414181ef03c626ca038c05f1392009449d812d1659017e012893b025a017c012893b06c2014c4e2805d138e000c4b0875d072a26fc20784010d41017e012893b06c2014c4e2805d138e11ac1d7800312c2048c3ae837d072a26fc01684010676017c1e785ff0bce0c0202fc053138a271c012893b02460d8402e875d072a26fc19d800312c200b41be8b250216024c4da8209160e26cc4cb818307da04a202ec8dd01220102029c025127604b45934025938e000c4b0802511ba02240298991024a131c02f800680a7009446e807d138e270419b88ad0afa16a4001896100a629244df82e705fd014e1b0802500ba272446e89c713820cdc1e28089138a001c0918b2d14fa03644c44025938e270401289bf149227141978070804b27044e38025006e26240018961065202e40388591139100de4e3800312c201f400480fd00a600dc4df840f0cd500964e3800312c201f41928071079629244df8401004a262407e840f0ce100964e082e70006258403e80b9004a20b403a88690b4616a417f4025880200942f685f10b5216ac17d843508a60e3423840b992422a0459b40719382271c001896100fa2714003808d024604944c880711312036444589c908d602e206cc3ad00fa002440a8469017227241cd8479118e261411280150ae62d1c53b813f0c9a0a344de40b9875a16fc1604071965a29cc3cf8a6c80bb23740448041938e270c001896111ba007c03e8041063a2712020c9c711ba00241df804107c6000c4b0801f00fa002440a881706fa0e4c1c78391127626fc1a1804b036a15f409181251612264449e82db059a26d44de82990aae2732020c9c711ba01041ec838f05ca26fa020c8dd001201c409d867b1072098c4e0893b00ba01044c8407188d2271c0018961003e01f44df834308020ffa023c6ff0095001e02389b501ba237400380d9008601f442188e303fa038a023c0dd1086037405c81fd11ba001c06c80430006258403880ab131202a44e2808d004a01f400481b5115a0df41c1857f13860bbc58a8b47031627244d983af04a2096c4e689bd0286011a06ec00701b2010c038800301ba258206cc00312c2001c06c803700e203760558b2f1311036606e80b991ba01f442188e280e3000c4b0802500fa001c05c807101b22374456857d1582032c1fd88e303fa06d41be81ab01b9038e10082a481bb07f402d8009106e097c48840d9938a001c4e380b900e2000c4b0802500fa03641be80dd0196167c2f28b65139211ac21a40dd938a02e400382ef01b20df401b83fb06220d4406e89cb000625844e383fd07120e2c4e289c1075a001c05c8071011a0f4c2ff8af50642123c31940dd86fa0c1c4e340d9938a27041d68007017201c40018961004a07ca05cc9c7000e27140018961004a01f400489c3070602e446e80d9064a22aa06cc00312c200944e289c30ed2270205cc3470369001e4e289bf000e0cec4e34007938a26fc03e800312c2271c36785890b3a02342008651000e04f2039c0030f3a00f44684071864a0bbc004807100e611b44e2407387960c94001885f108501c61928009071e22ac421405d87720efc001896100fa002402d8025028a28bc4e3822501b201c40a18141137a262412187cb017226cc4da820100e60174091811905060ed446e83370d8215ec2d98ad50daa0772039c9c700e6162206cc9c7077e036404589b504221f2c4e68557137903661dc8afb00e72bd459b805f949226fa020c00312c204944e3803980062584056807d149226fc019cb3715e21942014c99b17160f42001c9c1000600cc16940038052010449d800300722622001c0e300be0024014804112762ad42708033137e000c03e8815102e107423282e3034611d44c881fb138901060018041138a107c497405f801200a4315893b00822714001841f1312017c23b84ce80bf00a44e38033137e0ca4001846900fa1b5c2f88a7f0b56087421c899107e602cc4264041938e00cc4df83290052000c23483ad02ee023408983ce806700cc4e289c1138e192c46e83370066271432588dd0052240c49d804100fa22b42bd85810b4216ac02f83fb01be02c4059818d1311017e4e3800308d201f421a40339382271c014807d00120cbc01985ff0afe01cc4e1805f127622b4098405f872a18aa019c9c100be00cc4e3832f075a0104001846901b2237404883cf06fa0c5a06cc00907dd00ce4e3832f075a00a417780d9138601cc2ff803302062372019c00308d2024401980f7079d01ce4e3832f0d25017e4e089c7065e0eb4014800308d2)) (q (ReplayFast.packedGroup 6 0x49c36f409d8a461f4420a82d905ba09dc06d809d011a06fc0de8071149a0dc403d8304813b148c3e8841504ee0fdc04e86ed06ae0f0423b877c813b148c20d85110fa20b642708a710d160392020c013113206ec046400d815603f400687d105a20a7c29187d104ee1474020400d8fa20b443e881a502160a7c13b80db0a461474089829713762c640a280ef011a236404e800d083a118c32e41138fa209dc291811280830104006c3f7001a15e428c829714ba1e02089c5191119042e0df8193088226ea07ec0ab01ef1f4413b80c30f3a16b2077c2dd0fa103ae1fc86c881cb148c3e882770a3a105416c8a5081c70d1c38240dd866e1c1205cc96712d20cec4b140ab815602e205dc43b0176183a055c16b0ac2165c3e8827701ba19f428e8705009202ac217872681572bf405586b3034a1b2c0d088d681bb1584393859707be0a4c38e8705061e196c38840b981721cb206cc5610a4612e429a40b98fa209dc05c87e90d1a1b2c3e884ab04ee032e0d081b315a6189c2e285c70b6217bc0eb867d01de03cc20240bd92ce04044b2888512c502e63e887e9095614c406580b90179032e16887d0817b1dfc38881b30c3e1cbc1b282e881731f4413b85610a3a1acc1538a471192006a006c013001a122c2cd40ab95fa0112054c4e51185028e44c87bc814325644ae833b12b5026636386890cf1024e05086ee811b203445f81cd038e2542043c94d117a071c4a740858906136203ec85111ed01d6389844d0e6101ce462897d068e25fa004c2a9001101c644b854080df1884495406d89d604da035c4df0b91017e021887680bb148c029c3f11229014617c8704808f0ab4020c28b02f500563018613002900f61f883f4807319f4214871c806f1ddc44e832d112900ce2da8a6e80632c6c15b402b93f627d419b88f0805315542828294804b09cc482401f8366000200ac3eb04e9002e1548069051e2a7a004c065043d001e0d08662800b0694365827b04ba1b844ef400391c215744874001800a270c001896100fa27041d980010012048c003800b01fa07dc4df89c7105a17b4560865101520ed2005c9c111ba01440018961003e001c004800513862704175807d102a205c043843f0f8a24ec2f9812d0b06264447380ad011e15a44da819f0266265c01d8212800f001c00089c1064a00dc42140078012048c003893b138a000400a80910015005600289c3138210fc2f985830012048c003893b0002000c4b0807d11ce002e23088dc801300044e080051386000c4b0807d002a27140048a6d11ba210c00f8091008d002600a89c50002051c4e080051386002440a881708d2002c07e81ad127602341c18aa3064a00da005c015138a00144e189c107662374421800a802b00044e080051386000c4b0807d002a11a423b89c71392009407e88dd026a0cdc49d843f120617c44df85ab0f71009600289c3163210f44c84015800200144e189c105d6000c4b0807d001229b446e801f138e04d419b893b087e1f1448185f10b5226fc2d58a1f08020df421b8ab10131002e00289c30006258403e801f012200a402589bf0b0616e41e7837d0706240449d4001938200144e182eb0766262400080250646002c2d1836906d612f400a848d09dd00564e0800513860bac1d9898900020094191800b0b460da41b584e71399002e00289c3138226240008025087e0c9417583b30016000c4b080ab00fa0024431821d13b627244c889bd030e265c015801506d617e42b581830eea26ca00ac0090496001400a402580062584055800513860bac1d9807d001217b42f8836914fe0dac431821d13b627244c889bd049600563ba87f0801726244e080051386000c4b0807d11ba007c0058015087d002e46e8051138100060018961131200144e189c1076601f41be8001137e0e1449d800b11ba1fd401686d7002b17c42f98a7f0b062a44434400b80062584055800513860ecc03e80310eba21d40918991138e04e4194865101ca1662000c989000227141be89c10012002c49d801511ba0d3c496841c802b00144e1807d026a271a005c9890002271400289c313820ecc001896100fa205440b8903025a264409c800b136a192c46e801f011e271c19b804b01ca15ea005c903007a084c099400186fa000c4b080ab000a270c4e082eb00fa00241c1837f127626fc01e819910ea264409c8015012626d4104820f138e26cc4cb80010306002a00ac139138200144e180150b7a1a44112843d1392052c5ec83c9139a08ac11889b5041226ca00ac1390006258403e88688023060c3eb4005804a24ec0088031138e000c4b0800913820014036837d07260e544e2805f137d001600289c9138e27040018961002a26440568025127601f4091803300e626fa008c005139200544c880251276271c1b088dd0082017404789c5136a0e4c13189c1066e004409180388023000c4b0807d12060fcc4df840102d22cda002c005004a24ec1ca89bf072627141be89c70006258402f89c0800b0f14012893b00120014591806e800b000c4b0806b137e00b400a8991015a009449d800903fa0014008803b15da265c25e839b044a079c4d9818303be16dc2b582e71381001603589bf00a60f140018961002a264405680251276271c03e800900da048c328859906ee12f415481231322) (q (ReplayFast.packedGroup 6 0x6943fb868f0e9e0acc43540e58a3a12dc07240eb8aa2152428f854f0b5a036c04340e58a3a2df407282dd10fd039628e8b7d116d0386273872e81b30fac22f839f0805035e55b80c9154e1c8a06ac26514f5031621380c481671f9c05981ff1281033e16180d116022d22065ca450f19031e356852f0e39029e1508949010228bc26d4003814e000a062c42d0e2d015e44b8056817b276426c8a668177031c3f040b5816a080c1028834816b1fbc10087f281671f9c28782031341029e05381c703a6275a053c99913e501ee197870480d70ca4382405980ea261a005c0c3001501260fe8527000900ce29e85ce805702e40d4401b87e2102c05985c304fa006c0598732803700cc01e85c30166006c1f88a8308120164067802b08ae01ec17183f10a3e14943ec806b04d100ae13f802b014e1b4c0be8433009223e2053c2bd04fe030c47889fb0e0a0d2c30c402b857a09fc36c802b0e0900ce02c803d0b862a0c059803304fe11fc34182bd0db2107c387403380b20fc4204803d1506006c059851f006609cc2da8525051212d419c816b07bd00ce02c83f10812006c067803d0a3e029c45981970065029e01e80a705fa0c4a053c41f083a0fc417184c101aa033c00c8167081200f453b8a650372195202cc3f1019e02cc17184c10b8600f405a816707e2170c54180cf0af21434292896b00b212d420e83c1014d02d617185790a1a1edc58e401b8b860fc4283853b0a7a232400d8b21057a1e1420c816b112102ce2e1868c814f0ce4382406b94f2122403540a1888e086a04cc2e3045e00f4149407381e6282201ec0a111460b4c18586db05c60fc403984df0132102c06783b7007a07ac51084d1078e29543328074813301cc169830301421b6c1f8809903da0dcc28b850905362c6420d409985a601cc05d830b06061b6c1f88099014e0fca04cc6af0dd61894093407381761ccc06880730db6187c249407596ea088a039c6db05a6187c05d80a107e21e7420b80750f2601cc239873480e71b341bc84ef08ee12dc1ae807309221db41f9868680eb05ac05d86db016601d416983030db6026401e40b38f3a0284169830b01ae02cc05a80bb0db601d43cd8207017a18741f940bd8dfa19fc06286ae80eb11fc03a40bb8d1a028605082d28173005c04cc4df09120262050c79d01420c0c50784590142137c18186db0131029e26f81a9031e02660f580988143029c00685c30db602841f98732814f029c18183f1123e0b8c05c869f01761e742e183f1123e2a3a05dc5c30142029c1f8841b0db60de41f98523017902e618184588143029c18183f1123e0b8c050890d15c1028605083f1123e147c10b85230db6170c1bc80a701721cdc05d80bd8db209ec34389f68177148c0b887290cda1baa05cc0d10f2614a2055c01915be269a053c5c30db6054c05580b90f0a029a05cc0ab0f3a033418183f1123e170c050892315be07a434c8a8f107611040cd40ab86060fc448f80a10a3e02ac29287dd14f2039c00c40ab8f3a02ac0a983f1123e170c05c8785057a05c423340b98e8606a2055c0ab14a612da055c79d02060fc4066851f0142113c286835d07e2247c0d4818b019a054c18186db05c623fc18c82c502e22aca053caad159a1dc43dd821881431b6c17183f10a7a14ec2a2840b05a60de400d8785155e02842e180a70c56054c33340a78a760de400d853d1252054c56640a18a0e21b204ec4b90a7101d603a87348133133449984d0811b0db41864035808600d41ab40878f5a1ebc2aa407b8f2a12b2039c1bb037a003c5a84071846a1d52037c1891455016615d829680af2d6444f821a807301ec5bb400d801a15842908535096602ac3e882770e0a03dc01c8887128e0164401805709d21f7c03d800f014206dc05c81c112e625bc19d897080731484037884101ee1584290853509661c143e8827701b601c40248039119501c63e882770cf901be07b85610a4214d43e882770a3a01bc06d84bf00e22a140d284bf05ba02ec24d808c80e312cc382830f00e20f7c49b807280e31484259851d082a12fc378846301d6103444c83e10936029c046406f93a61f42006c7d104ee148c436800c8083068435d400d801a1f44055827701b603f406c85610c1a0b7404c806f00820ea4310835314d6003c0dd80db0956032c0d980bc808302ac06c80fd001a1f4413b80db05ba026416c85230a3a12fc02081a5011a082c0df81bb037a2a94261800f032a01fc041887307d22b14269848706f613dc03883d907420bdc13685c70bde101c35e4071958a036c18b84e308f61f0c34281270d610106055800d0fa2036407e827701b60b74020811f013201bc16c832500e2225c043809d020206cc4b4894b118203cc35a409d8fa2158413b80db05ba0b6403884bf0a3a0852038c08d037e06ec0de807106e2003c554409988760d9c020406f80de052c20e406f8fa20b6416e827701b6158430685230a3a0fdc20a841b1076144404e81a500de026423b846302e60384326830509aa1a5c58680e5011a18843e1866f15fe1c32072c20b037e134a04cc8d910e606f4046406f8fa2069428882d905ba09dc06d82f501ca01bc04681bf0376003c562809881cb138c070409d8a46106c3e8841504ee036c2b0860d0efe0bd404e83a90c420d4c03786a90f86) (ReplayFast.packedGroup 6 0x12ec02d80ed01461e9407a882a80b70c94246805b1036266c2bd8ad50aa6207a02dc51f11b61bb440f882300d22e9c06f85f300c21e9201bc0290a9e001c2a88011004e0694422800f043e111444c8021091a008c28e851f10ba1d4c408884b02aa044443284bb064a016c429885511b61bb4430885900d200dc5d380df0be61eac030c58311cd016e24680070a3a21541d68a3b0ec100de003851f01da03d405187aa8053008c0038029034a062c5b681fd0352010c01f803710ba1d4c3c788530f560e1c19f87d501ea218201bc029031606a402181a503fa2db400880230a3a00dc0e981c7104e1e2440d88310eaa08d440f4037804600a45b6818b0352010c0d281fd002214743b5874d0e721d7c08887550eee08d43b140298022009e013803700521d2201bc1cd1271009e0038753004e1fca010c011000e147425b8b7d0eee21940e388308023001c28e8011096e2df40df877710ca039400385510a9e062408040118042069400881b10e9100460108011034a14740e687f701d609f2010c0370046001c2a8851d0a9e016c3bb84bb00420d5a02dc011006e008c02d849d02de1c141ac820d01c9016e011850109fa147424f84bb06ae001c2a8854f0043083434a4011806e008c00385510a9e219442e885500de1a540038023091a00dc3a9886510aa1274433885d00421e3c03787f30a0214742a7800504aa043c1be81a100b6214c46d885909962e9c2b385ed106a2c14008405b8122154c57a85ff064d0086003886510ba024403787f300420ccc2a8851d0a9e016c111800504aa043c1be806116b202d2030c0610bea1622037c0070a3a083403781a510a61e3c0fe8070806f001c2a8854f0206001c01b808b0ea500de0e980070aa2153c0e781030e91008e04780370216008a01bc087006e008c00381d3011707443f94087806e008c04580950aa2021c3b388db071e03cc05e8aeb14d10256255850109fa092424f8a9c810f02c4011808f016e12ac043809b012a05741f140878162023c3b180370e92001c3a983250046147439c80bd024607e42c48af5010e2d8205ec749000e1d4c39c82050a9e1544111851f049a147446a83f309321cf2058c08f0ec60bac1d980b7006e1d24003875301160c94011837d07321ce442b85890b0a2bd42f087a916c20dac3bc848d097a0924279408f81ee008a045c0230956140427e851d0179008e27e85030d0202c401b80070046022c0e680268117001c3f98029838e1faa013c1c31021008e01b808b004e02c4077811f069a008c014819115c500a6123834d064a001c2a8854f043604342bd808f0a3a153c0a48bd904aa00a4002410d869a2b5408683250ffe224c3fe410d95aa0c9400381cd10aa224c42940ef816200dc0038113091a110a05bc4fd0a061a02045c0370a3a12ec3bb880b025622ba013c119091a00dc013832501161d2440587ff069a008c3fe80ef011f001c3f9808f0a3a012c076827d0fed022e04580b18232140c45d841f0fb9022e0038129004e001c045834d0239022e08c80270116001c1ad80b1039a214a058c325091a001c0e6884f0386212c408849d10ce02c408d810d020a02da058c2370776001c52d8761027e03d43df87ab016210ea045c0070ede07344304027806e1474382812708961c14003851f02561d4c3ad876304520ca43af830f071e0e641be87670e720ecc013808b040a0bb40a185910ee504ae3828007066e04a60e68854824f1d243ff83371011047e4058007023b0734432410d821a1eaa08dc007011e02243c74119806e001c22181188047008c3af802f0e9104663bb811390ca03960e6880a806f039401b4111800e072c0e48752821712ac1ad4087891a2df201bc037010e0d6a081c18916b2040642281a4810f1474043827d0a3a021c25b850301fe1f7207ec899034a001c2a8851f0a9e043418f873d0be2028c3b6884d14fe03b403a821d025e1d1201bc1750e0a00dc07bc51d144903ce28f82ef071e0c5a043c08710de039602180070aa2147c2a781a5088a06a418b839900e9021e003851d10961d5c072887f096e1234438887b010e071c00040ef8af62b544494087800e212c04785510a92153c2ad89eb1102021c1dd80f50ec1039600381d31095008e01180210ff902f62528b7c80530f540874007800e02f40d2802901ca147428f850301d6095426b8a6702e211741f3866881d703bc3fb4007817a069428e851f04fa1fdc12a800709ae10ac43d40e78c46233205ec0bd0a3a1cca05ec02904b2095c072850109fa147407b810f01e602f438284bb10fe09f407389d9105212942788b330cae05ba073c51d09761c1428f815f018a22ba05ec02901ca147428180bd022209f40ad80ea817b00a412c82570a3a147c33080bd04fa0f7443d40bd8052096407b810f01ca095c33080f30a0a147c28187dd017a039c5338b5908ba2a7c3d3811b055a20bc372871d0846031a079c51d0a0612ac06880f308aa2d640888a9f04fa03aa07bc0e5033a2af458780f38a0212ac42d40bd8052039428084fd0a06044405e40ef8a061f7407d87a2805300a4077854f0aa203942808503047a0adc46788010c5a299a014c5a50a9e0394280802916362d5a014c51d04f621ac280855109fe15242a7847f0db200a45ac8b9b100103be5bd851d04f6)))) (q (q (ReplayFast.packedGroup 6 0xfc47b89ff128a00944bb8089098d016601e867c80430014006806d0a4214dc2a5854d00de175c0108659000a0034036806f0a4214dc2a5854d004226b42eb897b1412097433480590046005435f402180420692037ca0911ee0374501406d813a001201ec06d007a23da036c62306ce25dc4c780f1141100f6039898f083e00f44bb4017802e2b7c0f48a6280d300340bc4067914e0012006c00d0009018e00486c480bb00140de806f0a2a292a01bc8f9140200dc5024033808a12cc2b8807b0b0e29240194053908a06242ed403d81ea2822012c945132604944bb4015800a00543ce401b81c6234a00ac52300a600f40068015004a157c00d891b0052026423182bd0125009606680d307e21e2c291805d14ce1f7439d80e90fa6150c012846680bb034c1f8878b007a148c20d873b01390096041806f0109005600a8105114d0056012800d002a1a3c38f8668804b003412e40158a460fc400a80f9083500560d280cd007a148c1f8850b002a0174031806f00e200943a840638a460fc40318836802b069400a8105106d005628580d307e21e2c01e8523011601c449180150e7626ac03d89ae80bb0fc42918063135900f6291805d07e200f42ca806381f6106a01ec2d30a8600f429181a5001a09741f88063123214e40458351106d018e2a1803d0a4601740d2800d04ba0fc429980fb020e1f7404584a680b325144f282051359012e192804a80930c9418d4047864a0c8201bc32d0e0900c619f870480570d14382402786961c12011c4210e09006e2af8292802b149426140138a2602c2005c35506561c12004c3cd0e0900160028732800f03843964005804600240028013000e149c5be800b0dd10026003872d0d9618144bc40058012001412e81a50026005408782e1014500160038013004e149c25b8009002a00140d2801b01460b7c24a402796b206ec2208a1c800b149c0028009802a07b426f80130246001c2938b7d096e14ac32085b1004e018c01887fb001200aa018c19d03da07f425e824f04ae083c0ea81d902ae0b3c0c289e0804f149c0038b7d0a56191425b801509be004c151805704f61fb405a40138026008c00380150a76009c04383f3033a2dcc5874027802600dc01e80230a4e001c00a84df05c6015c02380d70d521a8c25781b3084612dc4eb40218bae163c02c4013800e069400986cb0342009c01084af0d521c64011817101ad009e29380db0b5a09f44ab40218026149c00280c702e22632009c1a5011a0fca003c013000e006a009c013006e005403684dd000e149c29288a109da00841ec80270009008601b86db09f6004c00a84dd000e149445084e50a5a18e45188a350ab21b92009c0070a4e001400a803709ba025436d84fb006e005436d84dd0a5a18ec32186030c2617dc39380d90e39001e00a8021163e13b40f6848104821e1c15084df006e14ec292801300922c341338265000e019c3e68031006a06a2018c015021e00c2033c5250fba20842bc80e90f820f5a009c0150902008412082a1006e14ec1b7801300ce021c56f814e8027005401081ed0a76149c009808f00d21fec2b282d50229004e00a802109022c7c27282a1002602dc42d84ab022e17aa010c0370a4a008400a853b0172021c36d84810e4e02ec38e8a3908462d640548a3481770ad437440b98042005424080b9016e149442d88010956139427584ed147217ac22e845f0dca05cc119841c816f12045ac81b709da230a010c207016e13940108a36816f149400a848111862d6425440498a7601243c38b0d0481006e29382610009005600d801508a1023636d803680370054068852b0c76006c05b86ab0e3617044cf401b802a00dc068852b0c761ab42e086770b4e1b6c388400b8a5618ec2ea85c1161e002c380401588fe05ac01b847f002a098436d80ce802b1cbc393803701a214ac31d847f14820ab405d86e9011a00540878711003606a4572851908de1c7200ac0150db61c7205dc727056a290200dc63d0552117c30a81c500361c6c1b2870a816f00f401b403189be086c0188220802b11242118014816b177c37c40478e3225e425785770c8218e458786e30bd2172c26b83db0c22011c38a408789c2021a050c27106ae1c12005c26b04da06740054007800e0282058c0070d39028e00389068137001c3cb4095800e1f22048c0070f65023e00386b28117001c59d4087800e201a038c007154901be003881880c3001c178405b800e29e2024c0070a3500de0118705006e012433e872b0a5a18ec05d871c809300dc3828707086619f201bc7050092058c0b88036809305c4382879d018622d43934037818a12c40634029800e1e42013c5630195004e00981f104ca2a5c06a40238df6197c3bd87f9056617643f2845d0956149c4098b7c8043081c23f86e900921b2c26f86fb08fe00842468b72804312f439684810042008c2e982868047076c26684e512860704198402185921774157883d077a060c2dd40078042001c08480608043039c003401186761c12003c029004212340088023000e154428e854f004e069410f803700b61d343ab81110eee12ec030806f05ee0d5a037c3250ebe236c3b1876f0ece0bac07e80ff0e81018628e827c80b7153c0038551034a2114007821f088a226428e851f02aa074c0e388271062) (ReplayFast.packedGroup 5 0x2c042b7861b0d86117c0de808308ce00d400e89e8803f01e403f80010032019c00a81bd036e00ec007880507ca0152008c2f30079000600f80810002002603d803680030204018805b0a96175c0008983067900060d2801500ce016c2a58019074a0004008800900c60144012825313c50046033805b0a9600641d280010bae0e9c49a8041002226a2040c0190b1600540188675106d00c602d8067002a007c0438001012600c433a830f006a0204033805681270234049401f803e1cb402cc03b00b1024e04f858f0bae024a018c0310022038c4794031940200c447c405180a2002438b409d8c92000204cca7d083901ee03d88f505ca27f203dc06b01ba23ca039c41f00e5015602a80a08067038c03d88f4801b003415f4005801a00cc0024095801a029a049c00d0ba1023600685a4811300345ab4087801a1d1a042c00d05550206006869a80fb00340404077801a2522039c00d0ae901c6006838080df0034347406d94e2001202dc7d3000901662c9800480af003430b404f8a6a0012026c55f0009012e2918004809314840024047801a1bd201fc00d057900f600686fa807712cc0024035801a0972017c00d04f100b600686b8804b003437b4021801a09740d289a2803b00343704017801a223a003cb4b00090006002800d004200642598017135a0074506800703421bec3658a21004a279444481c10dd200041588b0b13f1009600280210032005c4d681a10d96137c259872d0ca6007a00ec005001a008400c84b3002e26b45a789e50382082c00040198a72001200bc0050042246400c8021113206940fe801d1416280c01a841d077206a40a681810316062409089dd00020a0c00b822d03ba16dc57a8049008e0bac24b8a070502283200ec005114e148c00c888b140e06940fe8019004221e4501803507660bac0d480490302062c0c4805b0bda277400080bf160a08b44854019800a14e40068019135a007412e868f098a279200ec0050032008448c801d13ba06fc000800d135a070403e823913c9007600681fd003226b401080591326060c00e8001038201f44f2804f06a21c0c01d89ff140608f401782e713f215ac2db8908803b00140108919003a0b8c02b401d800a008448c84df09de001c5064019888a22640d28025015600640c0818b0312277400e800d0042226422280250032062c4ee8181034a02ac0fe80591326013c1a889ff14060b9c01d802d0ad616dc48489b0805b00b43118976807702bc056898f00ee25da00ec00d03fa00844c9803d11ee2b444f28b7b041e2d7c4a289f9011200744848bab0095009601080591412264c02680430076)) (q (ReplayFast.packedGroup 4 0xc13786a48007008c001400f8002003c0058019007e0124027804d00ae0424004800d0d6d003e0008049009e0134005801900ae0414084800900e2003435380c90f3a1c72005c01902c20564005808d0112226c11f84a2801701240278009001a000400c81050012012407f800b025a019406084a48017000400c8049009e1534004854b043e2d64111807502b2042402681a90086002c1ad84a3007216ba004c0150092013c0268009002e026402680690a9a01ca004c001021200941ae800101fe0124027804d0012020c04c400980020424012804906b60024024804f0a8619cc030854b16b206dc02e800f090a2ccc18b838f09a10096024804f009a150c0128a5700720f0c02e84a2804b000401a8721003a009401589f1004e23aa015c0e3005623ba012c8ed13de07d44f9401f8cbe01ba00cc02f000100362a6854b16b2014c11d8abd0019002625186d109d62cca000c05b0a961534000801f16b20024029808d103a233a004c00116b2019c00a8035004a006401680230062002405986c48013175c0048033013900c6527805f00f500b6000803516b200b449f8ae9139d00b601680670e3e1b1200cc0150d7e00540238001035e00642558708804b016c2a18001009601640458067003e0054161854b16b200644198515099a) (q (ReplayFast.packedGroup 3 0xc01d872100ae01dc38e803b0022008c0508675100a06dc31b40118dce24c4352400f8002000c31880290002000c004803b0e4200ec0d8800b803a069401a800b0041003600080030c62003404d8165005d0036000802f0002000c3188015011e05940ac816105860044580804909ba2984450400b80362692004c001000600ec2c880490829001601d8045000a151c035857080070124027854d009a0024005805700fa01dc00780030c8e07b45508bd880070004024804f009a0064004800d002a003c005807700fa015c2a6854b0212150c27a8013094202542428097014a088c0ce889901220d7c0b6861f0e3a) (ReplayFast.packedGroup 2 0x2001c001872c8003000425c8004800f00ec002c0070e4e1c7c01e4003836600f415982ca8003005400080050012000c01d8721061e0282002c001000600ec39080050002000c006800f00220024318847d08ba00ec39080130076007c005401389c2021403640118002003400780150012))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok19641 : (runProg 6 (evenMask 217) (s19641,get4 s19641 0) p19641).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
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
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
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
  have Z599 := (m.sepC 12 (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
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
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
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
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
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
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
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
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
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
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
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
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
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
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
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
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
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
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2616 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2725 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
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
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4681 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 12] [57] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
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
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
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
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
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
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  intro h26 h28 h30 h50 h56 h64 h80 h84 h90 h91 h99 h107 h108 h109 h110 h114 h120 h127
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u16 := (R u80 Z758 80)
  have u43 := (R u107 Z2189 107)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u3 := (R (R (R (R Z4681 u50 50) u56 56) u114 114) u120 120)
  have u67 := (R (R (R (R Z4682 u50 50) u56 56) u114 114) u120 120)
  have u5 := (R (R (R (R Z4683 u50 50) u56 56) u114 114) u120 120)
  have u69 := (R (R (R (R Z4684 u50 50) u56 56) u114 114) u120 120)
  have u20 := (R (R (R (R (R Z5180 u50 50) u56 56) u84 84) u114 114) u120 120)
  have u27 := (R (R (R (R (R Z5496 u50 50) u56 56) u91 91) u114 114) u120 120)
  have u45 := (R (R (R (R (R Z5825 u50 50) u56 56) u109 109) u114 114) u120 120)
  have u63 := (R (R (R (R (R Z5861 u50 50) u56 56) u114 114) u120 120) u127 127)
  have u25 := (R u57 (R u27 (R u26 Z1239 26) 27) 57)
  have u58 := (R u62 (R u57 (R u26 Z2972 26) 57) 62)
  have u59 := (R u63 (R u57 (R u27 Z3031 27) 57) 63)
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have good : Claims4 f s19641 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z6376 u99 99),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1079,(R (R Z7744 u28 28) u108 108),Z1079,Z1079⟩,Z2151,Z3696⟩,⟨⟨(R u71 Z331 71),(R Z6566 u28 28),(R u71 Z331 71),(R u71 Z331 71)⟩,(R (R Z1446 u84 84) u90 90),(R u121 Z2544 121),(R (R Z4895 u56 56) u120 120)⟩,⟨⟨Z580,Z6858,Z580,Z580⟩,(R Z1738 u50 50),(R u121 Z2951 121),(R (R Z5687 u50 50) u114 114)⟩,⟨⟨Z811,(R Z7153 u99 99),Z811,Z811⟩,Z1927,Z3355,Z6036⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z6424 u99 99),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1127,(R (R Z7823 u99 99) u108 108),Z1127,Z1127⟩,Z2253,Z3787⟩,⟨⟨(R u71 Z367 71),Z6656,(R u71 Z367 71),(R u71 Z367 71)⟩,(R u126 Z1535 126),Z2661,(R (R Z5018 u56 56) u120 120)⟩,⟨⟨(R (R Z651 u69 69) u109 109),Z6893,(R (R Z651 u69 69) u109 109),(R (R Z651 u69 69) u109 109)⟩,(R (R Z1790 u3 3) u43 43),(R u121 Z3046 121),(R (R Z5780 u56 56) u120 120)⟩,⟨⟨(R u26 (R u20 Z875 20) 26),(R Z7512 u28 28),(R u26 (R u20 Z875 20) 26),(R u26 (R u20 Z875 20) 26)⟩,(R Z1972 u110 110),Z3422,Z6100⟩⟩,⟨⟨⟨(R u65 Z70 65),Z6472,(R u65 Z70 65),(R u65 Z70 65)⟩,(R u71 Z1167 71),(R (R u45 Z2316 45) u61 61),Z3862⟩,⟨⟨Z436,Z6735,Z436,Z436⟩,(R Z1603 u127 127),Z2725,Z5275⟩,⟨⟨(R u7 Z723 7),(R Z6982 u28 28),(R u7 Z723 7),(R u7 Z723 7)⟩,Z1832,(R (R u62 (R (R (R Z3194 u30 30) u58 58) u61 61) 62) u64 64),Z5962⟩,⟨⟨(R u20 Z971 20),(R (R Z7590 u28 28) u99 99),(R u20 Z971 20),(R u20 Z971 20)⟩,(R u71 Z2012 71),Z3564,Z6192⟩⟩,⟨⟨⟨(R Z270 u5 5),(R Z6518 u108 108),(R Z270 u5 5),(R Z270 u5 5)⟩,(R (R Z1233 u84 84) u120 120),(R u63 (R u45 Z2415 45) 63),(R (R Z4745 u50 50) u114 114)⟩,⟨⟨(R Z492 u90 90),(R Z6814 u108 108),(R Z492 u90 90),(R Z492 u90 90)⟩,(R u80 Z1652 80),(R u126 Z2818 126),Z5538⟩,⟨⟨(R u80 Z795 80),(R Z7097 u28 28),(R u80 Z795 80),(R u80 Z795 80)⟩,Z1871,(R u126 Z3303 126),Z6000⟩,⟨⟨(R Z1047 u5 5),(R Z7650 u28 28),(R Z1047 u5 5),(R Z1047 u5 5)⟩,(R Z2079 u120 120),Z3620,(R Z6268 u99 99)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z6386 u108 108),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z1105,(R (R Z7759 u28 28) u108 108),Z1105,Z1105⟩,(R (R Z2183 u108 108) u110 110),Z3725⟩,⟨⟨(R u7 Z335 7),Z6580,(R u7 Z335 7),(R u7 Z335 7)⟩,(R (R (R Z1470 u25 25) u30 30) u61 61),(R u121 Z2551 121),(R (R Z4931 u50 50) u114 114)⟩,⟨⟨(R u80 Z589 80),(R Z6867 u99 99),(R u80 Z589 80),(R u80 Z589 80)⟩,Z1751,(R u121 Z2955 121),(R (R Z5705 u56 56) u120 120)⟩,⟨⟨(R u65 Z840 65),(R Z7217 u28 28),(R u65 Z840 65),(R u65 Z840 65)⟩,Z1939,Z3375,Z6050⟩⟩,⟨⟨⟨(R u1 Z42 1),Z6432,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u7 Z1137 7),(R Z7844 u108 108),(R u7 Z1137 7),(R u7 Z1137 7)⟩,Z2257,Z3818⟩,⟨⟨Z387,Z6680,Z387,Z387⟩,(R u126 Z1546 126),(R Z2665 u99 99),(R (R Z5042 u50 50) u114 114)⟩,⟨⟨(R (R Z676 u16 16) u30 30),(R Z6897 u108 108),(R (R Z676 u16 16) u30 30),(R (R Z676 u16 16) u30 30)⟩,Z1820,(R (R (R Z3092 u58 58) u59 59) u64 64),(R (R Z5841 u50 50) u114 114)⟩,⟨⟨(R (R (R Z914 u84 84) u90 90) u114 114),(R Z7523 u28 28),(R (R (R Z914 u84 84) u90 90) u114 114),(R (R (R Z914 u84 84) u90 90) u114 114)⟩,Z1977,Z3441,Z6124⟩⟩,⟨⟨⟨(R u20 Z161 20),Z6492,(R u20 Z161 20),(R u20 Z161 20)⟩,(R u71 Z1174 71),(R u62 (R u45 Z2351 45) 62),Z3868⟩,⟨⟨(R u26 Z459 26),Z6743,(R u26 Z459 26),(R u26 Z459 26)⟩,(R (R (R Z1628 u28 28) u30 30) u64 64),Z2761,(R (R Z5299 u50 50) u114 114)⟩,⟨⟨(R u80 (R u71 Z739 71) 80),(R Z6999 u28 28),(R u80 (R u71 Z739 71) 80),(R u80 (R u71 Z739 71) 80)⟩,Z1837,(R u126 Z3200 126),Z5974⟩,⟨⟨(R u20 Z977 20),(R Z7594 u28 28),(R u20 Z977 20),(R u20 Z977 20)⟩,(R u71 Z2023 71),Z3570,Z6212⟩⟩,⟨⟨⟨Z293,Z6532,Z293,Z293⟩,(R (R Z1282 u90 90) u91 91),Z2454,(R (R Z4832 u50 50) u114 114)⟩,⟨⟨(R u107 Z526 107),Z6830,(R u107 Z526 107),(R u107 Z526 107)⟩,(R u1 Z1666 1),(R Z2848 u56 56),(R (R (R (R Z5574 u50 50) u56 56) u114 114) u120 120)⟩,⟨⟨(R u80 Z799 80),(R Z7103 u108 108),(R u80 Z799 80),(R u80 Z799 80)⟩,(R u45 Z1888 45),Z3319,Z6008⟩,⟨⟨Z1054,(R Z7694 u28 28),Z1054,Z1054⟩,Z2083,Z3641,Z6292⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z6406,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1115,(R Z7798 u99 99),Z1115,Z1115⟩,(R u107 Z2228 107),Z3733⟩,⟨⟨(R u7 Z341 7),(R Z6604 u99 99),(R u7 Z341 7),(R u7 Z341 7)⟩,Z1487,Z2619,(R (R Z4999 u56 56) u120 120)⟩,⟨⟨(R u45 Z615 45),Z6884,(R u45 Z615 45),(R u45 Z615 45)⟩,Z1760,(R u121 Z2959 121),(R (R (R (R Z5740 u50 50) u56 56) u114 114) u120 120)⟩,⟨⟨(R u65 Z849 65),(R Z7322 u28 28),(R u65 Z849 65),(R u65 Z849 65)⟩,Z1953,Z3384,Z6060⟩⟩,⟨⟨⟨(R u65 Z62 65),Z6442,(R u65 Z62 65),(R u65 Z62 65)⟩,(R u7 Z1145 7),Z2261,Z3830⟩,⟨⟨(R u65 Z415 65),(R Z6700 u108 108),(R u65 Z415 65),(R u65 Z415 65)⟩,(R u63 Z1557 63),(R u20 Z2686 20),Z5224⟩,⟨⟨(R u80 Z689 80),Z6903,(R u80 Z689 80),(R u80 Z689 80)⟩,Z1824,Z3106,(R (R Z5858 u50 50) u114 114)⟩,⟨⟨(R u27 (R u20 Z919 20) 27),(R Z7529 u28 28),(R u27 (R u20 Z919 20) 27),(R u27 (R u20 Z919 20) 27)⟩,(R u7 Z1987 7),Z3512,Z6136⟩⟩,⟨⟨⟨(R (R Z188 u67 67) u84 84),Z6500,(R (R Z188 u67 67) u84 84),(R (R Z188 u67 67) u84 84)⟩,(R u20 Z1183 20),(R u62 Z2360 62),Z3876⟩,⟨⟨Z479,Z6794,Z479,Z479⟩,(R u80 Z1638 80),Z2770,(R (R Z5307 u56 56) u120 120)⟩,⟨⟨(R u71 Z746 71),Z7082,(R u71 Z746 71),(R u71 Z746 71)⟩,Z1860,(R u126 Z3206 126),Z5984⟩,⟨⟨(R u20 Z986 20),(R Z7612 u99 99),(R u20 Z986 20),(R u20 Z986 20)⟩,(R Z2053 u56 56),Z3579,Z6240⟩⟩,⟨⟨⟨(R u7 Z304 7),(R (R Z6542 u28 28) u99 99),(R u7 Z304 7),(R u7 Z304 7)⟩,(R u27 Z1358 27),(R (R Z2478 u16 16) u64 64),(R (R Z4862 u50 50) u114 114)⟩,⟨⟨Z550,(R Z6839 u28 28),Z550,Z550⟩,(R u65 Z1694 65),(R (R Z2873 u120 120) u127 127),(R (R Z5581 u56 56) u120 120)⟩,⟨⟨(R u80 Z803 80),Z7123,(R u80 Z803 80),(R u80 Z803 80)⟩,(R Z1918 u109 109),Z3326,(R Z6016 u108 108)⟩,⟨⟨Z1067,Z7725,Z1067,Z1067⟩,(R u121 (R u107 Z2112 107) 121),Z3647,Z6356⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u69 69),Z6416,(R (R (R u65 Z34 65) u67 67) u69 69),(R (R (R u65 Z34 65) u67 67) u69 69)⟩,⟨Z1123,Z7810,Z1123,Z1123⟩,(R (R u107 Z2238 107) u108 108),Z3759⟩,⟨⟨(R u71 Z363 71),(R Z6636 u99 99),(R u71 Z363 71),(R u71 Z363 71)⟩,Z1497,(R Z2635 u59 59),(R (R Z5009 u56 56) u120 120)⟩,⟨⟨(R Z646 u69 69),Z6889,(R Z646 u69 69),(R Z646 u69 69)⟩,(R Z1764 u114 114),(R u121 Z2963 121),(R (R Z5774 u50 50) u114 114)⟩,⟨⟨(R u65 Z856 65),(R Z7497 u108 108),(R u65 Z856 65),(R u65 Z856 65)⟩,Z1963,Z3412,Z6080⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z6456 u28 28),(R u65 Z66 65),(R u65 Z66 65)⟩,(R u71 Z1158 71),(R Z2267 u43 43),Z3858⟩,⟨⟨(R u65 Z424 65),Z6719,(R u65 Z424 65),(R u65 Z424 65)⟩,Z1581,(R (R (R Z2715 u84 84) u114 114) u120 120),(R (R Z5244 u56 56) u120 120)⟩,⟨⟨(R u7 Z716 7),(R Z6955 u108 108),(R u7 Z716 7),(R u7 Z716 7)⟩,Z1828,(R Z3121 u108 108),Z5954⟩,⟨⟨(R (R Z966 u67 67) u84 84),(R Z7584 u108 108),(R (R Z966 u67 67) u84 84),(R (R Z966 u67 67) u84 84)⟩,(R u7 Z1995 7),Z3524,Z6168⟩⟩,⟨⟨⟨(R (R Z192 u67 67) u84 84),Z6510,(R (R Z192 u67 67) u84 84),(R (R Z192 u67 67) u84 84)⟩,Z1222,(R u62 Z2367 62),Z3881⟩,⟨⟨Z488,Z6804,Z488,Z488⟩,(R u80 Z1644 80),(R u62 Z2781 62),Z5519⟩,⟨⟨(R u80 Z785 80),Z7087,(R u80 Z785 80),(R u80 Z785 80)⟩,(R Z1867 u99 99),(R (R u63 (R (R Z3232 u59 59) u61 61) 63) u64 64),(R Z5992 u28 28)⟩,⟨⟨(R (R u20 Z996 20) u28 28),(R Z7633 u28 28),(R (R u20 Z996 20) u28 28),(R (R u20 Z996 20) u28 28)⟩,Z2067,Z3614,(R Z6254 u28 28)⟩⟩,⟨⟨⟨(R u71 Z320 71),(R Z6552 u28 28),(R u71 Z320 71),(R u71 Z320 71)⟩,(R (R (R Z1441 u84 84) u90 90) u91 91),(R u80 Z2490 80),(R (R Z4889 u50 50) u114 114)⟩,⟨⟨Z574,(R (R Z6844 u28 28) u108 108),Z574,Z574⟩,Z1723,(R Z2877 u127 127),(R (R Z5638 u50 50) u114 114)⟩,⟨⟨(R u80 Z807 80),(R Z7145 u99 99),(R u80 Z807 80),(R u80 Z807 80)⟩,(R (R Z1922 u69 69) u109 109),Z3341,Z6026⟩,⟨⟨(R Z1074 u69 69),(R Z7736 u28 28),(R Z1074 u69 69),(R Z1074 u69 69)⟩,(R u121 (R u107 Z2125 107) 121),Z3665,(R Z6364 u28 28)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z6380,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z1082,(R (R Z7749 u28 28) u99 99),Z1082,Z1082⟩,(R Z2157 u58 58),Z3708⟩,⟨⟨(R u71 Z332 71),(R Z6568 u28 28),(R u71 Z332 71),(R u71 Z332 71)⟩,Z1447,(R u121 Z2547 121),(R (R Z4901 u56 56) u120 120)⟩,⟨⟨(R u80 Z583 80),(R Z6859 u108 108),(R u80 Z583 80),(R u80 Z583 80)⟩,Z1740,(R u121 Z2952 121),(R (R Z5693 u50 50) u114 114)⟩,⟨⟨(R u1 Z817 1),Z7158,(R u1 Z817 1),(R u1 Z817 1)⟩,Z1928,Z3359,Z6040⟩⟩,⟨⟨⟨(R u1 Z39 1),Z6426,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1128,(R Z7825 u99 99),Z1128,Z1128⟩,Z2254,Z3789⟩,⟨⟨(R u80 (R u71 Z368 71) 80),(R Z6660 u108 108),(R u80 (R u71 Z368 71) 80),(R u80 (R u71 Z368 71) 80)⟩,(R u126 Z1536 126),(R Z2662 u99 99),(R (R Z5036 u50 50) u114 114)⟩,⟨⟨Z652,(R Z6894 u99 99),Z652,Z652⟩,(R (R Z1791 u3 3) u43 43),(R u121 (R u107 Z3047 107) 121),(R (R Z5838 u50 50) u114 114)⟩,⟨⟨(R (R Z911 u84 84) u90 90),Z7517,(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,(R Z1974 u110 110),Z3424,Z6114⟩⟩,⟨⟨⟨(R u65 Z71 65),Z6476,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u71 Z1169 71),(R (R u45 Z2318 45) u61 61),Z3863⟩,⟨⟨Z440,Z6737,Z440,Z440⟩,(R (R Z1604 u91 91) u127 127),Z2735,(R (R Z5292 u50 50) u114 114)⟩,⟨⟨(R u7 Z725 7),(R Z6988 u108 108),(R u7 Z725 7),(R u7 Z725 7)⟩,Z1833,(R u126 Z3195 126),Z5964⟩,⟨⟨(R u20 Z973 20),(R Z7591 u28 28),(R u20 Z973 20),(R u20 Z973 20)⟩,(R u71 Z2013 71),Z3566,(R Z6196 u28 28)⟩⟩,⟨⟨⟨Z287,Z6524,Z287,Z287⟩,(R (R Z1234 u84 84) u120 120),(R u107 Z2432 107),(R (R Z4778 u50 50) u114 114)⟩,⟨⟨Z493,Z6816,Z493,Z493⟩,Z1654,(R (R Z2821 u114 114) u120 120),(R (R Z5545 u50 50) u114 114)⟩,⟨⟨(R u80 Z796 80),Z7099,(R u80 Z796 80),(R u80 Z796 80)⟩,(R u45 Z1876 45),(R u126 Z3306 126),(R Z6002 u99 99)⟩,⟨⟨(R Z1049 u5 5),(R Z7689 u28 28),(R Z1049 u5 5),(R Z1049 u5 5)⟩,(R Z2080 u120 120),Z3632,Z6272⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u3 3) u5 5),Z6394,(R (R (R u1 Z18 1) u3 3) u5 5),(R (R (R u1 Z18 1) u3 3) u5 5)⟩,⟨Z1108,(R Z7760 u28 28),Z1108,Z1108⟩,(R (R Z2185 u108 108) u110 110),Z3727⟩,⟨⟨(R u7 Z337 7),Z6584,(R u7 Z337 7),(R u7 Z337 7)⟩,(R (R (R Z1472 u25 25) u30 30) u61 61),(R Z2556 u114 114),Z4935⟩,⟨⟨Z599,(R Z6874 u108 108),Z599,Z599⟩,Z1753,(R u121 Z2956 121),(R (R Z5711 u50 50) u114 114)⟩,⟨⟨(R u65 Z843 65),Z7227,(R u65 Z843 65),(R u65 Z843 65)⟩,Z1940,Z3378,Z6052⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z6434 u108 108),(R u1 Z43 1),(R u1 Z43 1)⟩,(R u7 Z1139 7),Z2258,Z3821⟩,⟨⟨(R u1 Z389 1),Z6682,(R u1 Z389 1),(R u1 Z389 1)⟩,(R Z1547 u90 90),Z2666,(R (R Z5043 u50 50) u114 114)⟩,⟨⟨(R u80 Z679 80),Z6898,(R u80 Z679 80),(R u80 Z679 80)⟩,Z1821,(R (R (R (R Z3093 u28 28) u58 58) u59 59) u64 64),(R (R Z5844 u56 56) u120 120)⟩,⟨⟨(R (R Z915 u90 90) u114 114),(R (R Z7524 u28 28) u99 99),(R (R Z915 u90 90) u114 114),(R (R Z915 u90 90) u114 114)⟩,(R u7 Z1981 7),Z3443,Z6126⟩⟩,⟨⟨⟨(R Z163 u3 3),(R Z6494 u28 28),(R Z163 u3 3),(R Z163 u3 3)⟩,(R u71 Z1175 71),(R u62 (R u45 Z2354 45) 62),Z3873⟩,⟨⟨Z462,(R Z6744 u108 108),Z462,Z462⟩,(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64),Z2766,(R (R (R (R Z5300 u50 50) u56 56) u114 114) u120 120)⟩,⟨⟨(R u80 (R u71 Z740 71) 80),Z7040,(R u80 (R u71 Z740 71) 80),(R u80 (R u71 Z740 71) 80)⟩,Z1838,(R u126 Z3201 126),Z5976⟩,⟨⟨(R u20 Z980 20),(R Z7595 u28 28),(R u20 Z980 20),(R u20 Z980 20)⟩,Z2030,Z3572,Z6216⟩⟩,⟨⟨⟨(R Z294 u69 69),(R Z6534 u28 28),(R Z294 u69 69),(R Z294 u69 69)⟩,(R (R (R (R u26 (R Z1310 u25 25) 26) u28 28) u30 30) u58 58),Z2459,Z4839⟩,⟨⟨(R (R Z540 u67 67) u91 91),Z6834,(R (R Z540 u67 67) u91 91),(R (R Z540 u67 67) u91 91)⟩,(R u1 Z1672 1),Z2863,(R (R Z5575 u50 50) u114 114)⟩,⟨⟨(R u80 Z800 80),Z7105,(R u80 Z800 80),(R u80 Z800 80)⟩,(R Z1894 u5 5),Z3321,Z6010⟩,⟨⟨Z1056,(R Z7695 u28 28),Z1056,Z1056⟩,(R u57 (R u45 Z2089 45) 57),Z3642,Z6350⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z6408,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1118,(R (R Z7799 u99 99) u108 108),Z1118,Z1118⟩,(R u107 Z2234 107),Z3735⟩,⟨⟨(R u7 Z344 7),(R Z6616 u108 108),(R u7 Z344 7),(R u7 Z344 7)⟩,Z1490,Z2620,Z5000⟩,⟨⟨(R Z620 u5 5),Z6885,(R Z620 u5 5),(R Z620 u5 5)⟩,(R Z1761 u114 114),(R u121 Z2960 121),(R (R Z5741 u50 50) u114 114)⟩,⟨⟨(R u65 Z851 65),(R Z7357 u28 28),(R u65 Z851 65),(R u65 Z851 65)⟩,Z1954,Z3385,(R Z6062 u28 28)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z6448,(R u65 Z63 65),(R u65 Z63 65)⟩,(R u7 Z1146 7),Z2262,Z3833⟩,⟨⟨(R u65 Z418 65),Z6708,(R u65 Z418 65),(R u65 Z418 65)⟩,(R u63 (R u27 Z1560 27) 63),Z2700,Z5231⟩,⟨⟨(R u80 Z692 80),Z6905,(R u80 Z692 80),(R u80 Z692 80)⟩,Z1825,Z3115,(R (R (R (R Z5860 u50 50) u56 56) u114 114) u120 120)⟩,⟨⟨(R u27 (R u20 Z926 20) 27),(R Z7568 u28 28),(R u27 (R u20 Z926 20) 27),(R u27 (R u20 Z926 20) 27)⟩,(R u7 Z1990 7),Z3517,Z6148⟩⟩,⟨⟨⟨(R Z189 u67 67),Z6502,(R Z189 u67 67),(R Z189 u67 67)⟩,(R u20 Z1193 20),(R u62 Z2362 62),Z3877⟩,⟨⟨Z481,Z6795,Z481,Z481⟩,(R u80 Z1640 80),Z2771,Z5509⟩,⟨⟨(R u71 Z748 71),Z7083,(R u71 Z748 71),(R u71 Z748 71)⟩,Z1863,(R u126 Z3208 126),Z5986⟩,⟨⟨(R u20 Z989 20),Z7621,(R u20 Z989 20),(R u20 Z989 20)⟩,(R Z2055 u56 56),Z3589,Z6244⟩⟩,⟨⟨⟨(R u7 Z306 7),(R (R Z6544 u28 28) u99 99),(R u7 Z306 7),(R u7 Z306 7)⟩,(R (R (R u27 (R Z1363 u25 25) 27) u28 28) u59 59),(R (R Z2480 u16 16) u64 64),(R (R Z4865 u56 56) u120 120)⟩,⟨⟨Z555,(R Z6840 u28 28),Z555,Z555⟩,(R u65 Z1695 65),(R Z2874 u120 120),(R (R Z5595 u56 56) u120 120)⟩,⟨⟨(R u80 Z804 80),(R Z7124 u108 108),(R u80 Z804 80),(R u80 Z804 80)⟩,(R (R Z1919 u69 69) u109 109),Z3328,Z6018⟩,⟨⟨(R Z1070 u69 69),(R Z7728 u108 108),(R Z1070 u69 69),(R Z1070 u69 69)⟩,(R u121 Z2117 121),Z3651,Z6358⟩⟩⟩,⟨⟨⟨⟨Z35,Z6418,Z35,Z35⟩,⟨Z1124,(R Z7813 u108 108),Z1124,Z1124⟩,(R (R u107 (R Z2239 u99 99) 107) u108 108),Z3760⟩,⟨⟨(R u71 Z364 71),(R (R Z6640 u99 99) u108 108),(R u71 Z364 71),(R u71 Z364 71)⟩,Z1498,Z2643,Z5014⟩,⟨⟨(R (R Z647 u69 69) u109 109),Z6890,(R (R Z647 u69 69) u109 109),(R (R Z647 u69 69) u109 109)⟩,(R (R Z1787 u3 3) u43 43),(R u121 Z2964 121),(R (R Z5775 u50 50) u114 114)⟩,⟨⟨Z859,Z7499,Z859,Z859⟩,Z1966,Z3413,Z6084⟩⟩,⟨⟨⟨(R u65 Z67 65),Z6460,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u71 Z1161 71),(R u45 Z2304 45),Z3859⟩,⟨⟨(R u65 Z427 65),Z6720,(R u65 Z427 65),(R u65 Z427 65)⟩,Z1582,(R (R (R Z2718 u84 84) u114 114) u120 120),(R (R Z5262 u50 50) u114 114)⟩,⟨⟨(R u7 Z719 7),(R Z6961 u28 28),(R u7 Z719 7),(R u7 Z719 7)⟩,Z1829,(R u126 (R u121 Z3155 121) 126),Z5956⟩,⟨⟨(R (R (R Z967 u67 67) u84 84) u91 91),Z7586,(R (R (R Z967 u67 67) u84 84) u91 91),(R (R (R Z967 u67 67) u84 84) u91 91)⟩,(R u7 Z1996 7),Z3525,Z6172⟩⟩,⟨⟨⟨Z247,Z6512,Z247,Z247⟩,(R Z1229 u84 84),(R u62 Z2368 62),Z3882⟩,⟨⟨(R Z489 u90 90),Z6807,(R Z489 u90 90),(R Z489 u90 90)⟩,(R u80 Z1646 80),(R u62 Z2792 62),Z5527⟩,⟨⟨(R u80 Z787 80),Z7090,(R u80 Z787 80),(R u80 Z787 80)⟩,(R (R Z1868 u99 99) u108 108),(R (R u63 (R (R Z3233 u59 59) u61 61) 63) u64 64),Z5994⟩,⟨⟨Z1023,(R Z7639 u108 108),Z1023,Z1023⟩,Z2069,Z3615,(R Z6256 u28 28)⟩⟩,⟨⟨⟨(R u71 Z321 71),(R (R Z6554 u28 28) u108 108),(R u71 Z321 71),(R u71 Z321 71)⟩,(R (R (R Z1442 u84 84) u90 90) u91 91),(R u80 Z2500 80),(R (R Z4890 u50 50) u114 114)⟩,⟨⟨Z575,(R Z6846 u28 28),Z575,Z575⟩,Z1734,(R (R (R (R u57 (R Z2948 u25 25) 57) u58 58) u59 59) u61 61),(R (R (R (R Z5640 u50 50) u56 56) u114 114) u120 120)⟩,⟨⟨(R u80 Z808 80),Z7146,(R u80 Z808 80),(R u80 Z808 80)⟩,(R (R Z1923 u69 69) u109 109),Z3351,Z6028⟩,⟨⟨(R Z1075 u69 69),(R (R Z7737 u28 28) u108 108),(R Z1075 u69 69),(R Z1075 u69 69)⟩,Z2136,Z3689,Z6368⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z6382,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1088,(R (R (R Z7750 u28 28) u99 99) u108 108),Z1088,Z1088⟩,(R Z2159 u58 58),Z3710⟩,⟨⟨(R u71 (R (R Z333 u67 67) u69 69) 71),Z6572,(R u71 (R (R Z333 u67 67) u69 69) 71),(R u71 (R (R Z333 u67 67) u69 69) 71)⟩,Z1461,(R u121 Z2548 121),Z4926⟩,⟨⟨(R u80 Z584 80),(R Z6864 u99 99),(R u80 Z584 80),(R u80 Z584 80)⟩,Z1743,(R u121 Z2953 121),(R (R (R (R Z5695 u50 50) u56 56) u114 114) u120 120)⟩,⟨⟨(R u1 Z823 1),Z7203,(R u1 Z823 1),(R u1 Z823 1)⟩,Z1931,Z3372,Z6046⟩⟩,⟨⟨⟨(R u1 Z40 1),Z6428,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1129,(R (R Z7828 u99 99) u108 108),Z1129,Z1129⟩,Z2255,Z3805⟩,⟨⟨(R u80 (R u71 Z369 71) 80),Z6664,(R u80 (R u71 Z369 71) 80),(R u80 (R u71 Z369 71) 80)⟩,(R u126 Z1541 126),(R Z2663 u99 99),(R (R Z5039 u56 56) u120 120)⟩,⟨⟨Z657,Z6895,Z657,Z657⟩,Z1818,(R u121 (R u107 Z3058 107) 121),(R (R Z5839 u50 50) u114 114)⟩,⟨⟨(R (R (R Z912 u84 84) u90 90) u114 114),(R Z7518 u108 108),(R (R (R Z912 u84 84) u90 90) u114 114),(R (R (R Z912 u84 84) u90 90) u114 114)⟩,(R Z1975 u110 110),Z3425,Z6118⟩⟩,⟨⟨⟨Z141,(R Z6480 u108 108),Z141,Z141⟩,(R u71 Z1171 71),(R (R u45 Z2319 45) u61 61),Z3864⟩,⟨⟨(R u26 Z452 26),Z6740,(R u26 Z452 26),(R u26 Z452 26)⟩,(R (R Z1605 u91 91) u127 127),(R Z2740 u61 61),(R (R Z5295 u56 56) u120 120)⟩,⟨⟨(R u80 (R u71 Z733 71) 80),(R Z6996 u28 28),(R u80 (R u71 Z733 71) 80),(R u80 (R u71 Z733 71) 80)⟩,Z1835,(R u126 Z3197 126),Z5966⟩,⟨⟨(R u20 Z974 20),(R Z7592 u28 28),(R u20 Z974 20),(R u20 Z974 20)⟩,(R u71 Z2018 71),Z3568,Z6200⟩⟩,⟨⟨⟨Z290,Z6526,Z290,Z290⟩,(R u121 Z1279 121),(R u107 Z2434 107),Z4813⟩,⟨⟨(R (R Z515 u3 3) u43 43),Z6818,(R (R Z515 u3 3) u43 43),(R (R Z515 u3 3) u43 43)⟩,Z1659,Z2825,(R (R Z5566 u50 50) u114 114)⟩,⟨⟨(R u80 Z797 80),(R Z7100 u99 99),(R u80 Z797 80),(R u80 Z797 80)⟩,(R u45 Z1879 45),(R (R Z3315 u120 120) u127 127),(R Z6004 u99 99)⟩,⟨⟨Z1051,(R Z7692 u28 28),Z1051,Z1051⟩,(R Z2081 u120 120),Z3633,Z6276⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z6400,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1113,(R Z7762 u28 28),Z1113,Z1113⟩,(R Z2187 u110 110),Z3729⟩,⟨⟨(R u7 Z338 7),Z6592,(R u7 Z338 7),(R u7 Z338 7)⟩,Z1476,Z2613,Z4966⟩,⟨⟨(R u45 Z606 45),Z6876,(R u45 Z606 45),(R u45 Z606 45)⟩,Z1756,(R u121 Z2957 121),Z5712⟩,⟨⟨(R u65 Z845 65),(R Z7248 u28 28),(R u65 Z845 65),(R u65 Z845 65)⟩,Z1943,Z3380,Z6056⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z6436 u108 108),(R u1 Z44 1),(R u1 Z44 1)⟩,(R u7 Z1141 7),Z2259,Z3823⟩,⟨⟨(R u1 Z392 1),Z6688,(R u1 Z392 1),(R u1 Z392 1)⟩,Z1553,Z2674,(R (R (R (R Z5044 u50 50) u56 56) u114 114) u120 120)⟩,⟨⟨(R u80 Z680 80),Z6899,(R u80 Z680 80),(R u80 Z680 80)⟩,Z1822,(R (R (R (R Z3094 u28 28) u58 58) u59 59) u64 64),(R (R (R (R Z5854 u50 50) u56 56) u114 114) u120 120)⟩,⟨⟨(R (R (R Z916 u84 84) u90 90) u114 114),(R Z7526 u28 28),(R (R (R Z916 u84 84) u90 90) u114 114),(R (R (R Z916 u84 84) u90 90) u114 114)⟩,(R u7 Z1984 7),Z3451,(R Z6130 u28 28)⟩⟩,⟨⟨⟨Z182,(R Z6496 u28 28),Z182,Z182⟩,Z1177,(R u62 (R u45 Z2356 45) 62),Z3874⟩,⟨⟨Z470,Z6746,Z470,Z470⟩,(R u80 Z1635 80),Z2767,(R (R Z5301 u50 50) u114 114)⟩,⟨⟨(R u71 Z742 71),Z7055,(R u71 Z742 71),(R u71 Z742 71)⟩,Z1856,(R u126 Z3203 126),Z5978⟩,⟨⟨(R u20 Z982 20),(R Z7596 u28 28),(R u20 Z982 20),(R u20 Z982 20)⟩,Z2041,Z3574,Z6224⟩⟩,⟨⟨⟨(R Z295 u69 69),(R Z6536 u28 28),(R Z295 u69 69),(R Z295 u69 69)⟩,(R (R (R (R u26 (R Z1311 u25 25) 26) u28 28) u30 30) u58 58),(R Z2475 u64 64),(R (R Z4843 u50 50) u114 114)⟩,⟨⟨Z546,(R Z6835 u108 108),Z546,Z546⟩,(R u1 Z1674 1),Z2864,Z5577⟩,⟨⟨(R u80 Z801 80),Z7107,(R u80 Z801 80),(R u80 Z801 80)⟩,Z1900,Z3322,Z6012⟩,⟨⟨Z1058,Z7703,Z1058,Z1058⟩,(R u57 (R u45 Z2100 45) 57),Z3644,Z6352⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z6410 u28 28),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1119,(R Z7801 u99 99),Z1119,Z1119⟩,(R (R u107 (R Z2236 u99 99) 107) u108 108),Z3737⟩,⟨⟨(R u71 Z361 71),Z6622,(R u71 Z361 71),(R u71 Z361 71)⟩,Z1495,Z2623,(R (R Z5006 u50 50) u114 114)⟩,⟨⟨Z628,Z6887,Z628,Z628⟩,(R Z1762 u114 114),(R u121 Z2961 121),(R (R Z5768 u50 50) u114 114)⟩,⟨⟨(R u65 Z853 65),Z7490,(R u65 Z853 65),(R u65 Z853 65)⟩,Z1957,Z3388,Z6068⟩⟩,⟨⟨⟨(R u65 Z64 65),Z6450,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u7 Z1148 7),(R Z2264 u43 43),Z3835⟩,⟨⟨(R u65 Z421 65),Z6713,(R u65 Z421 65),(R u65 Z421 65)⟩,(R u63 (R u27 Z1566 27) 63),(R (R Z2713 u114 114) u120 120),(R (R Z5232 u56 56) u120 120)⟩,⟨⟨(R Z703 u110 110),Z6906,(R Z703 u110 110),(R Z703 u110 110)⟩,Z1826,(R Z3118 u108 108),(R (R Z5866 u56 56) u120 120)⟩,⟨⟨Z956,(R Z7578 u28 28),Z956,Z956⟩,(R u7 Z1992 7),Z3519,Z6152⟩⟩,⟨⟨⟨(R (R Z190 u67 67) u84 84),(R Z6506 u99 99),(R (R Z190 u67 67) u84 84),(R (R Z190 u67 67) u84 84)⟩,(R Z1206 u56 56),(R u62 Z2364 62),Z3879⟩,⟨⟨Z484,(R Z6796 u28 28),Z484,Z484⟩,Z1641,Z2772,Z5517⟩,⟨⟨(R u71 Z749 71),Z7084,(R u71 Z749 71),(R u71 Z749 71)⟩,(R (R Z1865 u99 99) u108 108),(R u126 (R Z3210 u110 110) 126),Z5988⟩,⟨⟨(R (R u20 Z992 20) u28 28),Z7622,(R (R u20 Z992 20) u28 28),(R (R u20 Z992 20) u28 28)⟩,Z2057,Z3591,Z6248⟩⟩,⟨⟨⟨(R u7 Z315 7),(R Z6548 u28 28),(R u7 Z315 7),(R u7 Z315 7)⟩,(R (R (R u27 (R Z1365 u25 25) 27) u28 28) u59 59),Z2488,(R (R Z4883 u50 50) u114 114)⟩,⟨⟨Z561,(R (R Z6841 u28 28) u99 99),Z561,Z561⟩,(R u65 Z1703 65),(R (R Z2875 u120 120) u127 127),(R (R Z5614 u56 56) u120 120)⟩,⟨⟨(R u80 Z805 80),Z7126,(R u80 Z805 80),(R u80 Z805 80)⟩,(R Z1920 u69 69),Z3333,Z6020⟩,⟨⟨(R Z1072 u69 69),(R (R Z7734 u28 28) u99 99),(R Z1072 u69 69),(R Z1072 u69 69)⟩,(R u121 Z2119 121),Z3661,Z6360⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z6420,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1125,(R Z7821 u99 99),Z1125,Z1125⟩,(R (R u107 (R Z2240 u99 99) 107) u108 108),Z3762⟩,⟨⟨(R u80 (R u71 Z365 71) 80),(R Z6646 u99 99),(R u80 (R u71 Z365 71) 80),(R u80 (R u71 Z365 71) 80)⟩,Z1499,Z2646,(R (R Z5015 u50 50) u114 114)⟩,⟨⟨(R (R Z649 u69 69) u109 109),(R Z6891 u28 28),(R (R Z649 u69 69) u109 109),(R (R Z649 u69 69) u109 109)⟩,(R Z1788 u3 3),(R u126 (R u121 Z2992 121) 126),(R (R (R (R Z5776 u50 50) u56 56) u114 114) u120 120)⟩,⟨⟨Z864,(R Z7502 u28 28),Z864,Z864⟩,Z1969,Z3415,(R Z6088 u108 108)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z6464,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u71 Z1163 71),(R u45 Z2310 45),Z3860⟩,⟨⟨(R u65 Z430 65),Z6732,(R u65 Z430 65),(R u65 Z430 65)⟩,(R (R Z1601 u91 91) u127 127),Z2719,(R (R Z5271 u50 50) u114 114)⟩,⟨⟨(R u7 Z720 7),(R Z6972 u28 28),(R u7 Z720 7),(R u7 Z720 7)⟩,Z1830,(R u126 (R u121 Z3157 121) 126),Z5958⟩,⟨⟨(R (R (R Z968 u67 67) u84 84) u91 91),(R Z7588 u28 28),(R (R (R Z968 u67 67) u84 84) u91 91),(R (R (R Z968 u67 67) u84 84) u91 91)⟩,(R u7 Z1997 7),Z3550,Z6188⟩⟩,⟨⟨⟨(R Z268 u5 5),Z6514,(R Z268 u5 5),(R Z268 u5 5)⟩,(R (R Z1230 u84 84) u120 120),Z2401,Z3883⟩,⟨⟨(R Z490 u90 90),(R Z6808 u28 28),(R Z490 u90 90),(R Z490 u90 90)⟩,(R u80 Z1649 80),(R u126 Z2806 126),(R (R Z5529 u56 56) u120 120)⟩,⟨⟨(R u80 Z788 80),(R Z7091 u108 108),(R u80 Z788 80),(R u80 Z788 80)⟩,(R (R Z1869 u99 99) u108 108),(R (R u63 (R (R Z3234 u59 59) u61 61) 63) u64 64),Z5996⟩,⟨⟨(R Z1044 u5 5),(R Z7647 u28 28),(R Z1044 u5 5),(R Z1044 u5 5)⟩,Z2074,Z3616,Z6260⟩⟩,⟨⟨⟨(R u71 Z322 71),(R Z6560 u28 28),(R u71 Z322 71),(R u71 Z322 71)⟩,(R (R (R Z1444 u84 84) u90 90) u91 91),(R (R Z2501 u108 108) u110 110),(R (R (R (R Z4891 u50 50) u56 56) u114 114) u120 120)⟩,⟨⟨(R u80 Z577 80),Z6854,(R u80 Z577 80),(R u80 Z577 80)⟩,(R Z1735 u50 50),(R u121 Z2949 121),(R (R Z5641 u50 50) u114 114)⟩,⟨⟨(R u80 Z809 80),Z7147,(R u80 Z809 80),(R u80 Z809 80)⟩,Z1924,Z3352,Z6030⟩,⟨⟨Z1076,(R (R Z7741 u28 28) u99 99),Z1076,Z1076⟩,Z2140,Z3690,Z6370⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z6384,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1103,(R Z7754 u28 28),Z1103,Z1103⟩,(R Z2161 u58 58),Z3713⟩,⟨⟨Z334,(R Z6576 u99 99),Z334,Z334⟩,(R (R (R Z1469 u25 25) u30 30) u61 61),(R u121 Z2550 121),Z4927⟩,⟨⟨Z586,(R (R Z6865 u99 99) u108 108),Z586,Z586⟩,Z1749,(R u121 Z2954 121),(R (R Z5696 u50 50) u114 114)⟩,⟨⟨(R u1 Z830 1),Z7204,(R u1 Z830 1),(R u1 Z830 1)⟩,Z1937,Z3373,Z6048⟩⟩,⟨⟨⟨(R u1 Z41 1),Z6430,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u7 Z1132 7),Z7842,(R u7 Z1132 7),(R u7 Z1132 7)⟩,Z2256,Z3806⟩,⟨⟨(R u71 Z370 71),Z6672,(R u71 Z370 71),(R u71 Z370 71)⟩,(R u126 Z1542 126),(R Z2664 u99 99),Z5040⟩,⟨⟨(R (R Z675 u16 16) u30 30),Z6896,(R (R Z675 u16 16) u30 30),(R (R Z675 u16 16) u30 30)⟩,Z1819,Z3071,(R (R (R (R Z5840 u50 50) u56 56) u114 114) u120 120)⟩,⟨⟨(R (R Z913 u84 84) u114 114),Z7520,(R (R Z913 u84 84) u114 114),(R (R Z913 u84 84) u114 114)⟩,(R Z1976 u110 110),Z3427,Z6120⟩⟩,⟨⟨⟨(R u20 Z160 20),Z6484,(R u20 Z160 20),(R u20 Z160 20)⟩,(R u71 Z1172 71),(R (R u45 Z2320 45) u61 61),Z3866⟩,⟨⟨(R u26 Z456 26),(R Z6741 u99 99),(R u26 Z456 26),(R u26 Z456 26)⟩,Z1606,(R Z2741 u61 61),(R (R Z5298 u50 50) u114 114)⟩,⟨⟨(R u80 (R u71 Z736 71) 80),(R (R Z6997 u28 28) u108 108),(R u80 (R u71 Z736 71) 80),(R u80 (R u71 Z736 71) 80)⟩,Z1836,(R u126 Z3199 126),Z5968⟩,⟨⟨(R u20 Z976 20),(R (R Z7593 u28 28) u108 108),(R u20 Z976 20),(R u20 Z976 20)⟩,(R u71 Z2019 71),Z3569,(R Z6208 u99 99)⟩⟩,⟨⟨⟨Z292,Z6530,Z292,Z292⟩,(R u121 Z1280 121),(R (R Z2451 u109 109) u127 127),(R (R Z4820 u50 50) u114 114)⟩,⟨⟨(R u107 Z523 107),(R Z6829 u28 28),(R u107 Z523 107),(R u107 Z523 107)⟩,(R u1 Z1663 1),(R u63 Z2836 63),(R (R Z5569 u56 56) u120 120)⟩,⟨⟨(R u80 Z798 80),Z7102,(R u80 Z798 80),(R u80 Z798 80)⟩,(R u45 Z1885 45),Z3317,Z6006⟩,⟨⟨Z1053,(R (R Z7693 u28 28) u108 108),Z1053,Z1053⟩,(R Z2082 u120 120),Z3635,Z6284⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z6404,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1114,(R (R Z7764 u28 28) u108 108),Z1114,Z1114⟩,(R (R Z2188 u108 108) u110 110),Z3732⟩,⟨⟨(R u7 Z340 7),Z6600,(R u7 Z340 7),(R u7 Z340 7)⟩,Z1479,Z2616,Z4995⟩,⟨⟨(R u45 Z609 45),(R Z6879 u108 108),(R u45 Z609 45),(R u45 Z609 45)⟩,(R Z1759 u114 114),(R u121 Z2958 121),(R (R Z5732 u50 50) u114 114)⟩,⟨⟨(R u65 Z847 65),(R Z7252 u28 28),(R u65 Z847 65),(R u65 Z847 65)⟩,Z1951,Z3382,Z6058⟩⟩,⟨⟨⟨(R u1 Z45 1),Z6440,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u7 Z1143 7),Z2260,Z3825⟩,⟨⟨(R u1 Z398 1),(R Z6694 u108 108),(R u1 Z398 1),(R u1 Z398 1)⟩,(R u27 Z1554 27),(R u20 Z2675 20),(R (R Z5045 u50 50) u114 114)⟩,⟨⟨Z683,Z6900,Z683,Z683⟩,Z1823,(R (R (R Z3097 u28 28) u58 58) u64 64),(R (R (R (R Z5857 u50 50) u56 56) u114 114) u120 120)⟩,⟨⟨Z917,(R (R Z7527 u28 28) u108 108),Z917,Z917⟩,(R u7 Z1986 7),Z3454,(R Z6132 u28 28)⟩⟩,⟨⟨⟨Z185,Z6498,Z185,Z185⟩,Z1182,(R u62 (R u45 Z2358 45) 62),Z3875⟩,⟨⟨Z473,Z6793,Z473,Z473⟩,Z1637,Z2769,(R (R Z5304 u56 56) u120 120)⟩,⟨⟨(R u71 Z745 71),Z7057,(R u71 Z745 71),(R u71 Z745 71)⟩,Z1857,(R u126 Z3204 126),Z5980⟩,⟨⟨(R u20 Z983 20),Z7603,(R u20 Z983 20),(R u20 Z983 20)⟩,Z2052,Z3575,Z6232⟩⟩,⟨⟨⟨(R Z296 u69 69),(R Z6538 u28 28),(R Z296 u69 69),(R Z296 u69 69)⟩,(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58),(R (R Z2477 u16 16) u64 64),Z4854⟩,⟨⟨Z548,Z6837,Z548,Z548⟩,(R u65 Z1692 65),(R (R Z2872 u120 120) u127 127),(R (R Z5578 u56 56) u120 120)⟩,⟨⟨(R u80 Z802 80),Z7120,(R u80 Z802 80),(R u80 Z802 80)⟩,Z1903,Z3323,(R Z6014 u108 108)⟩,⟨⟨Z1064,(R Z7723 u108 108),Z1064,Z1064⟩,(R u57 (R u45 Z2102 45) 57),Z3645,Z6354⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R Z6412 u28 28),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1121,(R Z7808 u108 108),Z1121,Z1121⟩,(R (R u107 (R Z2237 u99 99) 107) u108 108),Z3756⟩,⟨⟨(R u80 (R u71 Z362 71) 80),(R Z6632 u99 99),(R u80 (R u71 Z362 71) 80),(R u80 (R u71 Z362 71) 80)⟩,Z1496,Z2632,Z5007⟩,⟨⟨Z631,Z6888,Z631,Z631⟩,(R Z1763 u114 114),(R u121 Z2962 121),(R (R Z5771 u56 56) u120 120)⟩,⟨⟨(R u65 Z854 65),(R Z7491 u28 28),(R u65 Z854 65),(R u65 Z854 65)⟩,Z1960,Z3390,(R Z6076 u99 99)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z6452,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u7 Z1149 7),(R Z2266 u43 43),Z3854⟩,⟨⟨(R u65 Z422 65),Z6717,(R u65 Z422 65),(R u65 Z422 65)⟩,(R u63 Z1569 63),(R (R (R Z2714 u84 84) u114 114) u120 120),(R (R Z5241 u50 50) u114 114)⟩,⟨⟨Z705,(R Z6949 u28 28),Z705,Z705⟩,Z1827,(R Z3120 u108 108),(R (R Z5869 u56 56) u120 120)⟩,⟨⟨(R (R (R Z964 u67 67) u84 84) u91 91),Z7579,(R (R (R Z964 u67 67) u84 84) u91 91),(R (R (R Z964 u67 67) u84 84) u91 91)⟩,(R u7 Z1993 7),Z3521,Z6160⟩⟩,⟨⟨⟨(R (R Z191 u67 67) u84 84),(R Z6508 u99 99),(R (R Z191 u67 67) u84 84),(R (R Z191 u67 67) u84 84)⟩,Z1210,(R u62 Z2365 62),Z3880⟩,⟨⟨(R Z487 u90 90),(R Z6802 u108 108),(R Z487 u90 90),(R Z487 u90 90)⟩,(R u80 Z1642 80),(R u62 Z2780 62),(R (R Z5518 u56 56) u120 120)⟩,⟨⟨(R u71 Z751 71),(R Z7085 u28 28),(R u71 Z751 71),(R u71 Z751 71)⟩,(R (R Z1866 u99 99) u108 108),(R u63 Z3231 63),(R Z5990 u28 28)⟩,⟨⟨(R (R u20 Z994 20) u28 28),(R Z7628 u108 108),(R (R u20 Z994 20) u28 28),(R (R u20 Z994 20) u28 28)⟩,Z2061,Z3613,Z6252⟩⟩,⟨⟨⟨(R u7 (R (R Z317 u3 3) u5 5) 7),(R Z6550 u28 28),(R u7 (R (R Z317 u3 3) u5 5) 7),(R u7 (R (R Z317 u3 3) u5 5) 7)⟩,Z1439,(R u80 Z2489 80),(R (R Z4886 u56 56) u120 120)⟩,⟨⟨(R u80 Z573 80),(R Z6843 u28 28),(R u80 Z573 80),(R u80 Z573 80)⟩,Z1712,(R (R Z2876 u120 120) u127 127),(R (R Z5635 u56 56) u120 120)⟩,⟨⟨(R u80 Z806 80),(R Z7132 u28 28),(R u80 Z806 80),(R u80 Z806 80)⟩,(R (R Z1921 u69 69) u109 109),Z3339,Z6022⟩,⟨⟨(R Z1073 u69 69),(R Z7735 u28 28),(R Z1073 u69 69),(R Z1073 u69 69)⟩,(R u121 (R u107 Z2123 107) 121),Z3663,(R Z6362 u28 28)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),(R Z6422 u99 99),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1126,(R Z7822 u99 99),Z1126,Z1126⟩,(R u107 (R Z2241 u99 99) 107),Z3763⟩,⟨⟨(R u71 Z366 71),(R Z6652 u99 99),(R u71 Z366 71),(R u71 Z366 71)⟩,(R u126 Z1530 126),(R Z2660 u99 99),Z5016⟩,⟨⟨(R (R Z650 u69 69) u109 109),Z6892,(R (R Z650 u69 69) u109 109),(R (R Z650 u69 69) u109 109)⟩,(R (R Z1789 u3 3) u43 43),(R u126 (R u121 Z2997 121) 126),(R (R Z5777 u50 50) u114 114)⟩,⟨⟨(R u26 (R u20 Z866 20) 26),(R Z7508 u108 108),(R u26 (R u20 Z866 20) 26),(R u26 (R u20 Z866 20) 26)⟩,(R Z1971 u110 110),Z3420,Z6092⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z6468 u99 99),(R u65 Z69 65),(R u65 Z69 65)⟩,(R u71 Z1165 71),(R u45 Z2313 45),Z3861⟩,⟨⟨(R u65 Z431 65),Z6734,(R u65 Z431 65),(R u65 Z431 65)⟩,(R (R Z1602 u91 91) u127 127),Z2723,(R (R Z5274 u56 56) u120 120)⟩,⟨⟨(R u7 Z722 7),(R Z6978 u108 108),(R u7 Z722 7),(R u7 Z722 7)⟩,Z1831,(R u62 Z3191 62),Z5960⟩,⟨⟨(R (R Z969 u67 67) u91 91),(R Z7589 u28 28),(R (R Z969 u67 67) u91 91),(R (R Z969 u67 67) u91 91)⟩,(R u71 Z2007 71),Z3563,Z6190⟩⟩,⟨⟨⟨(R Z269 u5 5),Z6516,(R Z269 u5 5),(R Z269 u5 5)⟩,(R (R Z1231 u84 84) u120 120),(R u63 (R u45 Z2404 45) 63),Z3886⟩,⟨⟨(R Z491 u90 90),Z6809,(R Z491 u90 90),(R Z491 u90 90)⟩,(R u80 Z1651 80),(R u126 Z2807 126),Z5537⟩,⟨⟨(R u80 Z791 80),Z7096,(R u80 Z791 80),(R u80 Z791 80)⟩,(R Z1870 u108 108),(R u126 Z3302 126),Z5998⟩,⟨⟨(R Z1046 u5 5),(R (R Z7648 u28 28) u108 108),(R Z1046 u5 5),(R Z1046 u5 5)⟩,(R Z2077 u120 120),Z3619,Z6264⟩⟩,⟨⟨⟨(R u71 Z330 71),(R Z6562 u28 28),(R u71 Z330 71),(R u71 Z330 71)⟩,(R (R Z1445 u84 84) u91 91),(R u57 Z2518 57),(R (R Z4892 u50 50) u114 114)⟩,⟨⟨(R u80 Z578 80),(R Z6856 u99 99),(R u80 Z578 80),(R u80 Z578 80)⟩,(R Z1736 u50 50),(R u121 Z2950 121),Z5665⟩,⟨⟨(R u80 Z810 80),(R Z7148 u108 108),(R u80 Z810 80),(R u80 Z810 80)⟩,Z1925,Z3353,Z6032⟩,⟨⟨Z1077,(R Z7743 u28 28),Z1077,Z1077⟩,Z2149,Z3691,(R Z6374 u99 99)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p19641 ok19641)
