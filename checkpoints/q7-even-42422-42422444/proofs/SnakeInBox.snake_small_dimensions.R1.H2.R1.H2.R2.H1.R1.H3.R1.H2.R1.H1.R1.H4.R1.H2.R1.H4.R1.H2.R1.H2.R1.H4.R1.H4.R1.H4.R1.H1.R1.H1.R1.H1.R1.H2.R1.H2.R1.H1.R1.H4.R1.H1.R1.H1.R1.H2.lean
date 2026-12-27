import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H4_R1_H1_R1_H1_R1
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
private def s28193 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3383707) (lf 57349) (lf 57349)) (node (lf 12013887651) (lf 9150539918246993887276) (lf 12013887651) (lf 12013887651)) (node (lf 48933166948361) (lf 7010429357724455305228) (lf 48933166948361) (lf 48933166948361)) (node (lf 893005) (lf 7674728330355460833316) (lf 893005) (lf 893005))) (node (node (lf 13490069641) (lf 864791188308672523) (lf 13490069641) (lf 13490069641)) (node (lf 3288719403) (lf 8486340043499488362550) (lf 3288719403) (lf 3288719403)) (node (lf 16040714439) (lf 891789697939456012) (lf 16040714439) (lf 16040714439)) (node (lf 25636552798) (lf 936845485422542896) (lf 25636552798) (lf 25636552798))) (node (node (lf 5436219409) (lf 819740901202378780) (lf 5436219409) (lf 5436219409)) (node (lf 16711688377) (lf 8412697187890150195264) (lf 16711688377) (lf 16711688377)) (node (lf 1549291054346960968) (lf 999880487445659668) (lf 1549291054346960968) (lf 1549291054346960968)) (node (lf 3162407) (lf 1071984268219842634) (lf 3162407) (lf 3162407))) (node (node (lf 8043618171440365453450) (lf 126456722931776) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 14161600707) (lf 1117018059967381604) (lf 14161600707) (lf 14161600707)) (node (lf 57731139018789) (lf 765696604954247194) (lf 57731139018789) (lf 57731139018789)) (lf 3490133))) (node (node (node (lf 1597573) (lf 1116978478823964700) (lf 1597573) (lf 1597573)) (node (lf 1368103) (lf 954863182198259764) (lf 1368103) (lf 1368103)) (node (lf 1044949476249747652) (lf 6051225687487578062860) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 202317119488048) (lf 909828290939273254) (lf 202317119488048) (lf 202317119488048))) (node (node (lf 81000834017446539126980612) (lf 1008911876090232843) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 1450033) (lf 9150503894947532996662) (lf 1450033) (lf 1450033)) (node (lf 123709085556881) (lf 81369766215700) (lf 123709085556881) (lf 123709085556881)) (node (lf 3383707) (lf 1044943977549987910) (lf 3383707) (lf 3383707))) (node (node (lf 10403094675) (lf 1026906484061798428) (lf 10403094675) (lf 10403094675)) (node (lf 855786745484361882) (lf 8412724213885960978504) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 1843419) (lf 1044928579017981974) (lf 1843419) (lf 1843419)) (lf 3375413)) (node (node (lf 10805813389) (lf 123159530176596) (lf 10805813389) (lf 10805813389)) (node (lf 97926681115941660810297348) (lf 666607517547266056) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 57731273252903) (lf 7305649331493499338784) (lf 57731273252903) (lf 57731273252903)) (lf 3318163))) (node (node (node (lf 2483134469) (lf 14630871130) (lf 2483134469) (lf 2483134469)) (node (lf 58826892337187) (lf 109958276907060) (lf 58826892337187) (lf 58826892337187)) (node (lf 44535388921925) (lf 720652912099065868) (lf 44535388921925) (lf 44535388921925)) (node (lf 1859763) (lf 8560226090190170095654) (lf 1859763) (lf 1859763))) (node (node (lf 253963) (lf 1008926169741606923) (lf 253963) (lf 253963)) (node (lf 3557187619) (lf 9150611981338590085174) (lf 3557187619) (lf 3557187619)) (node (lf 14295916739) (lf 720657310145576980) (lf 14295916739) (lf 14295916739)) (node (lf 3260687) (lf 8191291221909447508030) (lf 3260687) (lf 3260687))) (node (node (lf 10537312389) (lf 13422362676) (lf 10537312389) (lf 10537312389)) (node (lf 105015911309487) (lf 8486511192379956658252) (lf 105015911309487) (lf 105015911309487)) (node (lf 15101321423) (lf 909834881834975254) (lf 15101321423) (lf 15101321423)) (lf 3375425)) (node (node (lf 14966595743) (lf 136354743648356) (lf 14966595743) (lf 14966595743)) (node (lf 8412634141899923931268) (lf 7674593206973476683784) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 8781695141208057757862) (lf 8560145022098342395936) (lf 8781695141208057757862) (lf 8781695141208057757862)) (lf 3441003))) (node (node (node (lf 1105927) (lf 918828891312324652) (lf 1105927) (lf 1105927)) (node (lf 59926403964965) (lf 1035947767908483124) (lf 59926403964965) (lf 59926403964965)) (node (lf 936861435992506508) (lf 7305703363693911605260) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 16712130743) (lf 891813893100847152) (lf 16712130743) (lf 16712130743))) (node (node (lf 1433735) (lf 105563585773596) (lf 1433735) (lf 1433735)) (node (lf 65425170161687) (lf 981886980462428218) (lf 65425170161687) (lf 65425170161687)) (node (lf 14295916741) (lf 7305766418486741418004) (lf 14295916741) (lf 14295916741)) (node (lf 3277083) (lf 130855037763652) (lf 3277083) (lf 3277083))) (node (node (lf 12349243528) (lf 125356540198966) (lf 12349243528) (lf 12349243528)) (node (lf 106115288670369) (lf 1026937270387376212) (lf 106115288670369) (lf 106115288670369)) (node (lf 15101206689) (lf 130857453813782) (lf 15101206689) (lf 15101206689)) (lf 3293511)) (node (node (lf 15100813457) (lf 8043618180232095678508) (lf 15100813457) (lf 15100813457)) (node (lf 8486430125394151096454) (lf 891787498916200456) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 136904835915977) (lf 1071984265401270304) (lf 136904835915977) (lf 136904835915977)) (lf 3408249)))) (node (node (node (node (lf 548869) (lf 3506559) (lf 548869) (lf 548869)) (node (lf 55528894275619) (lf 9150566939844758159404) (lf 55528894275619) (lf 55528894275619)) (node (lf 57729796874249) (lf 7674512144379207122956) (lf 57729796874249) (lf 57729796874249)) (node (lf 7315497005) (lf 8191291207615796346916) (lf 7315497005) (lf 7315497005))) (node (node (lf 221195) (lf 954863185621057590) (lf 221195) (lf 221195)) (node (lf 4228243499) (lf 8265006136212335362102) (lf 4228243499) (lf 4228243499)) (node (lf 53331750412361) (lf 7674755338759085572108) (lf 53331750412361) (lf 53331750412361)) (node (lf 3162371) (lf 130853695586352) (lf 3162371) (lf 3162371))) (node (node (lf 14026940557) (lf 864776897476165660) (lf 14026940557) (lf 14026940557)) (node (lf 1414164371814629418) (lf 9150593972437638709312) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 1794139) (lf 720660604922314774) (lf 1794139) (lf 1794139)) (node (lf 3309863) (lf 1071978771064275024) (lf 3309863) (lf 3309863))) (node (node (lf 18143888236557) (lf 116561655005256) (lf 18143888236557) (lf 18143888236557)) (node (lf 8338874188302428700867) (lf 101166210785318) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 107598678076771388835266596) (lf 7305703371390492999706) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (lf 3277145))) (node (node (node (lf 1204363) (lf 12214919222) (lf 1204363) (lf 1204363)) (node (lf 10847144907794593103878) (lf 100062672109620) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 1044949476249747592) (lf 7010456379322219577356) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 958547) (lf 1044936279760633894) (lf 958547) (lf 958547))) (node (node (lf 95118293049477) (lf 981896874993221643) (lf 95118293049477) (lf 95118293049477)) (node (lf 4362477585) (lf 954863183674900534) (lf 4362477585) (lf 4362477585)) (node (lf 941365585509941392) (lf 6272586620770541846548) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 3260681) (lf 1044949475108126800) (lf 3260681) (lf 3260681))) (node (node (lf 14161240211) (lf 102266124582956) (lf 14161240211) (lf 14161240211)) (node (lf 4362592311) (lf 1117002666804592712) (lf 4362592311) (lf 4362592311)) (node (lf 1843413) (lf 936845484885409814) (lf 1843413) (lf 1843413)) (lf 3506485)) (node (node (lf 2214846491) (lf 136353669906516) (lf 2214846491) (lf 2214846491)) (node (lf 125907571876035) (lf 936823494652641288) (lf 125907571876035) (lf 125907571876035)) (node (lf 131407277777063) (lf 828753601639006240) (lf 131407277777063) (lf 131407277777063)) (lf 3440993))) (node (node (node (lf 4630814725) (lf 15301927012) (lf 4630814725) (lf 4630814725)) (node (lf 102816082665643) (lf 1008918473160097844) (lf 102816082665643) (lf 102816082665643)) (node (lf 59928551661581) (lf 7305658327697637818380) (lf 59928551661581) (lf 59928551661581)) (node (lf 958565) (lf 7010555475006696325162) (lf 958565) (lf 958565))) (node (node (lf 647199) (lf 1117012562409111563) (lf 647199) (lf 647199)) (node (lf 12282388643) (lf 7822284280641524072506) (lf 12282388643) (lf 12282388643)) (node (lf 1728659) (lf 7305658332095684329492) (lf 1728659) (lf 1728659)) (node (lf 3195157) (lf 1071984267414536254) (lf 3195157) (lf 3195157))) (node (node (lf 10256632915856606773254) (lf 15033172020) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 864796144299327646) (lf 9150611993433217990732) (lf 864796144299327646) (lf 864796144299327646)) (node (lf 1843297) (lf 936857579513495574) (lf 1843297) (lf 1843297)) (lf 3506497)) (node (node (lf 1318945) (lf 918828887084269612) (lf 1318945) (lf 1318945)) (node (lf 1630279) (lf 891813890416492552) (lf 1630279) (lf 1630279)) (node (lf 1908841) (lf 882793493800976416) (lf 1908841) (lf 1908841)) (lf 3285391))) (node (node (node (lf 581639) (lf 94567328989228) (lf 581639) (lf 581639)) (node (lf 11068532859376786292748) (lf 1035951066443415604) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 6376005711) (lf 855785093665898508) (lf 6376005711) (lf 6376005711)) (node (lf 2039929) (lf 7453340386469849055280) (lf 2039929) (lf 2039929))) (node (node (lf 1695919) (lf 125354795368476) (lf 1695919) (lf 1695919)) (node (lf 101717107957927) (lf 7527172407557188288576) (lf 101717107957927) (lf 101717107957927)) (node (lf 14967005383) (lf 7305793440084505690132) (lf 14967005383) (lf 14967005383)) (node (lf 3473693) (lf 936857580050448454) (lf 3473693) (lf 3473693))) (node (node (lf 85231410240267290920763402) (lf 105565599039546) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 106115221553312) (lf 8486511200076538052698) (lf 106115221553312) (lf 106115221553312)) (node (lf 7181475939) (lf 7231844337501482516506) (lf 7181475939) (lf 7181475939)) (lf 3342667)) (node (node (lf 2617548835) (lf 900814490588217388) (lf 2617548835) (lf 2617548835)) (node (lf 57729259987013) (lf 8191291192222633558024) (lf 57729259987013) (lf 57729259987013)) (node (lf 136355080077512) (lf 828755800930730020) (lf 136355080077512) (lf 136355080077512)) (lf 3506553)))) (node (node (node (node (lf 286739) (lf 10469212171) (lf 286739) (lf 286739)) (node (lf 125905692565667) (lf 1026915280154820652) (lf 125905692565667) (lf 125905692565667)) (node (lf 110514274869385) (lf 1071938084570038284) (lf 110514274869385) (lf 110514274869385)) (node (lf 16040706222) (lf 828755801064947750) (lf 16040706222) (lf 16040706222))) (node (node (lf 1269899) (lf 918836583665713163) (lf 1269899) (lf 1269899)) (node (lf 12819243183) (lf 8265042165009354391606) (lf 12819243183) (lf 12819243183)) (node (lf 6510223437) (lf 8560226075896518934540) (lf 6510223437) (lf 6510223437)) (node (lf 3252619) (lf 909831590682116158) (lf 3252619) (lf 3252619))) (node (node (lf 11879587985) (lf 8486421093999130017820) (lf 11879587985) (lf 11879587985)) (node (lf 105015911276715) (lf 8265060189303468556360) (lf 105015911276715) (lf 105015911276715)) (node (lf 1558297154224209946) (lf 936836688792256534) (lf 1558297154224209946) (lf 1558297154224209946)) (lf 3309867)) (node (node (lf 1279039888305635340) (lf 136352864600136) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 55530505150531) (lf 5903588682303826657288) (lf 55530505150531) (lf 55530505150531)) (node (lf 125909316706469) (lf 7674701303260138422298) (lf 125909316706469) (lf 125909316706469)) (lf 3440987))) (node (node (node (lf 1597587) (lf 12885426183) (lf 1597587) (lf 1597587)) (node (lf 127005875298467) (lf 918839882200645684) (lf 127005875298467) (lf 127005875298467)) (node (lf 58829979623499) (lf 7674539165976971395084) (lf 58829979623499) (lf 58829979623499)) (node (lf 811091) (lf 882796792335859750) (lf 811091) (lf 811091))) (node (node (lf 7527046280383705464964) (lf 1008918476045942860) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 864788446912544912) (lf 8486484158687564480566) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 1728595) (lf 7674539170375017906196) (lf 1728595) (lf 1728595)) (node (lf 3195149) (lf 7674728344649111994430) (lf 3195149) (lf 3195149))) (node (node (lf 46732801122323) (lf 119858310889516) (lf 46732801122323) (lf 46732801122323)) (node (lf 4228309039) (lf 954875278302806092) (lf 4228309039) (lf 4228309039)) (node (lf 1745053) (lf 127555697704982) (lf 1745053) (lf 1745053)) (lf 3359035)) (node (node (lf 2080595991) (lf 14630600794) (lf 2080595991) (lf 2080595991)) (node (lf 125908377215173) (lf 7305604282303086018568) (lf 125908377215173) (lf 125908377215173)) (node (lf 131407143526567) (lf 7674638256163890004000) (lf 131407143526567) (lf 131407143526567)) (lf 3391845))) (node (node (node (lf 13221568645) (lf 15436177510) (lf 13221568645) (lf 13221568645)) (node (lf 783720904639398026) (lf 1117004865827602484) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 12249124497688531337228) (lf 1071947980174835724) (lf 12249124497688531337228) (lf 12249124497688531337228)) (node (lf 991351) (lf 909828291207708714) (lf 991351) (lf 991351))) (node (node (lf 1187975) (lf 1117015861950873696) (lf 1187975) (lf 1187975)) (node (lf 837769598262853778) (lf 7527172404258653405242) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 48933972369477) (lf 765693306419363860) (lf 48933972369477) (lf 48933972369477)) (node (lf 3211543) (lf 8560181070686570725444) (lf 3211543) (lf 3211543))) (node (node (lf 10256632915856606773254) (lf 16643981364) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 1581121) (lf 8265123246295321624660) (lf 1581121) (lf 1581121)) (node (lf 53332287299617) (lf 1044946171204288534) (lf 53332287299617) (lf 53332287299617)) (lf 3195205)) (node (node (lf 10625756967207516225552) (lf 94565113954348) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 12027736542807803314182) (lf 855758701897170952) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 7047274569) (lf 8560181050895361425440) (lf 7047274569) (lf 7047274569)) (lf 3457393))) (node (node (node (lf 1122313) (lf 116557561364532) (lf 1122313) (lf 1122313)) (node (lf 95119232770189) (lf 1117018059967332404) (lf 95119232770189) (lf 95119232770189)) (node (lf 14027448523) (lf 7305766414088694906892) (lf 14027448523) (lf 14027448523)) (node (lf 1693419988264583256) (lf 882802289893998640) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 2214731789) (lf 8486276978811053899804) (lf 2214731789) (lf 2214731789)) (node (lf 855785096552530086) (lf 8265060184905422045248) (lf 855785096552530086) (lf 855785096552530086)) (node (lf 16510599378) (lf 891794095985967124) (lf 16510599378) (lf 16510599378)) (node (lf 3211553) (lf 999907975236354118) (lf 3211553) (lf 3211553))) (node (node (lf 102815008792731) (lf 126456320278586) (lf 102815008792731) (lf 102815008792731)) (node (lf 5570601027) (lf 1035947768177016922) (lf 5570601027) (lf 5570601027)) (node (lf 7181459491) (lf 6272631660065350516762) (lf 7181459491) (lf 7181459491)) (lf 3178833)) (node (node (lf 6644097059) (lf 8265060173910305767468) (lf 6644097059) (lf 6644097059)) (node (lf 44535120453641) (lf 666609712141336588) (lf 44535120453641) (lf 44535120453641)) (node (lf 1630362445917470762) (lf 828759099465662500) (lf 1630362445917470762) (lf 1630362445917470762)) (lf 3375485)))) (node (node (node (node (lf 1106053) (lf 981870486713761803) (lf 1106053) (lf 1106053)) (node (lf 1026915284114751620) (lf 837769590141796404) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 128107132035269) (lf 909804095509020684) (lf 128107132035269) (lf 128107132035269)) (node (lf 7047094321) (lf 792724799788285990) (lf 7047094321) (lf 7047094321))) (node (node (lf 42334217707533) (lf 1116994971498381370) (lf 42334217707533) (lf 42334217707533)) (node (lf 16040452267) (lf 8265060179407863906358) (lf 16040452267) (lf 16040452267)) (node (lf 123709085573325) (lf 792714901499068436) (lf 123709085573325) (lf 123709085573325)) (node (lf 3350935) (lf 909834889216999492) (lf 3350935) (lf 3350935))) (node (node (lf 1204243) (lf 8265123215508996046876) (lf 1204243) (lf 1204243)) (node (lf 104466155454634) (lf 8265096218100487585864) (lf 104466155454634) (lf 104466155454634)) (node (lf 122610245066907) (lf 936838887815544854) (lf 122610245066907) (lf 122610245066907)) (lf 3522861)) (node (node (lf 86322065875085) (lf 125358016593996) (lf 86322065875085) (lf 86322065875085)) (node (lf 55531042086981) (lf 5682263782215928414216) (lf 55531042086981) (lf 55531042086981)) (node (lf 1044961022799544484) (lf 936833390794637338) (lf 1044961022799544484) (lf 1044961022799544484)) (lf 3162463))) (node (node (node (lf 1409359877) (lf 13422911560) (lf 1409359877) (lf 1409359877)) (node (lf 1035927981061849222) (lf 918844280247222324) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 981897982156300426) (lf 7010483400919983849484) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 2023651) (lf 7674755353052736733222) (lf 2023651) (lf 2023651))) (node (node (lf 139271) (lf 1008922873824018516) (lf 139271) (lf 139271)) (node (lf 105564995944592) (lf 1008906379203444790) (lf 105564995944592) (lf 105564995944592)) (node (lf 6107586627) (lf 7010483405318030360596) (lf 6107586627) (lf 6107586627)) (node (lf 3326221) (lf 891817185730150462) (lf 3326221) (lf 3326221))) (node (node (lf 10182981046450943836164) (lf 136350985551916) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 106115691405487) (lf 8486484170782192386124) (lf 106115691405487) (lf 106115691405487)) (node (lf 6510338139) (lf 936853181466918934) (lf 6510338139) (lf 6510338139)) (lf 3506491)) (node (node (lf 6375596055) (lf 15033253984) (lf 6375596055) (lf 6375596055)) (node (lf 125907840311429) (lf 6493992579054663139336) (lf 125907840311429) (lf 125907840311429)) (node (lf 131407143297191) (lf 7305766425083811184672) (lf 131407143297191) (lf 131407143297191)) (lf 3211625))) (node (node (node (lf 11074183301) (lf 94561490010123) (lf 11074183301) (lf 11074183301)) (node (lf 1417261) (lf 116555346772020) (lf 1417261) (lf 1417261)) (node (lf 14027432133) (lf 765688908372852748) (lf 14027432133) (lf 14027432133)) (node (lf 974903) (lf 936842186887659562) (lf 974903) (lf 974903))) (node (node (lf 1302667) (lf 136348770959466) (lf 1302667) (lf 1302667)) (node (lf 1387172460461588500) (lf 8043735281518988918842) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 12544308436063486623812) (lf 792714904183635988) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 3326231) (lf 8560226106682844512324) (lf 3326231) (lf 3326231))) (node (node (lf 12416458889) (lf 112162400469046) (lf 12416458889) (lf 12416458889)) (node (lf 175926222913568) (lf 9150566961834990714964) (lf 175926222913568) (lf 175926222913568)) (node (lf 1585320401054597152) (lf 130855843004438) (lf 1585320401054597152) (lf 1585320401054597152)) (lf 3162439)) (node (node (lf 10805813393) (lf 8412535047308448284716) (lf 10805813393) (lf 10805813393)) (node (lf 13893181639) (lf 882780299661443080) (lf 13893181639) (lf 13893181639)) (node (lf 8121032777) (lf 8560226086891635212320) (lf 8121032777) (lf 8121032777)) (lf 3391859))) (node (node (node (lf 1188989884648439812) (lf 136348502523956) (lf 1188989884648439812) (lf 1188989884648439812)) (node (lf 96768634470540) (lf 7822257256844736544822) (lf 96768634470540) (lf 96768634470540)) (node (lf 13893198023) (lf 7674728317161321299980) (lf 13893198023) (lf 13893198023)) (node (lf 16712122552) (lf 8560181059691454447664) (lf 16712122552) (lf 16712122552))) (node (node (lf 3288473609) (lf 1116978477548339228) (lf 3288473609) (lf 3288473609)) (node (lf 1107989974287311014) (lf 8265096213702441074752) (lf 1107989974287311014) (lf 1107989974287311014)) (node (lf 53332287332425) (lf 1071967771921301524) (lf 53332287332425) (lf 53332287332425)) (node (lf 3178789) (lf 1071984267951407174) (lf 3178789) (lf 3178789))) (node (node (lf 120409073868947) (lf 116561118134336) (lf 120409073868947) (lf 120409073868947)) (node (lf 13624713411) (lf 1026943867457142880) (lf 13624713411) (lf 13624713411)) (node (lf 15504007363) (lf 828753601236353050) (lf 15504007363) (lf 15504007363)) (lf 3342673)) (node (node (lf 15235063971) (lf 8043735273822407524396) (lf 15235063971) (lf 15235063971)) (node (lf 48933703852101) (lf 6124985642184786214924) (lf 48933703852101) (lf 48933703852101)) (node (lf 7315742821) (lf 792723700276658212) (lf 7315742821) (lf 7315742821)) (lf 3473789))))) (node (node (node (node (node (lf 90117) (lf 3408255) (lf 90117) (lf 90117)) (node (lf 15235113123) (lf 8265123224305089069100) (lf 15235113123) (lf 15235113123)) (node (lf 57729259970569) (lf 7231790286609372577804) (lf 57729259970569) (lf 57729259970569)) (node (lf 892973) (lf 7674737337554715590692) (lf 892973) (lf 892973))) (node (node (lf 900799099506311300) (lf 900819990092513334) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 3288719399) (lf 9150422830154240180278) (lf 3288719399) (lf 3288719399)) (node (lf 16040845519) (lf 8191246158425383026700) (lf 16040845519) (lf 16040845519)) (node (lf 25636552766) (lf 8191291214212866113584) (lf 25636552766) (lf 25636552766))) (node (node (lf 9731940489) (lf 7084387479601361141788) (lf 9731940489) (lf 9731940489)) (node (lf 136352328261814) (lf 981890278997311552) (lf 136352328261814) (lf 136352328261814)) (node (lf 1549304248486494280) (lf 1044916484390453268) (lf 1549304248486494280) (lf 1549304248486494280)) (node (lf 3211559) (lf 1044949469739286608) (lf 3211559) (lf 3211559))) (node (node (lf 8043618172539877081226) (lf 12885770304) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 15235342531) (lf 666609718516678668) (lf 15235342531) (lf 15235342531)) (node (lf 59930162274341) (lf 8191120065332397817882) (lf 59930162274341) (lf 59930162274341)) (lf 3539285))) (node (node (node (lf 1204359) (lf 11543863340) (lf 1204359) (lf 1204359)) (node (lf 30239724199971) (lf 981884780365135924) (lf 30239724199971) (lf 30239724199971)) (node (lf 936859236700815496) (lf 6125012663782550487052) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 1657384043480219696) (lf 936849888703545382) (lf 1657384043480219696) (lf 1657384043480219696))) (node (node (lf 81000834017453136398098442) (lf 105560230330379) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 3288719405) (lf 8265096208204882935862) (lf 3288719405) (lf 3288719405)) (node (lf 123709085524113) (lf 1044916484389912596) (lf 123709085524113) (lf 123709085524113)) (node (lf 3178761) (lf 130855172767814) (lf 3178761) (lf 3178761))) (node (node (lf 12013707411) (lf 1116978477548781596) (lf 12013707411) (lf 12013707411)) (node (lf 1564735) (lf 8486511190180933402696) (lf 1564735) (lf 1564735)) (node (lf 1794261) (lf 855780690384781334) (lf 1794261) (lf 1794261)) (lf 3391797)) (node (node (lf 10537312397) (lf 125358553464916) (lf 10537312397) (lf 10537312397)) (node (lf 97926681115943859833552900) (lf 8191020976244990836744) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 13208400238713586335782) (lf 7674584212968361459744) (lf 13208400238713586335782) (lf 13208400238713586335782)) (lf 3342687))) (node (node (node (lf 4630618117) (lf 15033171975) (lf 4630618117) (lf 4630618117)) (node (lf 58827831877675) (lf 1117002666804314164) (lf 58827831877675) (lf 58827831877675)) (node (lf 44535388921869) (lf 7010501415318493364236) (lf 44535388921869) (lf 44535388921869)) (node (lf 1728691) (lf 1071971071664193574) (lf 1728691) (lf 1728691))) (node (node (lf 385035) (lf 119853881704459) (lf 385035) (lf 385035)) (node (lf 3557187603) (lf 1035927976967716918) (lf 3557187603) (lf 3557187603)) (node (lf 14295916691) (lf 1071944682176774164) (lf 14295916691) (lf 14295916691)) (node (lf 3293455) (lf 8560226103384309628990) (lf 3293455) (lf 3293455))) (node (node (lf 14295474325) (lf 13690830900) (lf 14295474325) (lf 14295474325)) (node (lf 105015911309471) (lf 1008918473831350348) (lf 105015911309471) (lf 105015911309471)) (node (lf 15101321375) (lf 936856480001851414) (lf 15101321375) (lf 15101321375)) (lf 3408193)) (node (node (lf 12819095707) (lf 15435907174) (lf 12819095707) (lf 12819095707)) (node (lf 8412670170696942895236) (lf 7305676339897124077576) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 9076843046387410583718) (lf 1071961175656742944) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 3457387))) (node (node (node (lf 73735) (lf 981879282806915083) (lf 73735) (lf 73735)) (node (lf 26941055082509) (lf 119853881704500) (lf 26941055082509) (lf 26941055082509)) (node (lf 1695823) (lf 7674638245168773726220) (lf 1695823) (lf 1695823)) (node (lf 2023655) (lf 1044936280431722544) (lf 2023655) (lf 2023655))) (node (node (lf 1695879) (lf 116558702215196) (lf 1695879) (lf 1695879)) (node (lf 11437512784544503578662) (lf 9150566947541339553850) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 117112149942421) (lf 7674701299961603538964) (lf 117112149942421) (lf 117112149942421)) (node (lf 3326235) (lf 909835982286176326) (lf 3326235) (lf 3326235))) (node (node (lf 12349341832) (lf 126456051843126) (lf 12349341832) (lf 12349341832)) (node (lf 106115624272032) (lf 9150611997831264501844) (lf 106115624272032) (lf 106115624272032)) (node (lf 123709957996704) (lf 6125039693076896153626) (lf 123709957996704) (lf 123709957996704)) (lf 3342663)) (node (node (lf 15101075617) (lf 8043645201829859950636) (lf 15101075617) (lf 15101075617)) (node (lf 1646665) (lf 8560181037701221892104) (lf 1646665) (lf 1646665)) (node (lf 136904835899593) (lf 828753601907441700) (lf 136904835899593) (lf 136904835899593)) (lf 3424633)))) (node (node (node (node (lf 155659) (lf 3539327) (lf 155659) (lf 155659)) (node (lf 55528894341157) (lf 8412724198492798189612) (lf 55528894341157) (lf 55528894341157)) (node (lf 57730333745161) (lf 666609716570521612) (lf 57730333745161) (lf 57730333745161)) (node (lf 16040902862) (lf 8560226089090658467876) (lf 16040902862) (lf 16040902862))) (node (node (lf 352267) (lf 1035927979182309430) (lf 352267) (lf 352267)) (node (lf 4228243495) (lf 8412580088802280210486) (lf 4228243495) (lf 4228243495)) (node (lf 6510223439) (lf 1071967771384430604) (lf 6510223439) (lf 6510223439)) (node (lf 3187075) (lf 1071984266475012144) (lf 3187075) (lf 3187075))) (node (node (lf 10805715081) (lf 9150449837458353291292) (lf 10805715081) (lf 10805715081)) (node (lf 1414164371814629402) (lf 1026926275271098432) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 52232909840411) (lf 765696601867108374) (lf 52232909840411) (lf 52232909840411)) (node (lf 3326247) (lf 1071984268622495824) (lf 3326247) (lf 3326247))) (node (node (lf 15944730714125) (lf 125357748158536) (lf 15944730714125) (lf 15944730714125)) (node (lf 1613893) (lf 936845487368699952) (lf 1613893) (lf 1613893)) (node (lf 107598678076773038304034852) (lf 792718202718519322) (lf 107598678076773038304034852) (lf 107598678076773038304034852)) (lf 3342681))) (node (node (node (lf 1335435) (lf 12214951990) (lf 1335435) (lf 1335435)) (node (lf 10847144912193109417990) (lf 1116992771199516724) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 1044949476249731208) (lf 7231817308207136849932) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 974947) (lf 130854233096230) (lf 974947) (lf 974947))) (node (node (lf 112711552966797) (lf 981896878281670732) (lf 112711552966797) (lf 112711552966797)) (node (lf 11215908654132681342992) (lf 9150539923744552026166) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 1008921229322190992) (lf 7010456383720266088468) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 3293449) (lf 130855843856464) (lf 3293449) (lf 3293449))) (node (node (lf 945853788618653843) (lf 105564659515436) (lf 945853788618653843) (lf 945853788618653843)) (node (lf 4362592303) (lf 8043735291414593568844) (lf 4362592303) (lf 4362592303)) (node (lf 1843405) (lf 96762929217558) (lf 1843405) (lf 1843405)) (lf 3522869)) (node (node (lf 2214846487) (lf 123159932829786) (lf 2214846487) (lf 2214846487)) (node (lf 125907840311491) (lf 74772696449032) (lf 125907840311491) (lf 125907840311491)) (node (lf 135805324288199) (lf 7305658338692754096160) (lf 135805324288199) (lf 135805324288199)) (lf 3490145))) (node (node (node (lf 9463472261) (lf 15301959780) (lf 9463472261) (lf 9463472261)) (node (lf 102815948431523) (lf 1026932871938015284) (lf 102815948431523) (lf 102815948431523)) (node (lf 12249124497688531386436) (lf 7453232280287582666764) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 958549) (lf 7305703380186586021930) (lf 958549) (lf 958549))) (node (node (lf 647215) (lf 1117012563684425818) (lf 647215) (lf 647215)) (node (lf 12282388627) (lf 8265006138411358617658) (lf 12282388627) (lf 12282388627)) (node (lf 14698569923) (lf 7674593213570546450452) (lf 14698569923) (lf 14698569923)) (node (lf 3227925) (lf 7674737355146901635140) (lf 3227925) (lf 3227925))) (node (node (lf 1252017190627065862) (lf 15301640244) (lf 1252017190627065862) (lf 1252017190627065862)) (node (lf 864796144299262110) (lf 1035940071595622476) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 53332690018385) (lf 108857557303318) (lf 53332690018385) (lf 53332690018385)) (lf 3522881)) (node (node (lf 53330676293661) (lf 954857684640104492) (lf 53330676293661) (lf 53330676293661)) (node (lf 56630151028807) (lf 7231979435594699227144) (lf 56630151028807) (lf 56630151028807)) (node (lf 7047274597) (lf 8191237162221244547104) (lf 7047274597) (lf 7047274597)) (lf 3375473))) (node (node (node (lf 1122439) (lf 1116987274916986924) (lf 1122439) (lf 1122439)) (node (lf 11068532857727317475340) (lf 123152416636980) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 5302214727) (lf 882806691430170636) (lf 5302214727) (lf 5302214727)) (node (lf 66528440295513) (lf 855780692129726512) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 7600842271574581133446) (lf 126454307012636) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 105015777091751) (lf 7822320312737077985344) (lf 105015777091751) (lf 105015777091751)) (node (lf 16577716423) (lf 7674728321559367811092) (lf 16577716423) (lf 16577716423)) (node (lf 3490077) (lf 8191291226307494019142) (lf 3490077) (lf 3490077))) (node (node (lf 85232590831888008332066826) (lf 116560715481146) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 1597507) (lf 1008926170412744794) (lf 1597507) (lf 1597507)) (node (lf 6778806339) (lf 7305631313796454940698) (lf 6778806339) (lf 6778806339)) (lf 3375437)) (node (node (lf 2885984291) (lf 9150485875051465343020) (lf 2885984291) (lf 2885984291)) (node (lf 40136939708425) (lf 8560226073697495678984) (lf 40136939708425) (lf 40136939708425)) (node (lf 59930565173323) (lf 7010528450110397169700) (lf 59930565173323) (lf 59930565173323)) (lf 3539321)))) (node (node (node (node (lf 548883) (lf 10470121500) (lf 548883) (lf 548883)) (node (lf 125905692565637) (lf 9150611975841031946284) (lf 125905692565637) (lf 125905692565637)) (node (lf 128107132035271) (lf 693631310174011404) (lf 128107132035271) (lf 128107132035271)) (node (lf 131407076245678) (lf 828759099599880230) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 1400971) (lf 102261695397899) (lf 1400971) (lf 1400971)) (node (lf 16040468655) (lf 9150485880549023481910) (lf 16040468655) (lf 16040468655)) (node (lf 6510223433) (lf 130851279667212) (lf 6510223433) (lf 6510223433)) (node (lf 3260675) (lf 104465953390654) (lf 3260675) (lf 3260675))) (node (node (lf 14027071633) (lf 918820093004709916) (lf 14027071633) (lf 14027071633)) (node (lf 105015911276699) (lf 918844282260521032) (lf 105015911276699) (lf 105015911276699)) (node (lf 1558295504352788506) (lf 87966836064278) (lf 1558295504352788506) (lf 1558295504352788506)) (lf 3375405)) (node (node (lf 1279038238836817932) (lf 116561923440716) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 46734412161093) (lf 7305541231908302716936) (lf 46734412161093) (lf 46734412161093)) (node (lf 128108474179749) (lf 7674728324857902694426) (lf 128108474179749) (lf 128108474179749)) (lf 3473755))) (node (node (node (lf 1597603) (lf 12886007872) (lf 1597603) (lf 1597603)) (node (lf 127005875364007) (lf 981890277923356724) (lf 127005875364007) (lf 127005875364007)) (node (lf 99739700883462732043010058) (lf 693631314334793740) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 811059) (lf 7674737338654227218470) (lf 811059) (lf 811059))) (node (node (lf 7527046286980976582794) (lf 112157300195339) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 105564995961004) (lf 9150566945342316298294) (lf 105564995961004) (lf 105564995961004)) (node (lf 6107603027) (lf 693635712381304852) (lf 6107603027) (lf 6107603027)) (node (lf 3244301) (lf 882809986475393086) (lf 3244301) (lf 3244301))) (node (node (lf 29139004465157) (lf 123156845821996) (lf 29139004465157) (lf 29139004465157)) (node (lf 4228309023) (lf 9150539935839179931724) (lf 4228309023) (lf 4228309023)) (node (lf 1679517) (lf 15973416982) (lf 1679517) (lf 1679517)) (lf 3391803)) (node (node (lf 4228112411) (lf 136354072559706) (lf 4228112411) (lf 4228112411)) (node (lf 117111478853765) (lf 7674539163777948139528) (lf 117111478853765) (lf 117111478853765)) (node (lf 127008828350631) (lf 792721501253402656) (lf 127008828350631) (lf 127008828350631)) (lf 3424613))) (node (node (node (lf 10000375941) (lf 16644104312) (lf 10000375941) (lf 10000375941)) (node (lf 837765199746654346) (lf 981901273039798324) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 114912724082885) (lf 828755799320117260) (lf 114912724082885) (lf 114912724082885)) (node (lf 8121147495) (lf 7453340383171314171946) (lf 8121147495) (lf 8121147495))) (node (node (lf 1302673) (lf 1117015860944044043) (lf 1302673) (lf 1302673)) (node (lf 1387172460461703204) (lf 7822320309438543102010) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 48933972369429) (lf 8560054943508725055508) (lf 48933972369429) (lf 48933972369429)) (node (lf 3227927) (lf 7674755369545411149892) (lf 3227927) (lf 3227927))) (node (node (lf 10805747849) (lf 102266795671606) (lf 10805747849) (lf 10805747849)) (node (lf 35738356162593) (lf 8412697198885266473044) (lf 35738356162593) (lf 35738356162593)) (node (lf 1585320401457315920) (lf 114355115524118) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 3227973)) (node (node (lf 10805829789) (lf 1116987273641361452) (lf 10805829789) (lf 10805829789)) (node (lf 12027736546106405347334) (lf 7305793433487435923464) (lf 12027736546106405347334) (lf 12027736546106405347334)) (node (lf 66527500755017) (lf 7674755349754201849888) (lf 66527500755017) (lf 66527500755017)) (lf 3482023))) (node (node (node (lf 1188959098322862084) (lf 119852807651339) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 97318390243469) (lf 126450951569460) (lf 97318390243469) (lf 97318390243469)) (node (lf 14027448519) (lf 7453340366678639755276) (lf 14027448519) (lf 14027448519)) (node (lf 1693419988130267224) (lf 1071964475265417264) (lf 1693419988130267224) (lf 1693419988130267224))) (node (node (lf 3288473613) (lf 9150359765465805717532) (lf 3288473613) (lf 3288473613)) (node (lf 9076653869361651925158) (lf 8412634137495366893632) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 16510501062) (lf 8191246162823429537812) (lf 16510501062) (lf 16510501062)) (node (lf 3244321) (lf 1044943972181147718) (lf 3244321) (lf 3244321))) (node (node (lf 102814874558611) (lf 136351925076026) (lf 102814874558611) (lf 102814874558611)) (node (lf 5033746499) (lf 9150621008329054142554) (lf 5033746499) (lf 5033746499)) (node (lf 15504023779) (lf 6493992588950267789338) (lf 15504023779) (lf 15504023779)) (lf 3211601)) (node (node (lf 11208532131) (lf 8412634126500250615852) (lf 11208532131) (lf 11208532131)) (node (lf 57730333745223) (lf 5682263784414951669772) (lf 57730333745223) (lf 57730333745223)) (node (lf 1630362445917274154) (lf 7010555471708161441828) (lf 1630362445917274154) (lf 1630362445917274154)) (lf 3391869)))) (node (node (node (node (lf 1138821) (lf 1008892084880637963) (lf 1138821) (lf 1138821)) (node (lf 125355399856260) (lf 864791188308672564) (lf 125355399856260) (lf 125355399856260)) (node (lf 114912455598217) (lf 936825693675896844) (lf 114912455598217) (lf 114912455598217)) (node (lf 202317388120144) (lf 855785095410728998) (lf 202317388120144) (lf 202317388120144))) (node (node (lf 42334217805837) (lf 918839882200645643) (lf 42334217805837) (lf 42334217805837)) (node (lf 12819226791) (lf 8412634131997808754742) (lf 12819226791) (lf 12819226791)) (node (lf 123709085573321) (lf 855765297221779476) (lf 123709085573321) (lf 123709085573321)) (node (lf 3416479) (lf 936856486981271620) (lf 3416479) (lf 3416479))) (node (node (lf 1543675923) (lf 8412697168098940895260) (lf 1543675923) (lf 1543675923)) (node (lf 104466155454618) (lf 954873079279550536) (lf 104466155454618) (lf 104466155454618)) (node (lf 122610245001371) (lf 101166210138134) (lf 122610245001371) (lf 122610245001371)) (lf 3178801)) (node (node (lf 10537361557) (lf 13691076684) (lf 10537361557) (lf 10537361557)) (node (lf 46734412128261) (lf 5903624711100845686792) (lf 46734412128261) (lf 46734412128261)) (node (lf 125909249589412) (lf 8191291202118238208026) (lf 125909249589412) (lf 125909249589412)) (lf 3211615))) (node (node (node (lf 2483101701) (lf 13691347020) (lf 2483101701) (lf 2483101701)) (node (lf 1035927981531652230) (lf 954873077803057204) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 981896882577490058) (lf 7231844329804901122060) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 2023635) (lf 1071967773129261094) (lf 2023635) (lf 2023635))) (node (node (lf 253969) (lf 116555346771979) (lf 253969) (lf 253969)) (node (lf 1466419) (lf 9150593966940080570422) (lf 1466419) (lf 1466419)) (node (lf 6107586579) (lf 7231844334202947633172) (lf 6107586579) (lf 6107586579)) (node (lf 3162383) (lf 8560181067388035842110) (lf 3162383) (lf 3162383))) (node (node (lf 10182981059645083369476) (lf 12214255668) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 106115691405471) (lf 981896876067078220) (lf 106115691405471) (lf 106115691405471)) (node (lf 6510338127) (lf 104459510726678) (lf 6510338127) (lf 6510338127)) (lf 3522875)) (node (node (lf 6375858207) (lf 136354475212896) (lf 6375858207) (lf 6375858207)) (node (lf 125908377182341) (lf 7674584199774221926408) (lf 125908377182341) (lf 125908377182341)) (node (lf 135805189808295) (lf 7674701306558673305632) (lf 135805189808295) (lf 135805189808295)) (lf 3228009))) (node (node (node (lf 13221666949) (lf 819749693805658123) (lf 13221666949) (lf 13221666949)) (node (lf 26941055131685) (lf 1117009263874179124) (lf 26941055131685) (lf 26941055131685)) (node (lf 114912724033677) (lf 8560054939110678544396) (lf 114912724033677) (lf 114912724033677)) (node (lf 7986798647) (lf 8191291210914331230250) (lf 7986798647) (lf 7986798647))) (node (node (lf 1433739) (lf 94568469331996) (lf 1433739) (lf 1433739)) (node (lf 1499191) (lf 8265096210403906191418) (lf 1499191) (lf 1499191)) (node (lf 12544308436063486623764) (lf 8560081965106489327636) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 3162395) (lf 1071971073677459524) (lf 3162395) (lf 3162395))) (node (node (lf 101165808386184) (lf 116560447045686) (lf 101165808386184) (lf 101165808386184)) (node (lf 106115691389105) (lf 8412724220483030745172) (lf 106115691389105) (lf 106115691389105)) (node (lf 15101321425) (lf 122052099637270) (lf 15101321425) (lf 15101321425)) (lf 3211591)) (node (node (lf 12953329821) (lf 8486322023603420708908) (lf 12953329821) (lf 12953329821)) (node (lf 15503794375) (lf 8191237149027105013768) (lf 15503794375) (lf 15503794375)) (node (lf 13282196222757368004680) (lf 1044923081460219936) (lf 13282196222757368004680) (lf 13282196222757368004680)) (lf 3424627))) (node (node (node (lf 1188989885118226438) (lf 136347495333899) (lf 1188989885118226438) (lf 1188989885118226438)) (node (lf 95119165653132) (lf 8043618185729653817398) (lf 95119165653132) (lf 95119165653132)) (node (lf 14966972619) (lf 882782498684698636) (lf 14966972619) (lf 14966972619)) (node (lf 136905708339384) (lf 1071965574777061424) (lf 136905708339384) (lf 136905708339384))) (node (node (lf 5435957257) (lf 6863008536317934354460) (lf 5435957257) (lf 5435957257)) (node (lf 1107989974220161190) (lf 8412670166292385923136) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 66526963769429) (lf 936830092259754004) (lf 66526963769429) (lf 66526963769429)) (node (lf 3195173) (lf 8560226109981379395658) (lf 3195173) (lf 3195173))) (node (node (lf 6862900449933387776138) (lf 119859653066816) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 14161584323) (lf 9150612004428334268512) (lf 14161584323) (lf 14161584323)) (node (lf 15504007331) (lf 828755800259641370) (lf 15504007331) (lf 15504007331)) (lf 3391829)) (node (node (lf 11476983971) (lf 8265096202707324796972) (lf 11476983971) (lf 11476983971)) (node (lf 57729796874309) (lf 6272559594774731063308) (lf 57729796874309) (lf 57729796874309)) (node (lf 7315742797) (lf 8560081973902582349860) (lf 7315742797) (lf 7315742797)) (lf 3506557))))) (node (node (node (node (node (lf 155653) (lf 3441023) (lf 155653) (lf 155653)) (node (lf 8338730055520019054755) (lf 8412697176895033917484) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 57730333810761) (lf 7305577262904345001996) (lf 57730333810761) (lf 57730333810761)) (node (lf 7315693645) (lf 891802892078989348) (lf 7315693645) (lf 7315693645))) (node (node (lf 1138699) (lf 918834384642424843) (lf 1138699) (lf 1138699)) (node (lf 4228259887) (lf 7527136373262611120182) (lf 4228259887) (lf 4228259887)) (node (lf 1712209) (lf 8560181039900245147660) (lf 1712209) (lf 1712209)) (node (lf 210014640521278) (lf 8560226095687728234544) (lf 210014640521278) (lf 210014640521278))) (node (node (lf 10805715085) (lf 9150422815860589019164) (lf 10805715085) (lf 10805715085)) (node (lf 1531963) (lf 9150566950839874437184) (lf 1531963) (lf 1531963)) (node (lf 1549304248956297288) (lf 130851816538132) (lf 1549304248956297288) (lf 1549304248956297288)) (node (lf 3227943) (lf 130855843070032) (lf 3227943) (lf 3227943))) (node (node (lf 1286173) (lf 136352327729216) (lf 1286173) (lf 1286173)) (node (lf 14161633475) (lf 936825696159399948) (lf 14161633475) (lf 14161633475)) (node (lf 107598678076773038304280644) (lf 8560054946807259938842) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (lf 3178841))) (node (node (node (lf 1335431) (lf 425991) (lf 1335431) (lf 1335431)) (node (lf 56628540203047) (lf 1008906378532012084) (lf 56628540203047) (lf 56628540203047)) (node (lf 8560226109437932765320) (lf 6272586616372495335436) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 974965) (lf 101166210547750) (lf 974965) (lf 974965))) (node (node (lf 95118293082253) (lf 918844280247222279) (lf 95118293082253) (lf 95118293082253)) (node (lf 4362477613) (lf 8412670160794827784246) (lf 4362477613) (lf 4362477613)) (node (lf 1008921229322191048) (lf 130851815997460) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 3211529) (lf 936859785516154954) (lf 3211529) (lf 3211529))) (node (node (lf 14161191059) (lf 11543150636) (lf 14161191059) (lf 14161191059)) (node (lf 4362592315) (lf 1008916274808094792) (lf 4362592315) (lf 4362592315)) (node (lf 1794253) (lf 882802288551657494) (lf 1794253) (lf 1794253)) (lf 3424565)) (node (node (lf 720662262378037388) (lf 126458065109076) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 97926681115943860034904068) (lf 882780298318888968) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 128108608643271) (lf 738678305724858400) (lf 128108608643271) (lf 128108608643271)) (lf 3375457))) (node (node (node (lf 2483200005) (lf 15033491552) (lf 2483200005) (lf 2483200005)) (node (lf 90067113590792198824411146) (lf 954875276826345524) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 42336231399437) (lf 8560027917512914272268) (lf 42336231399437) (lf 42336231399437)) (node (lf 135255098540210) (lf 1071984265803923494) (lf 135255098540210) (lf 135255098540210))) (node (node (lf 647179) (lf 1117012562409111559) (lf 647179) (lf 647179)) (node (lf 3959873587) (lf 1116992771199942710) (lf 3959873587) (lf 3959873587)) (node (lf 1794259) (lf 7674584206371291693076) (lf 1794259) (lf 1794259)) (node (lf 3326223) (lf 1044939574134636606) (lf 3326223) (lf 3326223))) (node (node (lf 14295408773) (lf 14227767348) (lf 14295408773) (lf 14295408773)) (node (lf 7084410014100092207262) (lf 9150593979034708475980) (lf 7084410014100092207262) (lf 7084410014100092207262)) (node (lf 14967070879) (lf 107758045659158) (lf 14967070879) (lf 14967070879)) (lf 3440961)) (node (node (lf 14966579355) (lf 136354877866086) (lf 14966579355) (lf 14966579355)) (node (lf 8412670172895966150788) (lf 7305703361494888349704) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 9076870068535266164902) (lf 7305793446681575456800) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3506539))) (node (node (node (lf 188423) (lf 1008900880973791243) (lf 188423) (lf 188423)) (node (lf 59926672416805) (lf 1117012562409111604) (lf 59926672416805) (lf 59926672416805)) (node (lf 5436465227) (lf 792710506137124876) (lf 5436465227) (lf 5436465227)) (node (lf 16577781943) (lf 130854233178160) (lf 16577781943) (lf 16577781943))) (node (node (lf 1433759) (lf 119857237147676) (lf 1433759) (lf 1433759)) (node (lf 11437512784544503578646) (lf 9150611983537613340730) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 14295802005) (lf 855765298966937620) (lf 14295802005) (lf 14295802005)) (node (lf 3375389) (lf 8560199086184591867974) (lf 3375389) (lf 3375389))) (node (node (lf 1269787) (lf 12214681654) (lf 1269787) (lf 1269787)) (node (lf 106115624206496) (lf 1117009263874359380) (lf 106115624206496) (lf 106115624206496)) (node (lf 1859683) (lf 6272613645666841002010) (lf 1859683) (lf 1859683)) (lf 3162443)) (node (node (lf 8265006124671624773776) (lf 7527172396562072010796) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 44535120453701) (lf 7674755336560062316552) (lf 44535120453701) (lf 44535120453701)) (node (lf 128108541542600) (lf 7305658340891777351716) (lf 128108541542600) (lf 128108541542600)) (lf 3449251)))) (node (node (node (node (lf 286731) (lf 1105931) (lf 286731) (lf 286731)) (node (lf 10773132750418740527108) (lf 1008900881645305900) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 114912455614661) (lf 8191020978444014092300) (lf 114912455614661) (lf 114912455614661)) (node (lf 16040902830) (lf 1071971071529975844) (lf 16040902830) (lf 16040902830))) (node (node (lf 614411) (lf 1116992772206690358) (lf 614411) (lf 614411)) (node (lf 11879702699) (lf 9150449851752004452406) (lf 11879702699) (lf 11879702699)) (node (lf 53331750395977) (lf 936825694213242892) (lf 53331750395977) (lf 53331750395977)) (node (lf 3195139) (lf 882809992917844030) (lf 3195139) (lf 3195139))) (node (node (lf 11879456905) (lf 7822320292945868685340) (lf 11879456905) (lf 11879456905)) (node (lf 1414164371814563866) (lf 7822338331533634011208) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 1558297154224275530) (lf 1044919782924828694) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3162411) (lf 1044957166320730200) (lf 3162411) (lf 3162411))) (node (node (lf 18143888187405) (lf 126457259802696) (lf 18143888187405) (lf 18143888187405)) (node (lf 42336097181763) (lf 5460866824533992112136) (lf 42336097181763) (lf 42336097181763)) (node (lf 128108474425541) (lf 855785094605422618) (lf 128108474425541) (lf 128108474425541)) (lf 3359067))) (node (node (node (lf 1597579) (lf 12482723851) (lf 1597579) (lf 1597579)) (node (lf 88859811120685952352403462) (lf 864793387331960884) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1663051) (lf 7305604284502109274124) (lf 1663051) (lf 1663051)) (node (lf 974931) (lf 7674701309857208188966) (lf 974931) (lf 974931))) (node (node (lf 6346382602072256233604) (lf 1008918475777507404) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 106114751783085) (lf 8265123229802647207990) (lf 106114751783085) (lf 106114751783085)) (node (lf 1008921229322158224) (lf 7231817312605183361044) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 3326217) (lf 130857454469224) (lf 3326217) (lf 3326217))) (node (node (lf 1220629) (lf 109962706092076) (lf 1220629) (lf 1220629)) (node (lf 4362592287) (lf 8265096220299510841420) (lf 4362592287) (lf 4362592287)) (node (lf 1843357) (lf 1044931877552914454) (lf 1843357) (lf 1843357)) (lf 3359031)) (node (node (lf 4228128799) (lf 125358956118106) (lf 4228128799) (lf 4228128799)) (node (lf 125908377182403) (lf 5903651732698609958920) (lf 125908377182403) (lf 125908377182403)) (node (lf 128108608413863) (lf 7674593220167616217120) (lf 128108608413863) (lf 128108608413863)) (lf 3514795))) (node (node (node (lf 10000343173) (lf 15436144742) (lf 10000343173) (lf 10000343173)) (node (lf 102816082649251) (lf 1035940071326974004) (lf 102816082649251) (lf 102816082649251)) (node (lf 12249124497688531386380) (lf 7674593209172499939340) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 958517) (lf 8560081977201117233194) (lf 958517) (lf 958517))) (node (node (lf 81605370723245044590002182) (lf 123152416636939) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 12550824099) (lf 8412580091001303466042) (lf 12550824099) (lf 12550824099)) (node (lf 14698569875) (lf 747678907909849108) (lf 14698569875) (lf 14698569875)) (node (lf 3326229) (lf 891820484265033796) (lf 3326229) (lf 3326229))) (node (node (lf 1252030384766599174) (lf 15435874356) (lf 1252030384766599174) (lf 1252030384766599174)) (node (lf 864796144030826654) (lf 9150621000632472748108) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 53332690018337) (lf 1044943972181000214) (lf 53332690018337) (lf 53332690018337)) (lf 3547567)) (node (node (lf 10625612834976808796176) (lf 981879282806980652) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 12027628456416746422278) (lf 7305766411889671651336) (lf 12027628456416746422278) (lf 12027628456416746422278)) (node (lf 66527500755045) (lf 7674737335355692335136) (lf 66527500755045) (lf 66527500755045)) (lf 3408241))) (node (node (node (lf 1368199) (lf 112159514787892) (lf 1368199) (lf 1368199)) (node (lf 97318390292645) (lf 1117015860944044084) (lf 97318390292645) (lf 97318390292645)) (node (lf 6375989323) (lf 909828289194442764) (lf 6375989323) (lf 6375989323)) (node (lf 13872496543863466164312) (lf 1071961176730484784) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 1187857) (lf 10469851164) (lf 1187857) (lf 1187857)) (node (lf 135802102669479) (lf 8265042170506912530496) (lf 135802102669479) (lf 135802102669479)) (node (lf 135254830104774) (lf 882786896731209748) (lf 135254830104774) (lf 135254830104774)) (node (lf 3522845) (lf 8560226107782356140102) (lf 3522845) (lf 3522845))) (node (node (lf 85232590957989897410068490) (lf 119859250413626) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 4765294659) (lf 9150593986731289870426) (lf 4765294659) (lf 4765294659)) (node (lf 7181492323) (lf 7674566195271317061658) (lf 7181492323) (lf 7181492323)) (lf 3457357)) (node (node (lf 2886000675) (lf 7822338316140471222316) (lf 2886000675) (lf 2886000675)) (node (lf 48933703852103) (lf 1071971069650927624) (lf 48933703852103) (lf 48933703852103)) (node (lf 58830516477995) (lf 7305676355290286866468) (lf 58830516477995) (lf 58830516477995)) (lf 3187075)))) (node (node (node (node (lf 548899) (lf 918820090991050763) (lf 548899) (lf 548899)) (node (lf 94569074278532) (lf 9150620983040286703660) (lf 94569074278532) (lf 94569074278532)) (node (lf 114912455614601) (lf 882782497342144524) (lf 114912455614601) (lf 114912455614601)) (node (lf 131407076245678) (lf 7305703377987562766374) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 1663115) (lf 102263910383674) (lf 1663115) (lf 1663115)) (node (lf 11745452199) (lf 7822338321638029361206) (lf 11745452199) (lf 11745452199)) (node (lf 101553310987325458780586000) (lf 1071984264059093004) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 3293443) (lf 1044939579503476798) (lf 3293443) (lf 3293443))) (node (node (lf 14027202705) (lf 9150503880653881835548) (lf 14027202705) (lf 14027202705)) (node (lf 105015911211163) (lf 9150503904843137646664) (lf 105015911211163) (lf 105015911211163)) (node (lf 14967070875) (lf 130852621385750) (lf 14967070875) (lf 14967070875)) (lf 3391789)) (node (node (lf 88521223397525) (lf 119860458373196) (lf 88521223397525) (lf 88521223397525)) (node (lf 55530505183301) (lf 7453115184498247565320) (lf 55530505183301) (lf 55530505183301)) (node (lf 127558718603460) (lf 8560181047596826542106) (lf 127558718603460) (lf 127558718603460)) (lf 3490139))) (node (node (node (lf 7158066364012550996100) (lf 12885426187) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 819750800901554310) (lf 1026926274868150324) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 8043708269824413548682) (lf 1071941383104970764) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 679987) (lf 891803991590617126) (lf 679987) (lf 679987))) (node (node (lf 7527046286980775231620) (lf 112159515033676) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 97318457409680) (lf 8412724203990356328502) (lf 97318457409680) (lf 97318457409680)) (node (lf 5704933443) (lf 8559982885914686996500) (lf 5704933443) (lf 5704933443)) (node (lf 3260685) (lf 1071964476204941374) (lf 3260685) (lf 3260685))) (node (node (lf 46732801187861) (lf 125355869110316) (lf 46732801187861) (lf 46732801187861)) (node (lf 96111964126363120197550110) (lf 8265123241897275113548) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 1008926177527169180) (lf 882809985133166614) (lf 1008926177527169180) (lf 1008926177527169180)) (lf 3440955)) (node (node (lf 6375596059) (lf 125359358771296) (lf 6375596059) (lf 6375596059)) (node (lf 125907571875973) (lf 7305631303900850290696) (lf 125907571875973) (lf 125907571875973)) (node (lf 135805726941383) (lf 1071953479075233824) (lf 135805726941383) (lf 135805726941383)) (lf 3457381))) (node (node (node (lf 11074117765) (lf 16643981323) (lf 11074117765) (lf 11074117765)) (node (lf 837764100167843978) (lf 1008922871206674484) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 114912724082829) (lf 7010528436916257636364) (lf 114912724082829) (lf 114912724082829)) (node (lf 8121147447) (lf 8560181056392919564330) (lf 8121147447) (lf 8121147447))) (node (node (lf 1433745) (lf 1117018061242564708) (lf 1433745) (lf 1433745)) (node (lf 1387172460461703188) (lf 8265042167208377647162) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 46734814781461) (lf 7305703368091958116372) (lf 46734814781461) (lf 46734814781461)) (node (lf 3277079) (lf 936856480538820676) (lf 3277079) (lf 3277079))) (node (node (lf 12416458901) (lf 105565330604086) (lf 12416458901) (lf 12416458901)) (node (lf 175926223028272) (lf 8486484175180238897236) (lf 175926223028272) (lf 175926223028272)) (node (lf 1585320401457315872) (lf 999913472794427414) (lf 1585320401457315872) (lf 1585320401457315872)) (lf 3260741)) (node (node (lf 12953329823) (lf 7822239236948668891180) (lf 12953329823) (lf 12953329823)) (node (lf 12027736546106338197510) (lf 7453367386077380771848) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 8121032805) (lf 936836689329520672) (lf 8121032805) (lf 8121032805)) (lf 3506545))) (node (node (node (lf 9740205138888510980100) (lf 119856096297012) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 96768634470564) (lf 136347495776308) (lf 96768634470564) (lf 96768634470564)) (node (lf 14966989007) (lf 7674701295563557027852) (lf 14966989007) (lf 14966989007)) (node (lf 136905775456441) (lf 7674737344151785357360) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 5435957261) (lf 918820090991247388) (lf 5435957261) (lf 5435957261)) (node (lf 1107989974287311026) (lf 918839884214009920) (lf 1107989974287311026) (lf 1107989974287311026)) (node (lf 16510599366) (lf 8560181044298291658772) (lf 16510599366) (lf 16510599366)) (node (lf 3277089) (lf 130855171981382) (lf 3277089) (lf 3277089))) (node (node (lf 120409073885339) (lf 109964048269376) (lf 120409073885339) (lf 120409073885339)) (node (lf 6644359235) (lf 1117012562409242714) (lf 6644359235) (lf 6644359235)) (node (lf 15369789635) (lf 7305649328194964455450) (lf 15369789635) (lf 15369789635)) (lf 3244369)) (node (node (lf 11476967587) (lf 918828889097732140) (lf 11476967587) (lf 11476967587)) (node (lf 48933166964745) (lf 5903624713299868942348) (lf 48933166964745) (lf 48933166964745)) (node (lf 13355929156955920744490) (lf 7305703376888051138596) (lf 13355929156955920744490) (lf 13355929156955920744490)) (lf 3416479)))) (node (node (node (node (lf 1204357) (lf 85769020735499) (lf 1204357) (lf 1204357)) (node (lf 1026915284114751620) (lf 900819985864507444) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 128106595131529) (lf 76971719704588) (lf 128106595131529) (lf 128106595131529)) (node (lf 202317388120112) (lf 882806693175001126) (lf 202317388120112) (lf 202317388120112))) (node (node (lf 80999653353768227677749252) (lf 954868683179196480) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 16040452263) (lf 8486421108292781178934) (lf 16040452263) (lf 16040452263)) (node (lf 123709085556937) (lf 891794094777614356) (lf 123709085556937) (lf 123709085556937)) (node (lf 3449251) (lf 936857586492899398) (lf 3449251) (lf 3449251))) (node (node (lf 1812111379) (lf 981870487788011548) (lf 1812111379) (lf 1812111379)) (node (lf 104466155389082) (lf 8265123239698251857992) (lf 104466155389082) (lf 104466155389082)) (node (lf 120410684874907) (lf 936839987327189014) (lf 120410684874907) (lf 120410684874907)) (lf 3244337)) (node (node (lf 10537361549) (lf 136353133035596) (lf 10537361549) (lf 10537361549)) (node (lf 97926090784102505085681668) (lf 7305577260705321746440) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 127558718357668) (lf 8560226083593100328986) (lf 127558718357668) (lf 127558718357668)) (lf 3244383))) (node (node (node (lf 4630585349) (lf 14228185172) (lf 4630585349) (lf 4630585349)) (node (lf 8486322024707295297670) (lf 981894675969933364) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 981897982089117834) (lf 7305631306099873546252) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 2023603) (lf 936839987864404006) (lf 2023603) (lf 2023603))) (node (node (lf 385041) (lf 1117009264881107028) (lf 385041) (lf 385041)) (node (lf 3691421747) (lf 8486529194683838267446) (lf 3691421747) (lf 3691421747)) (node (lf 1745107) (lf 7305631310497920057364) (lf 1745107) (lf 1745107)) (node (lf 3211535) (lf 8560199081786545356862) (lf 3211535) (lf 3211535))) (node (node (lf 10537312403) (lf 12482723892) (lf 10537312403) (lf 10537312403)) (node (lf 106115691372719) (lf 9150566957436944203852) (lf 106115691372719) (lf 106115691372719)) (node (lf 12913153249393756454942) (lf 130854634897430) (lf 12913153249393756454942) (lf 12913153249393756454942)) (lf 3309887)) (node (node (lf 10805829787) (lf 126459138850916) (lf 10805829787) (lf 10805829787)) (node (lf 8412670172896167502018) (lf 828753600028393480) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 9076870068535266394310) (lf 855771896036704288) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3359083))) (node (node (node (lf 13221798021) (lf 837764092583575563) (lf 13221798021) (lf 13221798021)) (node (lf 26941055131661) (lf 1008926169741606964) (lf 26941055131661) (lf 26941055131661)) (node (lf 14027432077) (lf 1071950179198124044) (lf 14027432077) (lf 14027432077)) (node (lf 16712130791) (lf 1044928579018358826) (lf 16712130791) (lf 16712130791))) (node (node (lf 1695883) (lf 10469408796) (lf 1695883) (lf 1695883)) (node (lf 34638307680279) (lf 9150539925943575281722) (lf 34638307680279) (lf 34638307680279)) (node (lf 12544308434414017740820) (lf 1071953478269927444) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 3195163) (lf 999906875724726340) (lf 3195163) (lf 3195163))) (node (node (lf 10738630792) (lf 119858981978166) (lf 10738630792) (lf 10738630792)) (node (lf 106115691389089) (lf 1008922871877861460) (lf 106115691389089) (lf 106115691389089)) (node (lf 15101321377) (lf 15972630550) (lf 15101321377) (lf 15101321377)) (lf 3227975)) (node (node (lf 15100813469) (lf 819749697295401004) (lf 15100813469) (lf 15100813469)) (node (lf 15503777987) (lf 1071964472581062664) (lf 15503777987) (lf 15503777987)) (node (lf 136904835916005) (lf 130852621844512) (lf 136904835916005) (lf 136904835916005)) (lf 3252619))) (node (node (node (lf 9731907717) (lf 136348770959412) (lf 9731907717) (lf 9731907717)) (node (lf 96768634421388) (lf 8264979114614571089974) (lf 96768634421388) (lf 96768634421388)) (node (lf 16040714443) (lf 7453376395475658784780) (lf 16040714443) (lf 16040714443)) (node (lf 16712007864) (lf 8560199074089963962416) (lf 16712007864) (lf 16712007864))) (node (node (lf 3288604689) (lf 7084369465202851627036) (lf 3288604689) (lf 3288604689)) (node (lf 12953526455) (lf 9150539929242110165056) (lf 12953526455) (lf 12953526455)) (node (lf 66526426865737) (lf 8560226080294565445652) (lf 66526426865737) (lf 66526426865737)) (node (lf 3227941) (lf 1071971074080112714) (lf 3227941) (lf 3227941))) (node (node (lf 8043492070650799079562) (lf 123158187999296) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 15235326147) (lf 9150621011627589025888) (lf 15235326147) (lf 15235326147)) (node (lf 1035953273856082082) (lf 7010528444612839030810) (lf 1035953273856082082) (lf 1035953273856082082)) (lf 3424597)) (node (node (lf 12013854883) (lf 8412670155297269645356) (lf 12013854883) (lf 12013854883)) (node (lf 44535120437257) (lf 6493920523659648335884) (lf 44535120437257) (lf 44535120437257)) (node (lf 7315742765) (lf 7305766427282834440228) (lf 7315742765) (lf 7315742765)) (lf 3539325))))) (node (node (node (node (node (lf 286725) (lf 3473791) (lf 286725) (lf 286725)) (node (lf 1351717) (lf 981879283881033772) (lf 1351717) (lf 1351717)) (node (lf 48933703852041) (lf 7453151215494289850380) (lf 48933703852041) (lf 48933703852041)) (node (lf 7315693613) (lf 936838888352776228) (lf 7315693613) (lf 7315693613))) (node (node (lf 106507) (lf 954863182198259719) (lf 106507) (lf 106507)) (node (lf 3154468903) (lf 7822284278442500816950) (lf 3154468903) (lf 3154468903)) (node (lf 44535523156041) (lf 1071965572361142284) (lf 44535523156041) (lf 44535523156041)) (node (lf 25636356158) (lf 1071971072335282224) (lf 25636356158) (lf 25636356158))) (node (node (lf 11879456909) (lf 8265006121918684200988) (lf 11879456909) (lf 11879456909)) (node (lf 34638576050203) (lf 1008911876761583680) (lf 34638576050203) (lf 34638576050203)) (node (lf 12691900407449987481672) (lf 1071984264595963924) (lf 12691900407449987481672) (lf 12691900407449987481672)) (node (lf 3260711) (lf 8560289163674697580624) (lf 3260711) (lf 3260711))) (node (node (lf 18143888236565) (lf 112163608428616) (lf 18143888236565) (lf 18143888236565)) (node (lf 15235375299) (lf 936830094205911060) (lf 15235375299) (lf 15235375299)) (node (lf 107598678076773038304280612) (lf 828759098794573850) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (lf 3227993))) (node (node (node (lf 1597575) (lf 1138740) (lf 1597575) (lf 1597575)) (node (lf 10846928735012479320070) (lf 1035927976698888244) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 1044945627757707400) (lf 6493947545257412608012) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 958563) (lf 999900283486847014) (lf 958563) (lf 958563))) (node (node (lf 112711552868493) (lf 954875280517398604) (lf 112711552868493) (lf 112711552868493)) (node (lf 3288702993) (lf 8486457137089800208438) (lf 3288702993) (lf 3288702993)) (node (lf 8265082710607389065360) (lf 6125012668180596998164) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 3227913) (lf 114361558040656) (lf 3227913) (lf 3227913))) (node (node (lf 12013756563) (lf 100067101294636) (lf 12013756563) (lf 12013756563)) (node (lf 35738356211759) (lf 9150593976835685220424) (lf 35738356211759) (lf 35738356211759)) (node (lf 1794205) (lf 891809487940616214) (lf 1794205) (lf 1794205)) (lf 3473717)) (node (node (lf 1302559) (lf 14227947604) (lf 1302559) (lf 1302559)) (node (lf 117111478853827) (lf 891787497707847688) (lf 117111478853827) (lf 117111478853827)) (node (lf 131407277777095) (lf 8191093047033168429088) (lf 131407277777095) (lf 131407277777095)) (lf 3408225))) (node (node (node (lf 4630683653) (lf 15033524320) (lf 4630683653) (lf 4630683653)) (node (lf 96218878664867) (lf 981896874993221684) (lf 96218878664867) (lf 96218878664867)) (node (lf 44535388872717) (lf 828753600296828940) (lf 44535388872717) (lf 44535388872717)) (node (lf 991349) (lf 828759099868315690) (lf 991349) (lf 991349))) (node (node (lf 385031) (lf 1117012563415990362) (lf 385031) (lf 385031)) (node (lf 12550856883) (lf 7527136375461634375738) (lf 12550856883) (lf 12550856883)) (node (lf 1728707) (lf 828753600833699860) (lf 1728707) (lf 1728707)) (node (lf 3178773) (lf 130854635110462) (lf 3178773) (lf 3178773))) (node (node (lf 954848892909928580) (lf 14630469684) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 864796144299327662) (lf 1026932872340865100) (lf 864796144299327662) (lf 864796144299327662)) (node (lf 1008928926708908190) (lf 130855037599766) (lf 1008928926708908190) (lf 1008928926708908190)) (lf 3473729)) (node (node (lf 14966841503) (lf 16643981418) (lf 14966841503) (lf 14966841503)) (node (lf 8412670172896167501956) (lf 855785093397463048) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 9076870067985174806694) (lf 7674728328156437577760) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3539307))) (node (node (node (lf 319495) (lf 94565113888779) (lf 319495) (lf 319495)) (node (lf 11068532859376786292772) (lf 1026943867054456884) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 5436465223) (lf 8560081960708442816524) (lf 5436465223) (lf 5436465223)) (node (lf 2023607) (lf 7305766433879904206896) (lf 2023607) (lf 2023607))) (node (node (lf 1695903) (lf 123155772080156) (lf 1695903) (lf 1695903)) (node (lf 11437512780695877238806) (lf 1116994970223198266) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 117112082825364) (lf 8560145015501272629268) (lf 117112082825364) (lf 117112082825364)) (node (lf 3391773) (lf 1071967775276744774) (lf 3391773) (lf 3391773))) (node (node (lf 50031738724379) (lf 136351656640566) (lf 50031738724379) (lf 50031738724379)) (node (lf 869299194036617376) (lf 8412724223781565628506) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 6913040483) (lf 7010483408616565243930) (lf 6913040483) (lf 6913040483)) (lf 3195211)) (node (node (lf 1335331) (lf 8265042159511796252716) (lf 1335331) (lf 1335331)) (node (lf 48933166964805) (lf 936823495189987336) (lf 48933166964805) (lf 48933166964805)) (node (lf 136355080093896) (lf 7674593222366639472676) (lf 136355080093896) (lf 136355080093896)) (lf 3473785)))) (node (node (node (node (lf 548875) (lf 10469212167) (lf 548875) (lf 548875)) (node (lf 10773348923200854310916) (lf 9150593961442522431532) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 128106595147973) (lf 8559955859918876213260) (lf 128106595147973) (lf 128106595147973)) (node (lf 131407076245678) (lf 130852890279972) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 1155211) (lf 864793387331960843) (lf 1155211) (lf 1155211)) (node (lf 11879702695) (lf 7822320307239519846454) (lf 11879702695) (lf 11879702695)) (node (lf 5436448841) (lf 8191291194421656813580) (lf 5436448841) (lf 5436448841)) (node (lf 3227907) (lf 891817192172601406) (lf 3227907) (lf 3227907))) (node (node (lf 14026940553) (lf 8412634117704157593628) (lf 14026940553) (lf 14026940553)) (node (lf 1414162721943142426) (lf 8043699260418551283784) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 1558297154224275482) (lf 891800691847462934) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3195179) (lf 130857453813848) (lf 3195179) (lf 3195179))) (node (node (lf 1279039888305635348) (lf 13422641224) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 46734412128323) (lf 5682227753418909384712) (lf 46734412128323) (lf 46734412128323)) (node (lf 128108474425509) (lf 909828290133966874) (lf 128108474425509) (lf 128108474425509)) (lf 3391835))) (node (node (node (lf 1335443) (lf 12483387450) (lf 1335443) (lf 1335443)) (node (lf 100617059360931) (lf 1116994970222805044) (lf 100617059360931) (lf 100617059360931)) (node (lf 58829174317131) (lf 7453178237092054122508) (lf 58829174317131) (lf 58829174317131)) (node (lf 974899) (lf 7674728331454972461094) (lf 974899) (lf 974899))) (node (node (lf 7526974222789667537028) (lf 1008918473160097803) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 106114751766673) (lf 8412697182392592056374) (lf 106114751766673) (lf 106114751766673)) (node (lf 1008921229187940496) (lf 7305604288900155785236) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 3178765) (lf 7305793463174249873470) (lf 3178765) (lf 3178765))) (node (node (lf 29139004465171) (lf 116559775957036) (lf 29139004465171) (lf 29139004465171)) (node (lf 4228341815) (lf 8412670172889455689804) (lf 4228341815) (lf 4228341815)) (node (lf 1745101) (lf 130853695258646) (lf 1745101) (lf 1745101)) (lf 3424567)) (node (node (lf 6375612447) (lf 126458467762266) (lf 6375612447) (lf 6375612447)) (node (lf 125907840344261) (lf 7231817306008113594376) (lf 125907840344261) (lf 125907840344261)) (node (lf 131407143526599) (lf 7305703374689027883040) (lf 131407143526599) (lf 131407143526599)) (lf 3375461))) (node (node (node (lf 11074084997) (lf 15435874315) (lf 11074084997) (lf 11074084997)) (node (lf 6862972516324592599178) (lf 112157300195380) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 12249124496039062568972) (lf 747674509863337996) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 2023543) (lf 1071953479746322474) (lf 2023543) (lf 2023543))) (node (node (lf 1187979) (lf 1117015860944044039) (lf 1187979) (lf 1187979)) (node (lf 12550824083) (lf 9150449853951027707962) (lf 12550824083) (lf 12550824083)) (node (lf 1744981) (lf 7010528441314304147476) (lf 1744981) (lf 1744981)) (node (lf 3162391) (lf 8191246189211708604484) (lf 3162391) (lf 3162391))) (node (node (lf 1252030385236402182) (lf 868404) (lf 1252030385236402182) (lf 1252030385236402182)) (node (lf 860289795624386718) (lf 1117004865827848268) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 53332689952801) (lf 936859778536783894) (lf 53332689952801) (lf 53332689952801)) (lf 3178821)) (node (node (lf 10625756950164884652048) (lf 1026915279751774252) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 98531217785703672605851654) (lf 7674701293364533772296) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 8121032807) (lf 891800693055733792) (lf 8121032807) (lf 8121032807)) (lf 3441009))) (node (node (node (lf 1630343) (lf 116557292929076) (lf 1630343) (lf 1630343)) (node (lf 97318390292621) (lf 125351439925300) (lf 97318390292621) (lf 97318390292621)) (node (lf 6375989319) (lf 936849886958714892) (lf 6375989319) (lf 6375989319)) (node (lf 1693419988264583272) (lf 7674728336952530599984) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 1140957193) (lf 136349911810076) (lf 1140957193) (lf 1140957193)) (node (lf 105015642841255) (lf 9150485886046581620800) (lf 105015642841255) (lf 105015642841255)) (node (lf 14899888326) (lf 7674737328758622568468) (lf 14899888326) (lf 14899888326)) (node (lf 3178785) (lf 1071971073811677254) (lf 3178785) (lf 3178785))) (node (node (lf 87421711769747) (lf 123157785346106) (lf 87421711769747) (lf 87421711769747)) (node (lf 5033730115) (lf 9150612001129799385178) (lf 5033730115) (lf 5033730115)) (node (lf 7181459523) (lf 720660608680460314) (lf 7181459523) (lf 7181459523)) (lf 3490125)) (node (node (lf 3422871587) (lf 8043699245025388494892) (lf 3422871587) (lf 3422871587)) (node (lf 57729796874311) (lf 1044909887320686600) (lf 57729796874311) (lf 57729796874311)) (node (lf 1630362445917470794) (lf 8560054952304818077732) (lf 1630362445917470794) (lf 1630362445917470794)) (lf 3219847)))) (node (node (node (node (lf 77978150488493595035746308) (lf 954848888546885643) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 125355869642914) (lf 1116987273641803820) (lf 125355869642914) (lf 125355869642914)) (node (lf 128106595147913) (lf 891789696731103244) (lf 128106595147913) (lf 128106595147913)) (node (lf 7315726385) (lf 7674638259462424887334) (lf 7315726385) (lf 7315726385))) (node (node (lf 1155085) (lf 1116994970222804999) (lf 1155085) (lf 1155085)) (node (lf 12819226795) (lf 8043699250522946633782) (lf 12819226795) (lf 12819226795)) (node (lf 114912858317001) (lf 693635708220522516) (lf 114912858317001) (lf 114912858317001)) (node (lf 3318163) (lf 130854635896894) (lf 3318163) (lf 3318163))) (node (node (lf 7674638256168252833928) (lf 8486457122796149047324) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 102816351084699) (lf 8043735289215570313288) (lf 102816351084699) (lf 102816351084699)) (node (lf 14698569883) (lf 891802890870751254) (lf 14698569883) (lf 14698569883)) (lf 3457325)) (node (node (lf 88521223397517) (lf 123158993305676) (lf 88521223397517) (lf 88521223397517)) (node (lf 55531042054213) (lf 7674476113383164837896) (lf 55531042054213) (lf 55531042054213)) (node (lf 127558718603428) (lf 7674755346455666966554) (lf 127558718603428) (lf 127558718603428)) (lf 3539291))) (node (node (node (lf 872488965) (lf 13422878792) (lf 872488965) (lf 872488965)) (node (lf 1035923583015338118) (lf 1116998268757737524) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 927853687049044106) (lf 6272613637970259607564) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 13651122103079349665842) (lf 8560181054193896308774) (lf 13651122103079349665842) (lf 13651122103079349665842))) (node (node (lf 139275) (lf 1117004867103031372) (lf 139275) (lf 139275)) (node (lf 105564995960976) (lf 8486511180285328752694) (lf 105564995960976) (lf 105564995960976)) (node (lf 5704933395) (lf 6272613642368306118676) (lf 5704933395) (lf 5704933395)) (node (lf 3293453) (lf 7674737351848366751806) (lf 3293453) (lf 3293453))) (node (node (lf 46732801122309) (lf 126455380754476) (lf 46732801122309) (lf 46732801122309)) (node (lf 106115691405495) (lf 8412697194487219961932) (lf 106115691405495) (lf 106115691405495)) (node (lf 1826911) (lf 891817184522125334) (lf 1826911) (lf 1826911)) (lf 3473723)) (node (node (lf 4228112407) (lf 126458870415456) (lf 4228112407) (lf 4228112407)) (node (lf 125908377247941) (lf 7674566185375712411656) (lf 125908377247941) (lf 125908377247941)) (node (lf 135805726941351) (lf 1044936279357980704) (lf 135805726941351) (lf 135805726941351)) (lf 3424615))) (node (node (node (lf 13221601413) (lf 16644137080) (lf 13221601413) (lf 13221601413)) (node (lf 837765199679471754) (lf 1026937269984591924) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 112713566560397) (lf 7453250294686092181516) (lf 112713566560397) (lf 112713566560397)) (node (lf 974951) (lf 8560199070791429079082) (lf 974951) (lf 974951))) (node (node (lf 1695889) (lf 136347495776267) (lf 1695889) (lf 1695889)) (node (lf 11363716796102272647188) (lf 9150503897146556252218) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 48933972254741) (lf 7674638249566820237332) (lf 48933972254741) (lf 48933972254741)) (node (lf 3293463) (lf 8191291225207982391364) (lf 3293463) (lf 3293463))) (node (node (lf 12416360585) (lf 109963377180726) (lf 12416360585) (lf 12416360585)) (node (lf 175926223028256) (lf 981901274113589332) (lf 175926223028256) (lf 175926223028256)) (node (lf 1585320401457250336) (lf 1044949469739221014) (lf 1585320401457250336) (lf 1585320401457250336)) (lf 3342661)) (node (node (lf 15100813471) (lf 8264961094718503436332) (lf 15100813471) (lf 15100813471)) (node (lf 13490512067) (lf 7674728314962298044424) (lf 13490512067) (lf 13490512067)) (node (lf 7047258185) (lf 8191291205416773091360) (lf 7047258185) (lf 7047258185)) (lf 3359091))) (node (node (node (lf 9740205138888510980100) (lf 123154631229492) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 792728653582860428) (lf 7527109351664846848054) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 16040730831) (lf 855760900920426508) (lf 16040730831) (lf 16040730831)) (node (lf 16712122600) (lf 891809489148756016) (lf 16712122600) (lf 16712122600))) (node (node (lf 2214731785) (lf 1026906483658752028) (lf 2214731785) (lf 2214731785)) (node (lf 1107986675685277862) (lf 9150503900445091135552) (lf 1107986675685277862) (lf 1107986675685277862)) (node (lf 135254830104774) (lf 7674755343157132083220) (lf 135254830104774) (lf 135254830104774)) (node (lf 3326241) (lf 8560289158177139441734) (lf 3326241) (lf 3326241))) (node (node (lf 102815008776339) (lf 112163071557696) (lf 102815008776339) (lf 102815008776339)) (node (lf 13356277955) (lf 8486529217773582450784) (lf 13356277955) (lf 13356277955)) (node (lf 15369789603) (lf 6272640667264605274138) (lf 15369789603) (lf 15369789603)) (lf 3260753)) (node (node (lf 12013838499) (lf 9150503889449974857772) (lf 12013838499) (lf 12013838499)) (node (lf 57729259986953) (lf 6051198665889813790732) (lf 57729259986953) (lf 57729259986953)) (node (lf 893035) (lf 7674638258362913259556) (lf 893035) (lf 893035)) (lf 3441021)))) (node (node (node (node (lf 1335429) (lf 1116978478555529244) (lf 1335429) (lf 1335429)) (node (lf 125355869642884) (lf 918834384642424884) (lf 125355869642884) (lf 125355869642884)) (node (lf 128107132035209) (lf 1044912086343401484) (lf 128107132035209) (lf 128107132035209)) (node (lf 202317387923504) (lf 891813892429758502) (lf 202317387923504) (lf 202317387923504))) (node (node (lf 81000833945388945089052676) (lf 981890277923356683) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 16040583343) (lf 918834386655871030) (lf 16040583343) (lf 16040583343)) (node (lf 114912724066449) (lf 936830091722407956) (lf 114912724066449) (lf 114912724066449)) (node (lf 3482023) (lf 108863999901766) (lf 3482023) (lf 3482023))) (node (node (lf 1812127763) (lf 8412724189696705167388) (lf 1812127763) (lf 1812127763)) (node (lf 102816283967642) (lf 9150566955237920948296) (lf 102816283967642) (lf 102816283967642)) (node (lf 999919527894007962) (lf 792726996127137814) (lf 999919527894007962) (lf 999919527894007962)) (lf 3260721)) (node (node (lf 88521223348365) (lf 119860995244116) (lf 88521223348365) (lf 88521223348365)) (node (lf 97926681079912863791333380) (lf 7674512142180183867400) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1892455) (lf 1044919782925336602) (lf 1892455) (lf 1892455)) (lf 3277151))) (node (node (node (lf 1409392645) (lf 14228217940) (lf 1409392645) (lf 1409392645)) (node (lf 1400875) (lf 1008916274136809524) (lf 1400875) (lf 1400875)) (node (lf 1679437) (lf 7674566187574735667212) (lf 1679437) (lf 1679437)) (node (lf 1859795) (lf 8191291208715307974694) (lf 1859795) (lf 1859795))) (node (node (lf 647185) (lf 1008926172358901850) (lf 647185) (lf 647185)) (node (lf 3959857203) (lf 1026920777712959542) (lf 3959857203) (lf 3959857203)) (node (lf 14698586323) (lf 7674566191972782178324) (lf 14698586323) (lf 14698586323)) (node (lf 3244303) (lf 936853182003937342) (lf 3244303) (lf 3244303))) (node (node (lf 14295408787) (lf 12885426228) (lf 14295408787) (lf 14295408787)) (node (lf 106115691372703) (lf 8412724216084984234060) (lf 106115691372703) (lf 106115691372703)) (node (lf 15101321435) (lf 891820483057057814) (lf 15101321435) (lf 15101321435)) (lf 3350935)) (node (node (lf 12819112095) (lf 15301689444) (lf 12819112095) (lf 12819112095)) (node (lf 7822338331541218279556) (lf 7305658325498614562824) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 9076870068535266394278) (lf 8191210140623480274976) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3391851))) (node (node (node (lf 7231862348606289805445) (lf 864785690750451723) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 24741897609229) (lf 1026940568519524404) (lf 24741897609229) (lf 24741897609229)) (node (lf 13758931085) (lf 7010555458514021908492) (lf 13758931085) (lf 13758931085)) (node (lf 2040055) (lf 130853292933162) (lf 2040055) (lf 2040055))) (node (node (lf 1302663) (lf 100066027552796) (lf 1302663) (lf 1302663)) (node (lf 34638307581975) (lf 8412697184591615311930) (lf 34638307581975) (lf 34638307581975)) (node (lf 12544308436063486509076) (lf 855785094202769428) (lf 12544308436063486509076) (lf 12544308436063486509076)) (node (lf 3244315) (lf 1044942872669519940) (lf 3244315) (lf 3244315))) (node (node (lf 12349341844) (lf 123157516910646) (lf 12349341844) (lf 12349341844)) (node (lf 106115691323553) (lf 9150593983432754987092) (lf 106115691323553) (lf 106115691323553)) (node (lf 123710025113761) (lf 1044957166320730134) (lf 123710025113761) (lf 123710025113761)) (lf 3260743)) (node (node (lf 12953329809) (lf 9150404810258172526636) (lf 12953329809) (lf 12953329809)) (node (lf 15503843527) (lf 7674737322161552801800) (lf 15503843527) (lf 15503843527)) (node (lf 128108608659657) (lf 8560289137286418513952) (lf 128108608659657) (lf 128108608659657)) (lf 3375481))) (node (node (node (lf 13490004101) (lf 837769590141796363) (lf 13490004101) (lf 13490004101)) (node (lf 1433647) (lf 8412553067204515938358) (lf 1433647) (lf 1433647)) (node (lf 14966972615) (lf 7674737324360576057356) (lf 14966972615) (lf 14966972615)) (node (lf 25502318700) (lf 1071967773800349744) (lf 25502318700) (lf 25502318700))) (node (node (lf 5436088337) (lf 8486322014807327686684) (lf 5436088337) (lf 5436088337)) (node (lf 16711622839) (lf 8265123235300205346880) (lf 16711622839) (lf 16711622839)) (node (lf 66526963769417) (lf 1071971070456234004) (lf 66526963769417) (lf 66526963769417)) (node (lf 3309861) (lf 1044946171204403274) (lf 3309861) (lf 3309861))) (node (node (lf 8043618172539944263818) (lf 125357211287616) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 13624729795) (lf 1117015860944126048) (lf 13624729795) (lf 13624729795)) (node (lf 1876069) (lf 7674611231267590848538) (lf 1876069) (lf 1876069)) (lf 3473749)) (node (node (lf 15235080355) (lf 954857686116761644) (lf 15235080355) (lf 15235080355)) (node (lf 57730333745221) (lf 828743704692031500) (lf 57730333745221) (lf 57730333745221)) (node (lf 893029) (lf 7674701308757696561188) (lf 893029) (lf 893029)) (lf 3359103))))))
set_option maxRecDepth 524288 in
private def p28193 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x418e3ad87678fde1d9a823c093051a03aa21cc09508711d7603190468d7f033435d86bf0fda1f74351875d208f411c1e6443d812a10f2830c06d051e03aa82fc3fd092941560d9808920a9417607482b4a0b7120c82c47bf8f7e1fd44018680a0b30a74308505785be1c2282ac11f20a70b7c0a85051806e0282827c0d7056d0b8607c846b05c1412e232806306e6412a826c06320970fc41e7504985321842823c00900e9052e031814aa08b034c07282b48d231a9c3ba42e187ee018c34842dd85c20b7479950438d7603327d8cfb104511f663fa87d90c6d41061928952a07b018c81e503f81ce0394308407b80c601ea81ec03b00e540ee07b82830e113f7e031803d080601d27dec5a90c291c260318fdf0f421c241138011000e3ef27efc0630d561b5c7ef503980c6053a81bc0d301ca0ada81ac32f111d40ce36986de9f8f005c0668fc70d191c463d08710a06303a425647538fba1d4a817c1f504f11d8e39f8762a05b0d6c15b46bd8d7a0332815c107056140a67f981cc9fa707cc7e9502780c603bc04e8075204b1a9c3594245860e09127d3c06d1f4d408e148834aa043022c12250078c8e401a80fc29104e940761928354a03704b40ae501990061cce3fa8732a02f1b4c379501582220ada809c7790e7e1ae235bc7110f421ada380c08f020e09cc38050118fc61d12807c54708fe13ca806c28f0469402e33790098cfe1f843fa87f29f4f0a3c7d344af895e1552803c6510cdd1e3e3fa878e8fc71f943f146c38d8603323bdc7f50ef5401632682bf05a9400e15f830aa0030afc1694fff83860d3a7fec2c5065e0c2a7fdc4770c213fe623b80ea8d2f040c34b4ff7853e18427fac1f304293e2e32682bf1f151c363f6870c8e0b1f743824ff38de61a9e3ee86a69fd3019c7f44ff180ca052a0a8c06502a13fbe08080cc9f170b4c7c5830a8e6320043984fed81ce0d3a7f5c64d05a63e543374fe9807201ca358c7ef0d613cce31b867f1e661f5a7f2c6a10d091c3e78e87ae8e03015405646c58fde1c3a34cc0671fc91a5e047804b01591a2e3b180cd0d321b1203bc7010e121a2c34b86a30ec201da7ebc6bf01991a4606686bb0d7e1a2c34886a30eba01de7eb80769fcf1f743ae4fe583da08a27f1c37307a93f8601782569fbf01cc00281489fbb013c7a94fdb812a11c40754fd99fb20332369c7dd0da53f6636987dd0d7d054606686bf0d221b4c0a84fd780120f3a7eac7ed0d9d3f060328fc09f5b01cc0668fad0d453f4e14d806d05d608d2370c7c90dc13f4620683c09f733ee43804fcf836205227e6c5df04353f2e3f687008dbb1fbc36e47598fda1d627e4c0cd0d7e1a443ae83cc9f8f1fbc35e4fc58d163f0e37781ce82ff02440bf4fc1823e3efe06686bf0d221b4c0a546d58daa1f243834fbd829201cc7ddc6cf1f731fb435146c98fde1b2210fc093043d3d7e04a8f5e9f6f1a5c3844fb590063ece3fa87be9f631c2406686970d85087e14b8252842f085c00f821e9f5f07b4113471b8556033438d8fad8fda1aea7d5c0d301aa0d3a7d4c06d05363e9e0f982348fa3187434fc69f0fa13e96010803304293d0e0288f429f4717dc7d0c6570fff1a0c350c7ff0d421fc63f8867e9e4702440c143498ca23c8a1a3c34901ca0d1a7cfc66705fa0b2417a4f8b9f161cc27cec1fd03fe19127cdc6530ba619b27ccc7df0d421ffc7cbc6510d093e563f087238fea1c8a392c67f0aae1c943f94f9383f200d234dc78f0d36200c7c8c6590d091cb6400872c9f1f154c3bd87258fea1e9a34ec72506ae1a743a24f8d8ffe3e2e40087209f130b547b0c67f1ec21c92338c6470ce13e1e32f83010cf11f6e3ed86368efb1f943be478d8f1a20043724f8590021e327c1c7e50e493e0601780310af93dfe14b824e8d130a5412844bb896612ec1ce80170e9e1fb43444f7d8d02186c3ff88010f953dee2a984af8fc61f943d444a5894a035c2574f79803a00c41df4f7783ee07d418f4f7586360c7c04981f5052e094227ac37f09e93dce04a847906fe10f25f1cbe317ce0fbc5f04be397c62fac1f98bde9ee3034c06b85469edf197c33d4be3880a0fb45f14f6d80de198c1f0400180120014000846707da0f340a58f6b8ebe3da63e486d48b570f842d2c5a50b5619127b3c1c10a8d3d9606e80e30069162e2ff86490b163d8e33f87b31ec31f943fb41f983ee07e43224f5f88f610f27aec65f0ced3d6e24180ea9eb318e431f84f09eaf197433d4f558a72155a3ccc7ed0f313d4e035841f01053d462af847509593d3e07281e49e9b01ac08680829e9701ac20e80829e9304441b082b69e8f0a4c30944f5812a11e421a44ef89ea18ec2774f3d812a0de479e4f4588e601bc206837707c13d0e035810f0836020a7a0c1c10abe11d42a34f3f80d611cc20a83e09e7b114c23884349e7719fc1aa87f30fea1d0a79cc4310bf63cde2868f358cfe1e34799c8010fe13cc60fd824e9e5f17ec21885f29e5b191c33785870fc21ec63fa87b09e571824133c2671e5319fc38b87d30ff13c9e21885129e4b126c25180ea9e4719bc790c6831e3f1f7c78ec8010ffd3c6e094817c9e3318fc31d85c30b7a0a7411a44c38c8e195433844c18982130c01a4f178c060a943114f158c02112a789c2a50c06099a336c6470cd93c4624784931689) (ReplayFast.packedGroup 6 0x21c0e58190a27b1e443f18670a27712cc2894fff852e0c547ff51398eda1ba289bc0670ec23f9c7db8fd7001a08a289ac08f020a03aa899c01d0429439e0e690e7013944c602b80aea25f016410d50f5822643d2896c6b10eb544ae07d80ef01f2318a894c37307ee448a3fac0650fea3dac0a451279faa1aba892c03d01f2100c03a5123879e44867f08074a23f012c057511d8526446e23b860ea233146478d511781ae03543085115821a3d2e0288f4a80e70d4c0d68072a22706dc16f8148a22304840de819502f516d608a82b48b5f16bc2da8644a21f15f4322510d87060e04322506d85be41b436a8226a2170a441ad9100a2130df41df510788e60f82882c5490959440e0f4903d1f72089a880c115056d43fe20783e0a1fb01d487dd025013d43e61ad83449f873f547e150f7887e027a87ac55f03c906ce18381b302d143ce163831e86770cec07550f18522071c83b4f5b838e3d6a877c551092943b61b683cca1d701741df50e9839e027c873c6b10de1439624190b69eb70a7c7ad50e38d9204e2870c6d50455437e7f981cea1bb0afc18450db888e027a7a9c10f1ea543663518fd52159435e019821aa1ab15440e750d383f2086a868cff10daa08b2867cff11ed21a4a866d04300f1432e23984a68ffb04143fe50c98212068c22e80aea18f07240ae50c58e621fc2367c6cf20d1430e01983c0a183102c03d50bf880e01ea85ec54d039e405c7f850bb8e161d8c1e850b989ae04e285bc29f0c2540ee81d86c6a16b410c03d50b381a60d3a858c1f9043942be240837707c142b60d8811f1fe142ae24080eaa15317fc3dd50a7853e0d2a852c7710929428e7b48ff0a1433d8c2c4509f8b260f0a84ec40f0b551ad608f81a90d661abc35a86d30db61bd40a48169039a0b6c18283510689426e04e9091a1221aca84cc6a700f542463539068a0f70ddc1e150798d66417e3698ff0a0ab19fc828c74b06ad0df61be837b0c89413614f834ca0871a8c81dcfd51fe1409e35086809fc71fdc7d8c7ab0aa53c5620b907e97c71dbc3fb480189660e4c26c47fd8ac212b217cc66705f50bc6178863d05f112ee0338fb0897312e425d45ab80de16aa170c08d05c11a2e235868a80ef01a403b4245811609123fdc0fb20bd1fe614590548feb11b47f147f3810e409a3f7c5c917c51fb60d590908fcb01bc83d47dd80de41e20a5c1ab02951f6e0d5903a8fa7119c82647c9810e414203cc06300f101d603180748b1319242c44169811205a2113c067044d028604380a082d702240b5416d811205b21e8c06907a10f3e03483ce813b021c04e43cd80d20f321eac06907a90f4e03483d2845b019c116422980ce08a2115c06704550536032814c829f01940a7414980ca0522219c08d0865027e043809e8147021c05147c389223c5216bc64d05ad0b5632682d485b3193416c44df8c96137a26ec64b09b9136e32584da85a71934169466f8c8e19ba339c6470ce5136632584d88b0b19242c245878c92161a3dec7e50fb51ede3f287b68e5f1f9439747b38fca1eca3ddc7f50fe51c563fa87148dcf1fd4373468f8fba1a3a3d6c7dd0f751e1e3ee87868dfb1f7437e46cb8fba1b2a3b2c7ed20851d363f687648e971d343a5473b8e9a1cea395c74d0e551c663a687188ddb1d3437647ab8f5a1eaa3cac7ad0f291e063d687808edf1eb43b746eb8f5a1baa3dac7d30f851db63e9876c8f471f4c3da4637900218da3d0c8010f791cfe39f87a28f171cfc3c547798e7e1de23abc73f0ead1bfe3d086fe8f3f1f243cf47898f921e2237ac7c90de91a363f7868c8ea31fbc3a846fb8fde1bea33fc7fd0cfd1fde3fd867e8fe71fcc33f47d78ff219fa34ac7f70cfd18de3eb8636802f1a5400b46938d26005a347c68f002d1a36346801680e703dc0318072866b0c1c0d9828906693ebe0338fae9f9f047c0328fcea12b06a484a500d80da4032800c64d2001425e32f86788d13024c3444f7f81263dfa7a8c1131ea110d604a8434816b023c05a40b1811e02c211ac06d046910de04a84368877025421d423d80da08f211cc06d047108de0368236847701b411d42578126095a127c093049d0946049825084a7024c1294f3181263cc212ac09304a90f8603783e0815f023c05740ad811e02b2059c08f0165020e03580829e37024478d417d812205f20bdc09102f506060488180a053013c7a64fdd821e3f72039d02900e54256044811d030e05a238bc7d30e2d3fa607c8fe8a1270a1407e8353055541b60d9806720d91b3e08f81b10d461fb4367814a8e1303e43844fef822612a239ec7a10e791c260db87088ed31cfc3b446db8fda1b6a7e2c08701e6098c020809c8d7703f40468fef0aa23f1435d509182360522847c27b211b041c15b5089821a4222845c0310789422617e82b6a10f02440e29076a10b0a3c15a508380660f12840c1f304351b061ed84f2819b033436087c90f3e14f230ac2990c2941fe035804f010541b608f906ca0fb1b040664fef88ca3fba83dc417010541e608a847301d541de08a847501d5240e47d8329120541d614982b6a0b311f482c507386a60732838c1b720ad41be0458150a0db0b7c0a44fe18eb21a8a0c1c0911fc2060a345c063011a1a2c825506b800a41a60318072a0cf405c0e84faf850e3eba832c115208d)) (q (ReplayFast.packedGroup 6 0x1e360368237005603aa0c8c78d03214836304844aa40312f48fdc6670c8947ce2b485848f0718b43178782a30318bc33747bf8bee14e48c086310c5a1efc2f751818a7217dc8cc850c8b1318c426a8588982715cc609508b8c12026c6f9c7d70eda11426b9c5ff0ad246042f7450d8a7214325f1cbe30f85333e2b685ee996f02ac13c4ca987520ed401a4c97803a422a62fc32906ad316602b80b4986f193461b47cf8f661f3a417c5cf10a120ae417881301b603641a780dd01b620ac19786111d2d30a62b983db0b85305634a8f8305a5304e2ef8594916b196c2b68f3290c30b14430487784c6314a43ac5670c923cca438c8711836110460a4871888611146a1486983c6057a1b4c1e306d1218619791e4908f3c74341483f8c1221da41dc7bb0fc219ca409c30110ae20ec41788131045209e43085fb10d1204e41588ab01b600ac11a836106b6023c049809104f6081c41381a5116a204a413c647025a211c900852f18721a5441f8826908f195429685310a66149c61c887123f6211a438c6710fc21c8c3bd900110e2358c43a48b5914e30a418388b49157023c04982788e4f1e8c393486d857a0b5241dc83b105d210633186c0907f3e0c800483b8602215c0478093012221b44558813107e229c90085230a5e210441d81670136309241fc81306ba325c0b388410a461484900883f108e317c27d8c589097175442548ab81b6096406782b5115522d60478091182630a2455c0db01b222d4455488b8caa194c44548b584b2023c00d802b06ba22d41838c43042a22c245ac259003600ac45a4c9781b600ac11a80930122342c6bb8d7d05be20aa62fc08f0126333c62a818b1025310e12f825b18bd30de7b09000984f1f843919000916b22d410a8c96916b023c048825f04b6309a458cc4304ba37ca455c34f06c9229e0498ca9114e06240c58cb6914f32a4047809317f6061c61b48778bfa22d2436c08f0122076c29681a50a6604b40a1852710da4014394872b0f0221dc45888a71ac622aa43bc6471ae521b6323887710da21c443a860923e5427621885ee9ae7182433f4d71886214326b1c4b309b5342625e865f22d613cc84e86768f07136c16a872b0f05325e0478093012230846b8825d1ae5308e01582149827308c16f8c971a1206346094ca7856e09da611c08f0122358c653818d1845482e3eb92098d3e186a3e8c7d10fad35963eb87a30b0932a60478093012230946b2818d1951481e3da85f0a40b09e406d80cf056d44a62359128a40715cc32251f18036359e015821a99a345142f84cb98fae1a7c30f4c398bee180445a4c29811e024461c8c2898b3023c049830718b2062c6684c39a3e232e40c58c38985330a46b347eb8e561faa900c0290036051a3f4c7e9098547fe15f8f88a3fb14e42875025806e01d481287c8a3f70b1432384fb1f1221c2458c8b109f6229a8fcc1db06c547de0c68187186147d63de8804a3e713ec2599157a2ae1a52655d17709b11fae3f5866e985332ac0c68c28a3e3061c0c48c00a3df062c62051ed852a07ec11b51eb851e47828f4c05701610e564d18993072a26228f3c5fd1f4147962fe82430fe21cc418451e38402080c32251e183e608da8efc115095543fe1bb90fe856304441b082b0a3bb10dc292843ca3b702342368764a3b30a2c0dd8fd6a3af07a41064dcba3ae152c2a88dcaa3af3b742a78dc8a3ab070c18a817aa3a7195c34151d1822206fc07551cf822247360e080eaa3970a3415a51c9851a09b40fa824ea31b17fc8c651c78966143a1c1c4c709d60e0c32251c58ad216228e1d1b101d6024418f51c18886110460151bfa012130a8dec2a51e7546ee30e869f0fcd448689083cca37301bc27751b78226041460451b588ce0fc489083d28d6f097404e86b7204143de3d587f68d9f00dc07786cea1eb03bc01b90f50abe129c0c290f6a36711947df50b9808e42e28d8c093052e03aa8d7c29b046946b608d811f17e546ae148834c9f7f01947df51a980ba164c10d505f8362417c36f8168a34f017401a51a583d6097c81051a38af2199432251a181d2035c11b801f0105460e23c91829fb306ac7ec814ea33f070c18a829706893dfe18a8f7ea33b17c48cdc323047e0c628ccc79510121e4c3da85ef232f18ac34042b9820e02c2159c2b901aa0aca3a2cf830e89465619b82c70631464e4a885d512954646148834ea31f3c74340518d8ace161a8c5c5ff0fe1462614b834ca30f192c3eb5185821212aa8c1c37f07c146062c287b30f8145fe32687d6878f1dac22743bd877a00841e3517d8fae1a7c311517b80ae115c1bc83bea2f30af439582d2a2ef1e043fb51758c8e1eea8b9c325061945c63008694a28318048a0516f8cce13da8b6c3b122d712f427342e5857a0ca417251698fae1ed42fa51678c7e165c2ca805d06f60efa39ac7351f0640128b2c66705e9458e191831a8ed71e843b547a78f4e154a8b0c66709e1457e1d88594a2bb15dc01a515b8a7214428acc7810fd219c28abc77d09b545563288670a2a71f8433847a98f4e1ea43bd87e309b618b433851518922453e300844ca29b15dc2ba8034a29718e42cd5149811a022c2f9c5f70be509a61528268a28f04d40c951458f6a1f5a187c2bf061d450604680872281450e8048670a2831244226513f8112) (ReplayFast.packedGroup 6 0x37c068806f00da01843e48b9d174237b46fe840b1c6e3b941418fe90d461a947ea86b122263aec1ae90f51a2e3bda6fec0f901c6037c068806f00da018471a90711dc60a0c7f4835d0d461a9435890f51a2e3bc26f6c027003235d62298f3d1907148c1df4ba1990a102c64047c9989203e401c83e300de1f245d18fe90d461a947ea86b10df635ac5d08c8318fe101c6404c8383d2009c00c8c8304c610fc107857f07811f2607180d1004e00643e48c7d894e14a41df47c988a610fc07c803920d21a8c3528fd50d6235ac3e4828319063d4463e4c8380de009404f80a10316490c12c825d1bfa35d47bf8dec98fb01bc0308c8318fa345e0dc91da989303e401c806f07c600640128d4b080e102c6a490691a9a1a9435887fd182e312421f80a104b2098c7ca8d168ffb038c3fe409d84c6027293dc1b9029137f60378d171bfa046c889501b972606840379233203549e61528358a46748cc93bc55f237141c607c806f00da352c71a8eb920770a0c838501ba036101c2008ecaa0373b341fe8ee897930d8491c4bc5836e497a5e1c5ff0cfd2efe2678138976b01bc011828305160a1c73391d51c952ec6358809c97272e9c0f841a180de01ac0f88bc903422f82180c18d0601117604581ed0d190c06078809e834301ac03783e301be034401380190342133c27c84d709fa2f4c1df845d174e14ac0f2830111a111761f181a1099e009c00c806f00d6135c5e982b18a660efa0d0c06b00de49d41588b9301a200640d080af00de01ac22e845f17be0fe45e94ba780d6406a0d0c06b00de0ac45c9812d03420572158c06b00de2e9c08d82b1176206c481d9272856300fc035806f174e046c0368bbf01c2037c011817d1e46061409c86c70d963f5435991131fe22f3405d81ab062a02745da8bc304b209741588bc4a4eb01bc29184ef0a7e48fc45cc8b909fe22f2939c03f031604e2938c6cb0dbd49a601380190a5249a2874c18d21d149be222809ea4d701bc03686630b851f6e16f87daa1bf437c834524384c60282848c5730b2941ae29e873f0db13e562c982189dd707a41134edd8c7e18e427b4ecf8652474a753c72b05b13a7e321863d09ed07c60f88e9d8a6e46e2680c66f1f2a0b52679c0f905061d947df86a320d52fbe5f783f507e23a9a5f7ce9f080e3a723f7c06f00d633cc3f78bef07da2faa679c3f519e52fbe037806b0fde2fba679c3f107ee3c0a0f8c3e303e233cc9218d0107e20fac1fa926b1dba156c76a4de583da12ea680c1f119e6490c1f1806f1a023794200840724d63b2a6f2c06f07c63ba41fe926b1d9934060f88cf32486156c6804699850e1a62624c0e301a212a23e4c0f900de01b46f28c490076098c84887c89a030f8c0378ef10802101c7678d011dd5490e67981f107c601bc035924324de2f845ef83f924d62f4a937c06b07c649bc5f383e524d62f62937c06b07c60fb41f3926b17ad49b63289007231e1f7a7cccf99200d49ae013801909ca49a629583bea49314a40a3524399e6156c8dc4e0583560742701c5f71ec13406013801908b213941df4b9797ca11145cb4cf3a48621125d1c06f00da38d49248e32974338142038e02973b2e7420384091de52e76774840b1dd907c60f8806f00d62e745d08cef080e33c25d0c06f03e233cc5d0923283e3490c42281f107ea0fc46808cfb174301ac31bc55f02b907c60358ba303e20f8c9188ba083e301ac934815c83df07c40f78636a4d3157c5d0cba107da2e7a92dc75f1fce3da47eb800b1fe1490e2a4924307c6038c06884ad24b5499e2b98596a4cb18fc31c84f2a4b7124c91f80e301c201ac5f3925b24c7184c5f652618bd2179c92bc5730b35495628d8546a487495c2e4849324860fd492a525f8516415a92ed23f10a549662c9912ea48748fc92c84ff09f222f492188790c9e199c446886d231e1c8292cc49307c6496292dc4ff09f222f43319242a4b3038c068806f24b5495e24983e301c60344037925724b2102c92dc4ad1dd149661f180e301a201bc2568eeca4af0fd41fb849307c6038c06884ad1e05171639182d88b83171431c85c0a4ab48fc4298f7b9ef619ca929c06b02c548ce1f19230a13f009c00c909e9ad7164c9194c2d985a35ac0c58c3c985b06340c38c2ca4a319443404fd985be0a2c7ec4fc1864a3e5a5d6c37308652e6e0d88fc097331f845c8c72305a52e3e5c78b9b171a06245cc4b8f971e2e440c58bac971f06340c38b8ea24700540039122a49f00f403a924d873e1d44352524b8d461d641e6512da25a027a924c06f00da01ac1f68407177d1c9e8c6872705a5491e06f8d5305be3afc8268f04a483038c06f806f2481491632f924380de12f4279524189e613142a3523fa372038c06f806f0a8e197c26284f28f4b463c3d24fb18d0a3ec4404523d86aa48ee3a5880aa473038406882b6a46f01bc03692358ae6170a919c019004a086a918c0e301a212b23aec6a90ebe0fc43ae522f8cce443203bc077045148b612b922b858e0c6a914c36d07ce0f327b2cf6507c1489e24083e0a44b115c911c3790869488608e818b02d5146628c8f22a43f3e7411a521d8a1605b235bc2810d6d1b0e03281b90d85486e26383870c894866143822ca42f06dc0a452158206020a909c7d70f6a17ba908c7b50f25483e03581e302b9))) (q (q (ReplayFast.packedGroup 6 0x4aaa954c32925514b8e3fb8f6105aa1e04970c63509b94b7e2fd85f9167d4b762fd85f916914ab632892aca4bb497426e52db8c9a450a8d1c2c723454b661bf8479086d4146828880aa5af15a42fc92d59ec6161a5ccc2bd1731484e2b485f924254b4e2b992d18cc6191295ac0d501ae4ad2967d00505aa0af453f52cd81ce0d32965c7c10f6647ca964c6470c9229c2930d2610b394b1e1468256a58b00bc018825701d210f2961c0e501ce4ad2960c29703860d2a95fc10f01054a2e2ff928aa57b127c07552bb8cb20ca434141d383a603aa95cc6630b8d47fe32691fea56f11f414c92b48407080c0fa8596a56b095c019843ca543294c9508a58a27b194427d913d2535426e2e792a321362012959c4c900694ac627d84fd16494abe1d78c12a55b13ec8a152ab8ce2498e3f087230ef6498a954c69d10d942462ee9090a54f059419187bd05760c6a952cfb30f9a186a951c6570d014a863df8a54a53f0d0c17a529d8b8a1f8294dc4b30a194a6601a82cf252f1324322516f899245ba94ac63f02554a4e010821aa5230abc13e528f83ea166a946c0e100694a2e2ea883aa513084c2cd52878c8e192c52d5285837a03aa941c7bb0fc2401a8a2c5f30bee4512940c28d056d49fe3249246a4fb07ec14a8256a4ef03540698257005e05ea93ac121028d49562fb9254a4e706f40f2526983ea086a923c5f9248d498e26d925d8c6a0b5292ac5ff1241491e2b49168a48719448a1523f8bfe2e02919c4f909f6290a537c5ff0bee29ba393c5cb0e4d437e07b90dea17b06bc85e5079808e41e2621c47d23b9027607e809c974f03c45d3475d81f61d7235bc0f30d6d22c662188b0a3b3019c8ec523181ee073a8dac0fb23691fd60dc87f4a0db0a2c836468b81f61a2a80dc111203538de2fc8e36a43b047493952198082490a22ec06708b948560da921ca33317dc8cc51d78076475a86dc0f521b5474614891d0a0bf047c82f4245851209123f9c0370fe50d263238348a06707f4819443388ca10ca5d4c1c5175123460e288d0860300fc180520f85263d228e2c5f9238947be2fb8ccea10b0434842518d8b9646328edc3291f2147560e3904c8fdb01943f647e5821a1f9228cc1c50a31448e0259214a233071488c50c980a64322798c2951e61447e0748436a227190c18f430f8112022c18750f789060a6407550f58112023425884bf0a262302874c1f30469439e16382f2a13f1dbc3ea509b8fc6401a849c28f047541e626b813aa0e300bc00e821aa0670ba411c501b86c207927fac1f304713fa632085c29f2b03e403b4f7f8c860bda7bdcfbb00e93c7e0278ff49de30db41e84ee384b6424a74ec47d0c2901de89180769cf3120c73ac1c70a8d399e0f692189c9701640a34e37873247126b7c5f70c0217fc5a34b2b965618244fc4ba1974247bc6b74d6b8bae35aa70ac6650ae616f26fec5cf131937d608682b69bdb0c7c1368f749b13262c6b5c5d91381261e1cc8397130d2fbe01b8bee8a3304a428c4d5b8daa053a68bc1e90516089a63ec103223d31262bd803488670dbc22084329867169c913468983f61a225f7c0ef21352f26094851d1e452eae02483fb0b020e7a5d4c47b24a9236e46d88e904162372306c6630b79182e30580e90c192e9634188050e5e1edc17186330b451fbe147823682db40cc0b641f18c0a1612030c2bd1e65009e1f181f100c21fbc01383f507e2354c91887ef00c207c401383f500d60fc46a9812d1d3a18dc6ad402780d62eac1f683e717522e9401391b900d604b431b409d831a02725e0c6b30dfa083a5dfc197015d2eee25984d8976b1a0478f8670974f00fc8744ba3a1ee15625c9c03f02362e4a468c51b02f922f60d58ba2903f063407890e68fdf07c4030812d00da207c1fa83eb07e222f446887ef1c7a3b5490792391d0203e41418d6b1c0e440c16d924691a307c4096806b11a205725d0c18d030e30ca468d277117b497440f806107ee0fc41fa806f09de14dc7bd8844917301bc27780e301be227240fc06100d62e841f683e711a22f5c40f802787c6038c06f806f004e006427788b9077e22762918546903f01845d083e707da01ac4688bd70fde07c41f1889d103e01ac07180e1004e006429483c30bba498a40fc06b025a05740ee8529103e22f409a8878913b0f8c0308ba107ce0fb403588d117ae01b45e087ef03e20fcc09680df00de008c27e927509de14a429b909f02ba483c0ee8bbb1f3222740be81e9065641b45d948d183e22e845d3927707c6038c06884a7117314bc91f88b909f213f44684ba183e204b40358ba102b92e8e07e8fbe97430f8c035806124662f9c1f28bd924d248cc0358be7092621125cec3231f31088e01f8087023606ac18080f10d661abc369868f0eca088c0a44b93835641e418047fd83561f2608d8ff0834306e47f84061834201bc0308b9307c62fbc93b923080c32e4c0d081f107c6038c068806f004e00645e4901b00c239dc203840b1cea39e463e806f0ffa3184077843f0f921a9481e8d6b1be91f26077806f1a4e01b470a803900461ac404f80a11ad606140c58df51b12097c5da8e4b2206475416f8e6680c30f8c80d8b9303e2068401c8c49023601843fe8ba31fd21a94364845f01a2009c00c80af077e06145df40619892046c07c83e301c6) (ReplayFast.packedGroup 6 0x2cf427c8393091a0af46558df30c620b4c12f85f0963319343f88f1d0fee1e5458b8b1909f24d5a58ccf7516512c5e5508659162314e43404abb93ea4c22400c531131206149ca8800919f45645dd48018c9a0c143fb876f0f021e544008abb168a2c9c46988cf270e2db45bf932b057a0e4c32c8f391e6610c42279233036a15c42b7803f026205a60b486e10d25200632687f10f423c743fb8795100213f49588b1126a22c72400c64d0fee1e049a18a991522200455649898c9a26244f68b19162e4d145ac4b1993da1934906864d231d27b64f686090bf627fa4f6cb310bfa27b24c4c64d165a2d7c5518b1916a22d744c484310caa450c3fb92830ede0ffc9a649d19e6a471a202c531080a28ec29992a1272e4a1c4e84f7588624a6a4e8c9c9058e1fdc3dd87950fc22c8c4e88a64964727248fe930b02ca0e2c57c8f750b3527465238a3d07263e6c6558b2314c127264e4937913a14e5e5248a3f14ba4e549abc39326154a862988a4514a64a3e52c8431254110162998405251d4cae5a2938716da3c9c5bf518185fa4602947c53126b20b1c9ab93970d124e6c995801f006609341df928ea7370b1c18a82f8a72f4d7c32687f70f2a0b1c18f831902ca0c8c8fe8b3d163e4e241c984f9240612c46555357a6be2d145938b7f07264d5a9acd35f0c9a2d645af920d96ca4da45995181a32a1a2419b9358976b12cc7934b2b803e00cc1df4b238962480a202c533080a19341638531272e17248b392031645174e57c8f750b2d101629885d30716193429991810c9a10148c78b2b176a13fc58685fb16352ed629c86511769463e92184ff161a2c5c9b48b1a880b193459689fb16322d445ae898925fe10c43fb8405241946063289283200e2cac4c487df0a72463a2e9c5330ba6193429889f50cfe1eec9cb872b0fc217248c091670ae62c8a9ccc67f0e560b4c3179142964727d432692430fe213ec27e8f1d22c22c8c29b92a2a72f27d494151fd896647f29cad3950bf617f44f853959686182450645d38c9a14c44fa867f0f761cac3f091810ae64a0c2e989a493132cb42fd8b5c8ba7174c4c453938bce16528c0c59b0b2a081c2e4918105a54e463058eaca71f198c2a384e90906171a9c6c2cd06312e9632c8ba4a7172aec27c8a92a71319345ba8a0923ce2dca57cc6410aee4caa575caeb15f14e1e5b684b316bd48ce26e8b5e947728ec5218a6d09f2296a51dd387246613fc51d5387947e13f452a4aeb89fe2baa786caa309fa2a426edcf031bb6153c7865385a6e60c62012c025040a09340755383812200ac995470985160b7c38453818922124c51c4a638a72298a9bfc56d0be14df6248861aa6f717644a0483b8c8e20ea9bcc609149d4dde18d831d01264dca9bac09101260c72906c76f24194d5e9ab8b6c9b7f4dd476085511b7d4dd62a6854b1b754dce16682cf00694dc62bb82049f1319347c4536f89263c5a9b6c9f5141a46f4583536b86f210da9b4c4310a194d9e16685770c894d5e3268b45141e4d5c593536588621efa9b1c56d233a474a9b0c5f70c06281a9afd35f0bf617f44fb535f942e18245a7535d8c5a0c8c2f8850f260708fc98149f58bee27d29adc6a124a14d6633390e6a6a74d4c28753578fae10c43b6848f24194d5615d82d2a6a7059418d523da47a1a0a9a8c4311e5e4d242f7823f064618c418e81651e4d2bc657892bb15314d3e21891450fae1fc411f87b51e3a0c641919348a37746ec803534d880a112a993d2bb065248f2286c7f11f0a1f5c3da853922b614340b286310c5a17d47f2823f264d4d2e55685f3269217bc11f83230c620c740b28512a69317bc3158682a68f04d47534f5785fe3d5a9a2c4ff0bb220ea9a1c65525b50d663dd874306b148ae191922aa6830a9430f533f942228345bc820b0baa2e463288b909e5b0de421d49f58c02180c4fa4a118c0617fc5084b91a00e3cb43f0863317214cf63ca86050fed4cee29c8fe4a673082c499533794124bcc559533595660ca458253338a72476a998c20b22f14cbe1058938a65b1a2418c532b863e0c6c14b8250a653191c8a1532786460c72992c40507fe0fcc76544af895e19c2991c24b04f5273e525809b139d2df66678b7ca2c7072c62f4f979f2e05948b151798c9a45e2990c3291e754c7e6678fb523a52cbe2fd85f9165d4c7616386610c894a3e9478250a63719343dd5319999e3ed49515317841624aa98ac38509d9088e0338222a6273d8c8f940618ad2192c03089d6a51f15dc94753118c0e4ab2983c72b260d4c3e0e48562a61b17f43fb530b896632aa8a9c2bd0fb2454a2c4c5891e654c2627d92fea60f18bc169530583964aa2981c16506394c0610592d6a2bb17e42fe89ce877316742cb83b922b91eb63d68fd6a5ff194496d52fd8cca0bda901c667240532ae3258caa97332e6426152fb85b20b5431a862f09ba160433752f9a3361a0a97bc32306314bd633183db09d94bce10592f1857a0b4a923c3990bf6192c3fb8695248e1dbc3d9844f04be38da753cea70cfd27ce2fc89f2939317f42fd89c8a2f345e433f52ef858e0cdc18d52eda5da181c30289f4a5db28443048b469e53082c71b49f38bfa17ec4f9426b9e5209aa975c09b0fee1dbc22752ab89f604d495552e980aa02ba973c1cb20a94b9627d92ab8f06)) (q (ReplayFast.packedGroup 6 0x28fe4f98a3f15f2260a51fcb03146628fc55dc5c91eb9277629c864b0f762aec4019196896f1eec3f888031f0a476c4ee853113fe47f40b284b695f319243dd87f110063e143d08af0896f197c16382ff096d2bc629c85690d0e4d743404ae9847e0b1c18c832323792aee29c87bb0fe2200c7c287a10d0e47f42f88323260528463dd874324f11e962fb8a108aab1e942aa46bd8d7a1d9c2194aada3b629b67c692f094c715a42f84a4585fe19e245fc2a51e2e22fc1aa4a438f9e188a520c7d70ad2481a51fc64d13c64c0458047458e8a0b5251ec497257928e689d92110bdd289603790aa9447082c60a4a1d8a6227fa225c43108951c9e15e872693e727cc97649f18c924b5a4e4c64b1ec638da4c4d00f09e125f614e921e9197165402e82148133149c04c48c99e4219c245fc69f0e8d04c632392428133026409888ad8bc63d723d3c47b087104c60988098880b131c32242a38d921d6a098c53302620a8c524853102620a8c52281310546291c32581311f0e0a8c20284f9139228c429c87f11e3a3e148ed8b23058e287a202c2a3147104c67c382a30a6210fc4e4840514d6295452e864b0261101621f89c9080a27345298a3d1466192c246850d8f761f349a04405a51e10fc4e4850d080a2902286c4f90f4d1016218864b0a190a8e1518f87080920063d587d4880b10147ae82a28fd332a42ca47ad85d60c62202c2a30a66178c2e484050c9a27d43dd87cd0c3612442498ae909b627922e9c31f23120c6a26dc2a50c3912de18f868905ed10161518f870a664e54202864d0f5a136c3dd87f70fe2200c3ca87a10a4e4e542e98af126a212da2e9c2c70ba5136e9ca85c90f761fdc3f887cd10061e543d085270c3a136c3dcc9f126a2280a3d6c533272a101432682a3141a2d0c58382a50f5a283458382a516862be432687b9047e3cac10385968f7319343f4831c8f5b17242f1917d091e2c9233dc5c90fa1136e152897c880b0a8c7c3817502e60594048864d054614c429993950f761fdc3f888030f2a1e8420284d509b60b1c33087ad140622fc400867b16d11eb633082c70c9a12cc79389f1115a20045a0867ba40617742b990910b2e459c65483db0bb707cc2e144db8c9a1eec40184b70c9a1fdc3ca87bb100612cc7938af089ab2d449a88b2c880b1934583840515720ca49b64405960e28343269395054a197c3dd87cd0c3a172420244b795fe4aec55644b58cc2101617f867a873714c44d0438f8cb21a02173c2a5092232e2167c47b086d0a8e293809882d308fc2f840998132251c04c816914ea14cc528843114da14c44e492870a1909062b982e682d314cc04c8531250e05a44e4877e83df4ab452c416994d629244e481318fee1fc43ca8f1d0f424d4204cc533080a05a49af81ef167a19345b6853116b202640988ab3057a09042698f88848319643f88f1d16ea22d47998b730aca177c33183db0b861a243418681064614dc50e831882631fc43d08a0916ea0b1c333880116e615cc2ef83db1c2a170c27786891cf20c6204cca0916ea19341f182a3156604c425880990ae6177c33183db26ce170c09bc60d053a08d204cc3e316ea282432682a3156604c425b84b50c620af43f887a11e3a1fdc3c0876f1196231c9c48b73266a0ccc1988801199e4a8c2f882cd059e10bc29b82411952026426a8f888133232446284df026e1a340ed86bd1b96026422841318cb20af432687d70d3e1fdc3c088c9118a15fc65584db116a3ccc1cd838f026215c434687b90922176c30d42a38fae1a7c3f887a10fee1eac46488c50afe0b1c40084911746154c30f861b035e14ec07e82a30f5a176a26cc3db08510d0e15e8f8883df13644e384b30c9a4d7c3f88f1d0fee1e54511898926be1fdc3ca91fd02ca3dd44fb82c706360d0c18f868915f24d7c3f887a11002199c5a68645271e07ba511c53126be1fc43d087f70f2a2d1499584311e7205945be853703dd26267ba8b1689b314c49ac41698a6605a44d58abb0a62267a0b4c533080a136455d81688e5b15cc2cc44ed85fa4592173c3db0c1907be57c85df07b6198c2e184ed0d12444a0b4c9b9272a26244cb864d0fee1e542598f27030a0c1482f864d0fee1e54793808908621a547c187f10f421cb478e8185060a19449a582bd05ce0b4c7c4806703de01140b44a1d8c8613b24c4c2c70c9a4e543f887a11e3a1fdc3ca89b9096626242188f2702ca0c7c11f91690c56193434a87e30cde17242e94989858e19344f888011682233e1ed84ef0a6e4942400d1e70ada46723f4c32326d9136626c85310c9a27b43bfc7f11e3a194458844d98a6227b43268b2d0fee1fc43ca8f1d0f4213620b4cf390f7a3c9c0da856f023a05a226cc53126a22d72202c5330efe27242988a3b080a20043f48a511486296c5328a75096610c426c47e98efe14cc29884051002272451d9287119e1fa48df8a228fd3272494389890fd246fc50e47e989660e4c26c8bbb08621e043f48a288f4f12cc1c9848d09b22eec218877b14c61e9a4c4c9c9237e287a467c77f0a6614c420289c914764a1c80484c31441200651d8a49147e28945368a55119e29723bfc4050a66200226cc393091a1364225876d0efd233e1c98655119d200629889891002193455d935f0cfe1fc439587a116322c7c5598b751412) (ReplayFast.packedGroup 6 0x150c2b1433986720cea3b3c667148916fe33185be8d83098c5f7468981aa034c1a6463587b6109a2f6c6650b7d17ae105892e89a714b403044c3a4761a0a24cc7670ee50b9e1948fa085af200c34141ef8d424aea04cc4a1093203aa030c2d700c202640f78b79141617f41738b7b0986190c15d863d058e299c55a8f8909a614c45ad44d38c8e13f42698b21116a1b045bb44c38a620b5c030809903de2de450585fd05ce2dec3238b5b09fa194459087bb0fae1fc440187b51f0a4d8c5bb83db0a4e2d9c27784b30a6e18d47f242d780c202640f78b79141617f4173813116f507be03082e7013207bc5c082d709f614c45b042d7813201840f782e71702191c3d2924283df14c404c82d70f4a0b1c15d81ef0c8e018429384c309f61dfc5a944c389861a2429c84b30ca2191c338913d0fc21f7c7d987d91e3a17b451f42d78a620b5c8c0852703de191c03080990bd613ec5a989fd0a7217f49ad45eb8c8e130c3c885fd22ba27f42f589d88f2314e4328868909662772344ca5726862a92261ca050bfa2abc9a18a5e85af07bc030809905ae0b1c29385310c8e130c2fe915d13fa276450284fb0bd712cc89e85eb108d0b5e29881ef00c2026429382d70d1217f44fe8a0509f612cc328853913b91a263338647026213ec4fe8b53261a194429c87951fca28a4191868885af130c2fe89fd13b2281427d84b30a720b5a261c6470f7604c440184fb154a2bec9998b5285af272c26141ef80c20b9c04c8a1314e219342fe82d70a4e2dbc9b4852f169101863dc806114d60b9c5bf8099267d018629888c70f7a0b5c3dc81ef058e149c2fc879113f6275c5018655096601823c8c5f90f224cc455148c78f7225223dec7bd05ad1ee629889cd03de0b1c16b88c709f629643dc8aa9266227fa463c2d701321e9446347cb89f625123d9c52f13dd07be29881ee8e33198c32285798af2312231ac32326a507be0f789b90e3218d40f789a112661e462fc864904161a547c187b30f951c6631a82d70bf24bfa31ac94903df1c643c881ef133e13ec4e68539143a1944324860704163f9434a87f706463e0c3ca831b05a6059431a850e93bb19c44e5c7e10fbe1e3c78e8f970a1d07be38c8649133e13ec4e58607139a14c40f749cb8a62272a4e6c5f915f21e424cfc7190c924a2a3dec6490bf2490a3c8c5310e32149c3de8791139a13ec4cf49cd8c0e231e32492428f7b19244e6931114a51e4650389f90bf24c2238cc53105ad1a2634482fa8b130174858450d869a0a7c14d85c085af0b5c173809916f62d8c5c08a130bfa149c4ee8b6e85af0b9c16b8a5b0a4e14cc28642d785ce2ae452d86490e320b5c4e98a170ad21e4416389df0a4e282425987bd0b111e461738a170a4e28242598539118e05948fe87910f261e543da880926c628543de89df066e0bf43328a728f7b0af432c87bc918f4bbc18d89df06460af432c91f51f210b5e52d82d7058e0aec1738ab90c92288c1738ab90c9229d451585690cb2149c53284b30f7a16263c887c1100a2bc216bc71914b60b9c55c86490a4e0b5c5ba85390f761fc44018f8523fa0594977831b158a0c8c7c842d785ce2ae416b9195047e272216bc56905ce2ae432488c7041619fc3f887d70e563e143d189c9047e28a455982bd0cb2162416b49c98c922902463c2e7157228ac5328539118e05948fe879510120e3a463c5390ad20c7c11f8a988e33296c1738ab90a4e1c6450b89dd14111c6629382e714b62ae4324867f0e561c641638a4f13ba292238cc2e7138e0b9c55c8a5b0a4e272438c89dd16791c661738a5b1572149c32487f10f421eec401936327061f5c3d18f850cfe1c64574816502e247f453288c7160a29245b9820b260247142e4838b072e2c7c579823f06320d0451e8aff87b61082579c20b1e252ba61738ab915d1272632493691392082c5324ae98ad219240b4c7f10f4205a418f4ab98c0e17e450b469b8a721a6c8fe4a99871e3ed42f84a5b85ce2d943dc8b5f14b62be45ac4a5b85ce296c0ba8a0104162d943dc86490fe245e43d08aab058e0c7c11f8a6294bb404c24a4a558c821832527ca7525e62b12524c6070c9229947b09336941b4b2c53148478caa454a3e5d1c509ae0b623dcc6070bf227fa286cb7f16da283c2868b4489ab211c3e542e785ce02644da8f8705ce13545838a0d14d6082c30386490fae45e438b8ab915d23c4a26ac5330a4e0b9c29885f90c921fc478e8f850f421ee432485f90fae1e8c3f887a11f0a3c7452482c709aa2bcc52e8f29166913562fc84d4949317e432487d70d2a1e8c7c18a4f149238dc286820b14b9292652492f31531293e5278a5495e717e4324934f132d29ce163932d21cd293e4fd92f315450b9e7c382e6926317847ae44b794c63ed434342e78132149c29989f3096e24c41738a4f26ca26fa527c539168e292c32687bb0fe2200c7c287a123b62a6c1638a29047e28fe8cb85f085cf27cc5028b3714be1934173493196162bcc58093690c9a28d2286c431248d12de32480990a6627cc2938a3f0a1a14e457c84b70c9219fc3f887190e563e14498820b1e2608fc9aa8a298a720c6418f832302ca3f94316850e926314e43dd88032546476c1528a4f092245f42e48a731eae28a2286c0990a4e14cc51f89f31262192428684911329)))) (q (q (q (ReplayFast.packedGroup 6 0x4a2e01a817926ed4a261dd9288a50f09ec92dc107015d49362fb932889870c942618a3ca48f0b0c09782d4a487191c2e787d08ce30c943388a3ca47704d446f52338732250a918c3d909e5486608d814ca423119c1e9520d84920c623f5c6550fd64bc286bc05d21ae0f0a903d339136947f631982d2a3f703dc03a51f58da604d43798f34a3e71d643c24b918bfe2e428f3c74f074147160f49012a37f1e2c37b519d8a9212aa8b4c7590e9d109e213842922d2465e22d9130a25b03d45be84432259463e0db87c8a313159c6b2518581f62cb28c0c5f9262535ae6b58990a2d30424081842896cf011c5b351678cca0bea8aec659065e1ffa8acce291a620b7c74a5153886210ec769514384960c7a861c01f218544f602980b495e32bc401a4b1789062c5a543c1c5150d357e0d881b51abd44de16082d49cf7119c73d513383e644ba893c4bd15a94486290852d02f902c602580b0a22712f48b0456b89063fda1c8c263002a002438186b10df603cc10785ff0ad60e446b250fd8b9643be32b8f7c9633024c14c8b1884570a2c1154d85811602246c250db86c241d286ac03d06de111492690b181de01d271dc29904ad18962fb86250f6a17bc9a486270d41189640387d70c4a1a0a62fd23b18bd35a632587ba99833c0471d85a11dcd30ee2d08d06985730ac0c58187187530ae615818d1ad132f665e8c04997700840414cb3981632cc0c48cc0995b32b40c48cba997b32f40c48cae921b0f9c26b890ca15726f44e085cb1389420e4e0932f12a126f62ea85cf1379235646a886b041621f25e0c04104c62f04079471f8dea1c7a833c02d078141060fc912ea0270a0c114500f83f616a411b50098a1205f2801c9f51bd13f6637a81d09f6b1aa43c485009f43034c07384a89f3711c49b54f97803a3e5a612c08b011230927cbc03107813e560d5906702913e360f482289eeb0624020809e9ec71d5c35c4f57809e165410d4f3581fe4352799c5730bba165a795c1fb052a08d2794c415010512ee89b83cf001e005425d4f2187da43ba340c379059d14ee29d86809e2f0a7411d4f1380ba420c10e4685a3ea1a12786c47b08693926321863d09e11e6e29e816b0dba1e6a19fc1d5067e0d9a723c1bb06621c6a71bc4c909e537ce8e9870f231937ae17e81db06cd37a632392828e370404234871a9b974a942f74cf380ba29c2667c455230932e61418f9498ab17dc300899a969f4b745c08605169d1a4e1b780490d2531260cc817c9047024c04782771045309e2208baa982b06e43e44be388de48a25c5c46724512dfe36886c902752df6235837307992dde200844521f92dce2a681af24612da60578021086d2d9e1b683e709ae0e725b2c301224e1fb2338c6710e8522e607c8074906f1aa403a47a98c022f8a399cf8d200919c639990028aa704d443644af917212ba26fcf6303e112be4228b65004e12bc8dc85370c9e01bc035815d025a20f427d87a90ce2154c3f084850ef6137c1c58423106d12be8dc81c90a6e193c41e84fb095d2d9632f885296bf01b4320863905ed2d762dc8a14813b00fc04e475d88ce1d72531c5f914c52d6e2fc91f281e703cc90c4b518c9a4b225a3c0671fb12d06032925a966b135c1d04b2d87fa00f403a4b298e0e1aa4834800704512c963ae83f11ed2052c009800522412c8e0448b9a9643013c7c94b1f855e0ab40754b1d826a401258dc05b077d2c660898ff8962f0a4c8e747458e8a28f2588d2b1163613fc5ae4b0b8bee18045a74b0784fa09ec156825695fb14e47c84afb84da0d6c18e4af9814a4a42579c4f3148a13c2578ca0114352bbe321916495db18ec31e812a8163040c0584aeb8aea0eb42ca4ae98b3a165c2ba83be95b7036c9464ad58cce13ca569c6410c720bd22dbc5b70c892b3e25984dc9593071c1a54a2d8cca170a4f7ca2d13dd2ace2bb82110b2d080e101825682e700d40b9937695530b1c4fc44058cce1012552c13d02552a8e10a81f313f12a4e15f830a952308fc86e4a8f8cc64a5a546c09101260c7a43bce4710ee37a2458c8b11c9231541318dea94e302545384a87838e0c6a185c32506152a0e50084c523f5093e146824e94eb010c86d48cb8c8207dc4654a73805e44ca538c3790069288e5118ad509fa2b6a511c4fb144529b67f8800b0ec929ae14b8256870b0e1421a4a2d9e1a13fc516469d8d3a0b4a52dc64d250d296692091b8949f27e48b28a49853608da522c47f07c128fe0b7812a85cb19641724a3d864a0d5a516ca8f152213ec5494a078cca280432249d793ae281a515c1ab1f7d25a64b4904112a928a615f91e4944713fc5694a1d838e13ba50dc667252d28061648a1a8f7301b407087b893d727ac50784f91401286e1658034894f11d4253496986520cbc4b44a17804e20da50ac29d046d232632888c89417019c6794a07959e0cbc54649ff864a1a1480c830c93fb32a44fdc66709920b2c32249f98cce0bda4f7d38b1555277e4ef8aef15fa13e458449df95d613f427d8aec93bb07742b14309864a0c224eccac9065e2a1a4ebc329064a2a0a4e6c72f1009076609181250c89074e0ec81d29397131c1c4499f85fe0bca463cc27200d22d653692ba908f0c948e947bd971645f23dcc0df06960bc23c8c32512791dfe300917c8ee7286c1978a2c8677) (ReplayFast.packedGroup 6 0x3ebc07c8bf706eb2fec5fe82dd84da16d20fec1b317f20dd407b8bf5037a06fc5f88bf318020b7c0fe906d0dae3da40038fb70d520b742cf822a86eb0dd40d98bf9034e2d7460285a107ee12ec1458c0103fe2e0e7dd807a96bb2d74603808d06ea302c362c1b317f21b14606840b00f61a8c3538fd523b207fc600492983662fe403381a71f5a02245f981c312512d761bf80e723b9100e8f1825686eb039c06980bf0d8a30342368c0706ea0f8c2018c0308a612a21bac0bf06ea25ae351807a8d8b06cc5fc81a7038e1b12494d05718011cf616f8c0086eb3f5405f81b317f2069c1ba86c59802497c5f84375837e070c5fa8bf1235a052a19dc0fd01f20cd65fa934f171907fe0d381c303fe2fc2183c0f920790b76834807901f6100c1fb8c0918063d1460241fd837a07f2130c1c303fb4e245f841b398222d740d990c703e607ec5fd81fd01a62fd40de81bf17e60c846008bff060e436c5fd8bf717fa09dc12d892883ff46b47f841b381ce06cc19d8b5d182106ce9a7815f17e207fc16d8bf526161b4436b86dd0e7a13bc0ff82e905d60b6c9a78bf501ca07148d681b303f648b20d9c1c517e630045fd8321060e0cd40d981cb0a8625ba0ffc1a701ce034c0728b83047608d479590e90b3e007c0f381ff03fa0cec5fd8bf7010630141f18bf12736071c0e28c0117e646b419083071fe2254c36886d910721514362876312d625b412283d1096609841ba82dca737039411a80e7067613ba9cbc2b517f92d7607282370b52303c5ae8c05046a0b6c2cf81a718160fcc5f8814f0db23da43b186a907a23bc41e980091806119c03c8c091e862e329c7cef118054e2e36c876307a54e267e78bf2a70f06dc9ae53838902183a9bcc4670eea3f9c914534586e60f3a79fc41519763cfa385c70b0ec63bc295ac4151811438630c8c08a1a343840a74011836e019416f800d1fae0544382801104590036005800d21a1472613b825b1259440e2d48c0f01ae034c06a80cf22062e34087936922534d4c604510383d6081c2dc8c050b52303c2cf80ed01ae00ec1fb807522521a9460391030df62ff412d820f253a18641bc8c0908a610da8dad0f91809440e08a8c090076167c87c91b5180943e62dc8c109f733ee403a50399f7640e235dc1b917e1146614d802f024e14643228a1b0cc608f228cc02f053616c49a2823c85df0c5428c806f038e11fc8d880ed052e1aec5fe810d23922e345fb82ef17f2440c16d90f917fd0bbe79591ed0cca0bbc2d98644a4ef2ffc7e98bf68dab043c604810d17fa105c95646bb862a11fc0e391b10d76301c28d92b48d7711fc0e391b11816019418a86bb030a49da00ac013002a3fc436a82288ec31d7c3b08f691f6e3fc4008822894db1dd43b886d314d94db620b85ad23420f829b5c01b012a033c06e8c07181e020c20f8c09082e369c602536980d60434075417b830a05ea9aec08b05123f5a832c283050e2ff48328bfaa6b73ee403d51a786fa469a956c619181d369e9a680ff00d21194046806b26b62ff480792ad1fae06b40d781a9180230345f980911b4d4d6e07f8465222a47046058f21255a1dd2807c27f05020a0c5fd8bf9201e30429acc3cf0b42303a9abc1fb03e609ea842c35b17fd0cee01581f317ee4d5c0fd801f0106105c60781ff0822166494e935920c2300c024841517f6079c8428259041e1be4386833b037e06f4600824517e50cee6048c0b17ea154419d89b4a10b07cc0fd801f17ee4d5c0418417181e07fc2088599253a42149accbfb17ee2ff413b825b12694d5e0fd82070216043c0868bfd04ee07ec5fd825b181630245fa8551265a158c499535586c22ffa9a9c61917f94d4607d8074a69f05645ff534d87da302a9a5c1b717e14d161758bfea68310449504de5811637927cdc4531f354cfe23a8ff6a673146c7b9533783562fc299acbf5022e06b47ad8c00a0af415c5f8533386a63002998cfe707a54cbe1fa8c0a9b4f304488b8f5a97b3103c6194acd959a2f641f88ed4959b0f941f58be6951715442a58da694ff29fc545832f159929fe194832514fd4cb627484eb1f392b2e544832f15954cae07b81cca62f14cc0564cf7a62e33dc2228c08a62f111c2208c06a62700841f053118236054295ec08b25794c360cf9302a61706ac0a75309a55626d2812c0ef20494c0e0298146a603016c0a352ff89f626d2979d1ed23d609ea976c45525b14b867df8b4125bb004c1e652d7863e070c18c41d783ae158a0bfc1c50a2a05fa53ec325065229f2968c12702f54b2e49f931712fd4a86028808295f70fec7744abb803e00cc1e1484b826a4b847c44839897a4b42417c40d0b29037655d884b1072172441780dd01b62bec1ed86111c292bee06d802b046a0f6c06e80db2541204e04882fd15f6204a41cc8390bb22aea2acc4910ab132ce2fb86eb826a3e220c7c7f70dd6063a417c82f15752e865d08cb2a59319443ff4c5f98be476a95ec28902a1484e3249212a37b180c8de4745857e1d12390c2bd05aa1c84958cf1d25750d660e58358a55b3f9c5be4cbd8b9212d2616cc2d19794a967ae8856a54318442e04abb9576215a7f4c63d1fd14a765fb8581180543ce049809121e54a6e0c481cea52f131428f5291a53a401a947c03300620b42946c13f02c14a2e945824b2709)) (q (ReplayFast.packedGroup 6 0x16ac6074611982216e411b45bb8816302a2dbc0230052069c076822501d611dc60445b58636095a22ec5b30b761912063cc11018e09fc08c802f08ba11dc240848308fa30246028c0d180e16d411e82db269a2fc493d8f6b16f916d622e8481180a11f460383730906303423b8c09018e032c08c8031003a008c014859f0b52303c1f783cf0eb61b742da830526e6485416e812917e516d622e859f08fa301c2418c0d0902301413f8119005e069c12b8bfb051230041a782db0fea2fc222ec0c704fe008c014802f034e03ac22e825717f60a246008237220649da22ec02904fe008c0638031003a00bc9b984c9046e0b762d885b6818f09fc608861117f20a1c5fd827f005e095c608847d180e120460283730906303401182dd18120a1c5fd828317fa0a2c60080cb018e030c08c8031003a00a41829373062a2fcc28592150dbe1b8c7f387690866300c6f68bf703d21a3c01d8b8d222a4d349ac42dd9822069c23b9064836706dc16e9039044a06cc03a42dd836e0024002803b02922fdc36c91eb0ec6167c3e991b4848b4d2c600417b8d4a442c209841918023014601828b06da0b745fd81ed08ba046417782dd17f6442c60086a90dea1a8c38681a7220216d47a4835104b22fd48108245035a0c145f9817b03990b7614682dc8d8b1cfc3b18c0309762e2c60244bb87c6154411286c5181a11a40d78495087e12ec27a46c5a55a30441f1855103920894242848100de0a8420b85a721fe2e3408b8c03165a1aa435686f50ef216bc04a93351eb64ccc0e845af844a12146038cf708ca125228fc481034e0a4c9b4801b01ba1f9460744bb8a1214f21fdd34f17ea04540d3806b26d60ee6608838185263fe219ac59f07a50986605810f08ea01f4602934f17ea01ac0d38261181e03741f980eb066a2ff407e8c11267e0a7414c8c0117f22fec0d683530b421a6438386f5220a074219ac06b08ea043c0d38c0f01ba03ac602906105262fe461d85c1131909860878475269e2fd403581a704c22ff49b580eb05df0a4c60842619e863f74087847500fa301403581a718060f9c1308c07012a03ac1508bf718220a648e48bfa85af2d041e6426180fa301460183e7201e4d3c5fa80fd011a11ac5f881ab25c101f603e802104c2303c7a9826d80421f945fe900f269e2fd407e837f180e02341bb8c031812118467b8465181615441fc8495114a1dc499b876484c301f41bf8c0706ee300c1b58261181233dc2328c0907f608949a78bf51816154424a87750ea62eac5fb902926a5098603e810f197501f6522807d04a343e45fc407d948a01f460781fd8b4e304203ec07d03fa302423f934f17ea069c06e825104fe0a0c9b48bfc84a329142cf8bf1035607fc60082251bca2c8c5fd82ef17e501f60fe8c09269e2fd45f881ab09d229142cf806b034e032c2328c11180e16bc04a81ff18023d6c14f90d105b60d3c03e937283ff0b7c6ad822a83fb4d3c5fa847f17e206ac522859f00d6069c0878c1118664cfc6078c0101ba0b7c075814f05321b5c5fd8fb71ccd069e0ff8b8d034e0f8c0fe8c0901a6302c95083f9180507fe0d381fd181206ce2038c0a834f302c0d98bf903fa30240d38469181a071c6008bf105be07045fa81c5235a08942a8826d1f29069e0fe8c09044a069c1288bf503fe30040e181c717e246b4606854f18163fc436c87790f16125428285010c0235a432882d683ff07f4604822503fe09845f8426d81a603941a88353056e2ff2130c1b317f207f4604822500230a2c008425183fa302411281b317f2069c0de81bf17e22fcc8d68c0101120a2c829422581f603fc19a41ff8b3e07fc60281fd181208945c6934f17ea098420b8411181e300c605855118220ee412881ff180a0dfc621425183fa30240d98bf900ce069c0728c0719ee0dbc24a87750ee21d4c3b28c27050e0a0c5fb8bfb17fa07d4136825084c34d3c5fa81ff180a07f460481b317f2039c1f0918306ee0e046038461011a47045f88b471802070c0e38bf30a3e30342858b0e844b12ec0d98bf9051608946008b8304c112ee2cf81ff180a039c60584bb180643fc60786c5000624a225dc03d12510ee6045808d17f63a74603437587ca43b20ffcbf1181607f4604846703662fe40ff8bf5269e06f40df8b8d17e6300407d87f883ff07f460483ed08ce06cc5fc8067034e03fc2a881ff0db21b4c3b187790f160f341e984950a0a003c3008fd70506490a0fec1fd171a4d3c5fa83750db22fc40ffc1b317f24c2c0ff873c86eb1d8c1dc8375181e07f45c681b317f20f8c20a841b180a300c2d08ef0877307f45c680d30106008400e907f06ea303c7a1929d1806037c06c8fa10772262c1ff8c0a86eb07f45c6841f01ce034c256852b1f4107f625d8c01037e070c5fa8bf1235a07f47b4814a83fb07f460784bb1802071c6068bf1038646b40df8bf501ee345c5058c0516ba2fcc04481b317f2019c0d386a9207a2fdc1ba907c96bb11b46088b5d180d0dd60d98bf901ca0a1c1418374941712ec60081c317e602240df8bf501ee071c6068bf1235a06cc5fc81a701ca11bc0d08a0b17363da45fe82870d522fec81e82dd17ed345e1f18419180600f47bd81a0897712ec5f84b5d86fe30ca25dc1b317f20b7c0d3814f0dae3edc0d98bf905be069c072925f1a2e) (ReplayFast.packedGroup 6 0x30249a78bf5044a302c16bc46703560fb416b800f25c10b5e1f682d689774d3c5fa936b18221064604934f17ea069c28f83b9180a369c60344198b920fee0938c10877311f4149936885af06ac16b4381980a2fe41418069044a118c608847d0906301c606808d06e64d347e481af17ea4d3c5c68b7d0ec61ab403d4281982211f46038483181a4d341b9808d00d2089423181fb17f60a0435d8fc8836706cc14ac481182106ce0d981a70f1909860d390610367424c08a8c0917fe0b6c1758bf103663002128c33b213105ee5f881b720ad049e607812717fa09440bd815c84a33d4c20f802118660984277423d853a16a43c6417b98160cec23b817b04a22fec351823d17f20a747de4251a69e2e3423b807b08020fd46018c050b4e43fa11ecfcb0d323ebc2cf8bf105be08b685b8c0082f74d3c5c681a7163201bc0138c0500f63f845be8c071d3a167c7cd938e82f30ddc5ec4127981e11dc08a911d017616a45fc83fb171a167c1f18419180600f45ff920f22162fd460080f723f60a2c351817b1f963e345fb40bb895214ac256401597e2037419d8bfd044a30240d3823d0fba30141fb80bf017602f40938c0d20ee01b45fc85a1002a1d841e7412797e2037419d8bfd044a30240d3823d0fba30141fb80bf02f2049c1e9806d0b422fe20bcc3f70ebe1d8c7b486ad0342001403c4127834e03b41128c0901ba0cec1dc8bfc818f1d645be4099822a0e02003c0070056006c016809501ba301c607846b180a169c2098f64800f069c014802300622fc40038c05045a2fcc063846308de11ac2338c11181a301c604851b086a3d045d48bf50132127414e8293053e2fe45fe8c0104c21f6c5c640c7845a2fcc5f880c70232008c01481a7097630341288c1102f2120c0758127181246dc8438bf5117a2ff2093c127052a2fd2093c007180a049c5fc934d0052008c60884bb181a2c5c5fe934f171a32e42cf8bf1018e019412885b702f21afc0db90e518010a561288c1102f212ec60685b717e2031c08c8a2a84a308f4608812717f22fc40638119053e0a646008bfb036e0b7c837423d86760bbc5fe4127824e0a545fd808b018e0a3c5fe833b17e20a6c60081b704a1049e25d8c0d045a2fcc094812717e2031c08c802f0b6e304416e8179047a0b6c0a881b70a3230022dbc0230052069c076822501d611d460444bb982212ec5fe8bf10372031c08c82930b6e3efc0bcc22d17e600c4017808b011a2fec0bc8c0689770cec1168bf3006200bc60884bb011602345fd8c07053205e623e825702f210f225dcbf1018e06e4128c1191f7d08b60b28aed000e38da03ed04b180d001e03e8b8d045a167c00382db17e2031c01884bb17f20b7c6008bff04a202ec0dc81ab036230345fa8bf308fe0d740938129233e2fec0f682291f961a8c03d83e30b5616ea128cbf1000e12ec5fc8bff05be3004128822d0b3e0b6c06381a70c221a3c5fe835b06991a3e5f8807d171a08b42cf80c702320cec8518b288c230a4414b8bfd17f60cec6f244bba1f208b203ec22d07b600c400e807d0106035c7b684c909e1094612884bb18010946116800717e20b7c12844bb89762e3423180230052069c30880eb053e3042308c6d5021e01f46048469181912ee25d80bf019208b42cf8bf1018e046403d8ff11ed22ca45fc85ad0b7716ec60744bb81922fc408c9042845b2fc408c8031045a0f8425d8c09082a2e3430880c9017e3fc47dd86e28c2300c411683e10976302420a8b8d081a300c01e83e317e204643088c0d03724332308c4bb181208b40038bf1004600a40d3861117fa43c408a8c0120c20b7c5fc4611806208b41f084bb181210545c68bf1004600a419d8611035606dc5fa8c01236e3d6c60844bb97e21a3c60684bb036e30042d7d0e5182112ee018822d09762e3411283e107c62fc408c90b4897700c41168c0b07c20f8c5f88119269e10445fa8c03035615447f88c110db2147c3bc873f17fa12ec2d7468f844a1214018822d07c213245f880c7023214dc0dc84690c222e349a7841717ea303c60584f10ac63efc2a6865f109e173c4694611806208b41f083e317e2031c08c8ff11f7e3da40018836845b2fc4063811908c611fc23c8473181a301c60481b9011a08947df400797e2031c08c800708c611fc23c8473181a301c60481b9011a08940a84007803a1a3c0038c09045a4afc5c6422d845a2ff419d80310d1e0f842cf80c718161b7c7b486a916522fe42d690c1181d08b60038c09004600a40d381150771001e018868f07c2167c06382250d8a3034605807d171a1cf436f840717fa1b5c7b486111f6e1aa45fc8075000e08b239ecc0b0dbe3da420386a90e791b1611280310d1e0f842cf84c917e2031c08c81b908d20544044800d17e62fe4093845c8d1f0f8c36f8f690d521b145c6868f17f218445fe873d867601ea371c413081a303c7ef8c028c2300bc14786108d1f1b145c686df1ed21aa436b8fb707c6031c39e86e317fa02fc34746c58dbe1b643bc83e3269e10542088bf51812300c60585510b5e1b145fe851f18211b8e1f180c70dc601d239ec8b90dc7001c11346df97e204640a6468f85de2fc406381190062008c01481a701d61f749b480ed022230245c68bf5035605240a88f690112000c3548bf300ea049c09483e30812))) (q (q (ReplayFast.packedGroup 6 0x11822dbc2fd23f116be28087850f0e1d6437983cd019202fc0e7455588de15341e691f30a01153e2008b731fe647ea28fc0cf01b2079228cc12102f911b66e98d9703123222231c121037a05f21fdc10507ef014c05743cf8a7215521c0c6011bd10cee2fc89c885e7193479d42efa32a0cdc8f682fa85c30b1c94f41f1873207c214ac4c707ba13ca143c059009e0582140c2e90462286c8d3426d88e2115421c426b812a11ec8e640998132319c622825b18b5098656683fd17c1094621891990a2109162ff85cb0ace186c3e78584802b01b400a423d8c124baa116c609013609aa115c5f726fd08a631c915e844b1cac301867e83db192c4e841b38c8218e417941a7895e29620bdc4571e59049e0908c4881330264726825f1bf50266131825d1bdd01f623085251ee5001e0039117182101de06a823480c70b7c113401583e6469a003c077180a001c00a847f0d76303200ac099181201dc602806f03da2e3400a807d17f20cec0d38063180246c45fd81270b3e1a647e586a3217e302a093c0631802001c5f881b90b5e3032031d34b000f001c5fd809300ee301403781a700c603ac14c8c1080c701dc14a8c04800f0264604800700ee301400a807d17f20a0c0f68b8d0676018c0458de51fae167c353918518060ddc09392271821049e0f68b8d002a0f8c1284099800e01dc602806f002a01f45fc828303da2e3419d8063034e11cc608812701ba03ac14c8bfb011602647eb8de50d4e167c8928f45180502666088077180a01bc23981a7024e0374075829f0489001e04c80071811026604c8c0d002a01f45fc8283067607b45c6817b180201dc602806f08ca304460380951eb5001e6088099181a005403e8bf905060cec0f68b8d02f6300403b8c0500de001c7ad4099802a01f45fc8283067607b45c6817b180201dc602806f034e11a42368c091822301c14f8fda80ef01dc06481b280ef01f45fc80991812089400a828303da2e3419d932f00ed08962d083fa8367026460483c9002a01f45fc828303da2e3419d8bf10366167c60881270b9203741fb83cf08de30341128c011eb64994935422585be08ac3838fcb1ed21a8c90b8005117106ce60880991812005403e8bf9050607b45c6833b024e16841fb82e1180e3a745fd935b0d3102661e4801500fa2fe414181ed171a0cec0d3838107e2119c60880770b3e02645fd8093053203ac5f88225101a06ca112c1b7044a300204cc07d17f207b45c680150506119c19d83f100ee167c60883c90702026411642258372439460641fd8a2a05f20d9c0630d7d026603e8bf90116119c0f68b8d07e20054141833b00c64d2c35f407d80fa0a74608407d80fa302403683fb034e03740758477182101f600a82a100fa4d4c607407d8a3201f46028015034e08dc140878c80fb30442d681a709021e3200ac1ed171a2ff400a8c0f00fa02645fc828f0b5a06ca04ccbfd00fa01bc0d38099052a411a04cc229181208945fe807d00de026400a8c0f034e2fec04582870d323edc17781fd01d6118c23f8c0d0d862fc20fec1fd10a108a61368bfc80fb00541fd807d180a02640d38c090b6e301c11e8bfb012641845fc85bb17e207b45c682290d160a2c2a74229835606dc114423d980a02646048261047a2fe428f8bf0847b01f400a8c0f034e08f460845b7980a302423381ed171a0fc4112807d0132018c2db85bb17f60adc1488c01048a4cc49ae45bb834e48e482345b780fa069c04a906117f2301404c8c1117e2147c8248bfa8a3f119c0f68b8d044a018c5ff835b1802091416f935d0e0a399a03ecc0501d20adc2318099002a07b45c6851f17f24d545fa80f71822120c23e807d181a301c7f3808d23b2153e8428c0080fb07b45c6812708fa01f4604451fa0ba005460792f30a3316a4608426d802a0fea114c2291801098683a8c10818f1bfc35540998b3e182c608401583da2e3406e80150b3e02645fc826123d609b45fb803b0a3230141fb8c1100ea11f435180c7180d146614781ed03662e3204cc01501ba069c2d08c11180a0a4c512401597fe026400a80e1205900560f68b8d00da2fe400a8c01051605ea04cc099182110267ce8236879f0fdc03b426d83da00545c6409981ba07b45c681a701320a4c60480eb08fa301c2408c0520961d8c3568409044a07b403d8b8c84530d7c5fa41ed8452167c28c81ed079e2ff20f6c5190452167c0f68c05182209b460780dd00d6069c28f8c0908ee3d0c0758c03053a0a641f4836d17f22fec85d86988a3f09b4956422984da303c11481ed180a09b4607851f17f2168460880dd00d6069c1e78bfd0c32302423b8f4301d6300c14c83e917f61c2c34c43cf83da3014608826d181e03749a78bf500d6069c04c829307720adc60480eb180e0d44112846707de120c1b98c0d079e06bc2a78fd90ebd147e608826d181e037403581a7053a285428c80eb08ee30249ab8619272d14661368c0f04530434087912883db09b46078c110a3e2ff40f6810f21c107b6608851f17fa12041368c0f01ba4d3c5fa806b034e03ac13f829d05320a7c5fc8bfb180207b428c859f04521c1438e8ee317ee186495a907e8a33304428f8bfd04da303c20c90e08977020c8d093128833043c79f426d8832304425d8c05082e09b461944bb89762ff48078bf10832) (ReplayFast.packedGroup 6 0x2f667a84670179028e20880cb02a20724042814901460bb6844815e81470f8c7a18411019605440a491e10b3e0b6c07f81ab03920214027806b02be3f4c681811b0fda1b643b180a30513484472a8ebb1dca119495e41499e861044065815105b603fc0d581c9010a013c035827f053a0a6c1478d030146052408d8eff1de63974762846b257905460f9823504fe0a74787814985ae3be2065cf4303e6032c11a829d1e15032e7a183e308223bb40428cfd0ffa1b643b18b7d1df60724027806b014707cc53882cb0436057c2c883af05da19142668f2c810b3d0c04281571d5102160428121023236dc69881ab1dd20b6c20883e303e6013c0a486d30de6028c7798d950aa23cd43f28185190a040c1fb83af0435028e08c81ab05b6052436c876301fe04840f98467066a47b46c287dc810b01ac0f98cf31a623ba416d8db708223d0c1f1804f1dc6036c8f0859f010a3bb477d846b0179021605180850122055c6988ee905b636dc20880ff02a23a82051c0db23c2167c06c808f012602446988ee905b636dc2088f4307c6032c05e8eed0146096478f40bd87a61d7c7b4930a814702f472a8c851dca3654144844303123aec35a80a282a306ac23382d702a2047c6cf4f17824a480c10d4d3182ae34c2774c41103e601ac7fa8f19108136de0a981571b6d3b8e654821a9ccf399c7654d0399ce340c67e8cf519b60a1416b4ecb809e4202733ce150822304a726c1251c9537ee72593010b3537be22f913085570d4c1554de58c9a4d1a6e9c06d006a08dc11a84cd24050b7623e8a152446133416e4da788fa10da6adc4cd025512ee20b936d0b5a00cc25d80d5046d018e0db82df1ab6018a6c4c09321ed35060e1831325a12f665ec8f5893cf13f427d89e69a2f345c6ec854b1bb501de03b80829a2f15346ed4cf79ed642b2496c92d05a9333e4af896709f6256a50dca1b20c62df265dd05123a5284e65d8b490c12284a65dc6070c0a27da55ccab9142617f45c04cb988fa488a633c6010fe121d6165812a8cb70af432d85ff10e9316e32490a8989319248c04c458bba3d72621c15d010604340878e80987719546804bf182be2fc401784c9024621045274c2786ee2912612c10b20fd304600d9066981f177c9334c0d8bee269a605c30302bd30267ea87fc980f1d2c30b8354980b0d5c3a0d2b10e81300e2fb8d68910701ac0b04027804e317c4414c018a8645825ffc951026a26a25fec3572022401a5e9cbd30b292fee2fb920a912b22645fd85f711292fee06e8de897f317546c44bf7806200840a34bf58c824a525f9c5c924d9240e33389028e3f0064011806b0e3d2fc60af8163009a051a5f0c6011f112f7e3288d0097b329149324bd786ee449a5e9d14d042616723f4cab30fd120be209882e95eb18042fb8af4977f2efc3794a198cd20c0a1c2c4f5070a13ca481c4f315de0a6c3e948fb943223ec09a8a7891fb23f4481471f828e0582155c1ad01fa0aac38f81d0977f1b4c85648fd864a23f25d6cf79260123f619788fc97570f8c03a4b9b86520c9450c4b8d93421bac4734b83898a13c25b0d0c51ff907fe0db81fe96bb197c5adc4c50a7e13c2204c64108112cc6325864d12892cb62fb8b3094cf190416587e88987072c2614a3594ce23dc0e58a3495db17fc2fb8aec8bf348fc2fc89c0965317dc4a74b25a26209da590c63d09e51cce3998fc0947b061c51e4b199e8a4992587c4af24812bb6490894f16f22e049558b60959b18f4321840295470cbc7c84a99827e051401a47e583521f9226dc60309b50bbe16582ee8a9f00f42a740638516018a16bc0ff05ad17c62fb85f094b317fc87e4a2b83564caa512c0f11ee9286e2358bac86eb119c1ba43b9812a0ee201bc037216128362388cce867f0bf419f43fb833e0fea231c19508c5282e0438c24821304248cb49d180d62c82012c2cd004912de2fc84b6939319349cc498d8bee2a624c5c5f72691261e1bf9314925b192c7b041fb83f64e32494c5f91419234e83587c8917b085c10248b9842e40bc10d48a5820a44c2428c6470c9a2992427c40d219520de910927124392036298852302f91fe60828bbe8feb01647c947e581e24a6a3eec239046e0b6c13f815083fb0714090819b03f91f6e28d8f5e8fa718ec7bf426184c22b341fa83ed07ce2f5a130c2610fa610041fc8bde8fa73b2c2038bd284c3098476647cf853608ea3c6c3771fa11dfe39782e28ed314e47d84761814a045a39ec1cb18bd1c760a283b309cd1c3e8f683188e1718049be47038ae648d482d85bc8d4308c410243918d424a8a161c6030d2909861308ee880cf07a403382630082021c38183910d621bec3468fc501e608341618601025e3e22382c66309e5135626a861a8dff4a3c886440985ea0bdc14d84088dc70d1c74946df8c96455a36bc337058e459236ac6550d8b191c80546c389221dfa143cfa5050e280455146bf925e13ec35f89390d86178449646c3926e172449685e3126a17fc32590a90f9a200c30d854b25451afe27c892e8d77010c1ce8f63013d161e32687d70cfe1e8c39591fd0b0d1aae2338b248d3306ac0e745a98b523c5a347c3af0b3917362e686531fd518464388d40872b18441ca89988d1706ac86f4395872a18441c9898a8c23261c1ca45bb8e1e2d6a21ec525087a)) (q (ReplayFast.packedGroup 6 0x64332806d0bbe48da036c849004e006417f885300da17541a440d18bfe1754362406d803201b419191670c860342035c2bd187500660138a190032214c922883c804702ac13e4019803214b40d34019905200640e484ae8033133c035802300320382257c83300de13bc29b8c5e81c7436401b40e1828e057206fc6050ace137a068c06f15a9009e07180d1108a038438f802700de01b403584ef24a6220c29b81c9025a21bc25784f30fa6222432a82bd10da340439485c90f5610a4242855681a3037c068806b1106058c0a181e481c714a407140e180d6058c44180e110f20724096883315524aa444640e380d6038a38fc4cf00d646e40b1871f03ba2c3a071c0e302c5009e9298aa90392009c41940e383ba1c7a013d1b90a6e009a070c06d01c21f4c5af931d0f71038650b882910663dbc2f080e101be0d34071861306523a5a554c06d15521ee257dc5f70c352bc65f9926a8b0b159c2e5858492fb190431e86430b8625f452a4ad1852e2b3250ac49309222b424fec2070d1d27ae2f1867693cf178c33b86390b31240e2bb81f30b2d21c602680828fdf481c4a44187830e062c0c48cbe830f001c0c38c3e8fbb186474445b181224a122c7cbf91ad50cd66ef85511e0d0b764f589e7125d0536035804f03e605340418077019e03548f08335097616cc16e837715e10fa61f48afa899b3b7c77983e51e050cd60f9804f029a01dc04180cf00d61fb216dc1ab036e36ea155c087011a30ba0a6c085009e07cc7e6814c82a34e2c7f8414d83e602147fa814d02ae12ec4818236810b05340ab808503e60cd47fa8a49099905362d881f30b1e28548f68ff5009e08dc06a821b0afe09fc06d82db14921fbc0a8808507c601ac10a82590fda3c5420a84cd1eae2f4c0ac8bf51eb2046499c814d0da21d4415588710c3239b46da8e4f1cfe06dc07f808b08ca1f72438cedb19fe3bf402384d706de0e82155cf0b1bc23b24745855105551fb633384f324ca190c20245b18b1e07cc11b80d5142a1fbc74485b11e2a105478786191e0916c60f9858f0fde013c10d8151010a16c49328fdd0b2916c650a8a4923da3c147448ec71a0a397c77a8467020206dc08d808b0fb910162028af08b1f07cc0278fcd0669132e5bd8b810f7e2dba0a8c151010a07cc2658ff51492163c0ab84cc8b1f05442658ff503e6285452487ef010a13340ac82fd1eae18fc2738d5d1a8e345469e8d2f194a0d4c26b8978899b2b4c7ab44cb82a20cd2144d2651ead05461448ff50cce05420e8ca9909cd05460a8854903e60a2411b80e901ca036c7fa84bb009e01ac10d858f03a2240c81984cb0a8d074625d84ee82a30a2402781f3099a086c2bf823704fe285452491ed0fde12ec20f808507c61fb410a825902a221c415585b101fa1d5437a81d1035a34f20a8cd2902a2349c6918d2b1932347c6928e7b01fe06b4023808b06da135c3b291e690e30d4c69e47ed851207cc50a8d3302b23452308c4d7008e0e822d8cc9b1a6e34ec69a804706da2cd2266c1f3051208dc7fa84bb02ae240a144c04f0511132e32284cd099515ae42084c72565132e2658034866b02140f982dd809e086c2b98f56851307cc7e6427190e2184460c84471a9d028e01f818d2259021620e808501ba07cc03580a31fea12d413890aa8147013c0f9806b083a021406e80a308220b74765828919510bb60df81e485bb07cc70a821a82a301940348d26814710440f9841d00d6028a0a4c46708ca3b9a065c939054a2612051cf190e0902167a180a31aae013c0f9821b02a20a7487481f3142a16c40358085012627f2042c1f302a228542cf80cb02920f8c20880850146353423382dd0122023c6518d511a5a34846868c1f268a040401f825d03162ec43ad42dd82a20a7487481f300d632a450a82898b6227ea0a8c04f03e601ac0a88e67046e036c10d82718b2227f20a8c1f31fea1044027821b0b2218320a4c1f3009e41640a8823501d2086c1bc814882a30de40f9804f1cce08dc074821b02930ebc21b40cb9f4e02148f5828f082237d4065836106be2bbc38240cb9f4e0a3c17640bd85fa057a051c08508223d0c1f181f3014602f47958fa7046a3ea47fa829d019637440ac8ea08197167c0328f0b08ce05241e98fe702a2334c66d80cb19cd05468c78dc102b23a5205ec08508223d0c1f1804f03e601ac16d80bd19fa3bb490c821b0db20ea41d7876316fa3bec04a8a7114ce0b7470a911f046d02f616d841107c607cc027806b017a1fbc8f682371492285406d80e904360ea41d78ca9086e046477c814d08ce019436c86d30ec62df472b8e7d1d7a032e0809386817b0f8c2cf80bd0196052636c87632421032e73385b105b6021402781f300d63f3c10d9219029232d205ece670b6208cc2cf82db0146021420883e3009e07cc0358dd11de633d4085815904360ea41d780cb029236540a881b11f9e1b643b18ee508ca02f20a8c09508fa10d45338dd2817b046c779806b1dca02f477b84830ad6070489a828901ea32120a4c3a9012232a40948a0681970ebc1d486650126369c5338ca9140e3b9417a812908ca3d6c6ca8d5f1dee02f6285854b11a5028e042841107c606ac065815105b6028c8f6859f017a1fb436c86d30ec61bcc0a48ef31e6a06140c68c8504e21a5a0a4c59f2421) (ReplayFast.packedGroup 6 0x9e2304c60913ca17ec4f446098bfa182458945d98fe23c748ed83290a9a41522aec93511d2422c4cc428f851e15cc2e4937b0bb2165c10380150c8e255c4c78e0325e10d061a089c885ef081c17b4341840e1ee417bc38b0e5908f6218823c851f19a42c741eda3da0a3a0eec6011659074e2e7808482d3081c2ce40858bee18045a5406d949a4d945304015810a14a40ee8015076e07b417b81d30b2215dc2ba86390aca18fc1038281010a03742e48f5924623004527853705fa301c0b4806d010205344e880eb05f204ac1a0832302ca3e2c2e7897082d303740b487f48757173c4d242f783ba074c0f6801505020edc32380dd0b921654635805d07520bf46038a010bee0bdc1d581c918da240c17c832320a90eae50085f70cce0214323815d1e8605342b182fb0a6e0c8c464866b1fc90bde2fb82070c8e04b475341ed83a6172400a8281010a07741db80dd0cce07b455985970b3a29242b292651eb221e417e84110a6e301c0b4855d02b905a650085f70c8e04b4090816905ed07b600a81dd076e0eac04282810cce2d6c0e985c9140217dc06e85970b3a2924637863f24ca2c647ac8af1180e0acc9188c01082214dc31b8bf502ca173c4d281ed135d18de0e985c905021a3c06e812d02aa04f462c811701d60bdc1a08cf287570a042e481d3076a167217bc5cf0e6625c20eec0150502074c06e85c90592299a036c42b0c6e458200ac0151066021200ac9b703a615cc33280dd0b92165402e81dd00da3de41df8377246a0ba400a406d8b92074c4db806d156615cc2ca805d01ba0eac636406d8b9215cc2ca805d11960854481806d13be3fdc17c41dd936e074c2e485730b2a0174332808518be2acc17b83bf06ee48d40a681dc85ef01740e980dd0756223417b803498bf15cc2ca805d1196317a4dbc1d30b92499a0eec16302c207745d643b78b9e2532042c0850502074c1db8aeb098120be019882e8983173c26089b6980f173c4c04a018b9e270a417c0310042339a2dfc0d522610a3e11b828f04e916662e78ca3136d04c64fa8130876f021432885cf249a270a175c0d501d212aa140c5d91bf902160e9882f050215cc33280dd0b920f6c91a8231010a21e4381916e810b02142cc4281876e074c2e485730b2e084c2ca8ab301ba1fb41ee83df006a223414082f705d63fdc2df43b783a615cc2e492670b2a01741db821513bf15cc332890300da120491a43b783a6172493385730b2a0edc06e8fa500ba22341df8a01050239d488943b781ba074c2e485730b2a499c02e83ab111a0a0467a83b7064619a432388c90cd6277c34188031016301c3dd4cf581ba172493385730b2a017444682fd18bf317c10a482f83a615cc2e48cf51a024abc41784ab222e3852680c5c90ae6165422c84a499eb11cc23b8e1499e7048418d4cd38a46334c2784ce781ba172443c8cdb95e21652575c3b115d5334e0e3898885ef199417b814d1e2e058265ad39509f627b2579c66715e532a60e190a69947253447592ab1349326e9748278993322349004aeb8b922bac06e85950c7e15dc0e84c858c823212637c2fd18d619046374c858c722922637c8cb0b2d292617b8a4905e92f662ba8bd898db22342024c6b949e317e48189f8985f460c88384609493240c52449cf81ae039c0f242818cca459414082fa91ef273c47b46df826a1b7a503cf8113f51c3e163870f05f1130627d89a4843300cc0108218897f12fc32244258982281a042c08508492cbe950815c8b7b18fc27485bc945b2cbc4d341d38baa19a4855866903a6163c419c0dd0b9221041ed863f09de28b42a18541046603ac419808109b115ae16582f683a726d461786690b1e26f48c9866501ba17241ed853109de268c93292e5145a16f409682330462120c2b581d300fe0572617c6690b1e30bc33490ab07b6449a617c9a3185e26d261dc5f7137d30be3349193255623a260fc4c70e312fe6248908a97e70ce45414be18c2e4c9a5e9c53918bd2d860b38b608d1700ec3454bb1a3c609525cbc6491ac906460c88512972b12f438c4b5f81aa3d3a590cb2116be110c2208c6a96bf3a642238c6c966b2e5c220844717292c866378ea5088a3a6a58fd08f04e9006600c8d888b6300642d847ed80321fb2202c0190809074600c81d08ad700642b547f580321fd254cc01915311fa600c87e894cf0064533428780320a1a135c01904d50a0600c82808af300642bc471980321c6258bc019234d2c3e00c928a940f00645034af180324532554c01925312a0e00c938494e3006458f4a1980322c5a0b9c01902e5074e00c81d2942f00645384a0180322a0a19cc0190671223600c8a00911300649b9488380324dda43cc019195121be00c904690a700648e7484d803246c2424c0192385211600c91d0907b00647ad40eb803203aa419c0191e4900d600c803489830064260482980323c62400c43124251ee6655862d26510ad607280d3056a0cfa38fc4311ae517b60b3809b1841170e2f385968447110c111455790021c2a26fc111250101b611885ec803300647c3806c86930db41ce406d90a601b41a440d18ca20342257c64316410e062fd909c80df0af45f0406d80de46e4932853715e1009e93285c2803301b4013801905fe214c1a4c84d00de13bc29b909a834f173c1c0406d942e))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1e6e71585a11d45031e06391d68e5b40348d783648e3f016c1e147199bc6311c12f8e108a2f145c32245db8c7e18ec2ed416982d23c3a371c99d086226ca36fc0e91fd91b567518e2b0b423ab2355caf119311a4e3008a9e8cd72a4c51e900489c7138c4b2806d0ab917060368de889c7138c2e089828c6b024c30fc08f2409183629b930e8b9f17fc5bc45c18caa01b433792b10fbd01fe049808f04f5017e03f805e8b7b448c88a827c8b33050c5468561153116162fb86c48ac30b34125831f25ae14622aec5f71bd114361cc871e89c701b42fb86d48947092c140449f8bee1eea24ec5731071126e5478718826f177c09b44979ad22512226c27b258e09f2217c5f70d2906d607781b4884f15cc5ec40c38cc616f2006c0c300190bde07f82f681ef03dc35544198bbe23221dbc5ff0b09075e2a181d68453178c11442ab81120aaa1d5c31115a10df628491528683019453643398bee372a0dac04316ed03060da879a804b00ac0124073807601ca006c0c100190bde2338f2085d7023434942b98cbe261a14ed375161d0a069ba8a8284830df402d83c4847b19141be84e31635074e03686c482d31f74782406d802a173c0b4896303a60a042e48241047a01b20e9c5cf02d200544b181d30b920a042e7824105d605a400a866912b624ec6678340848305a42ea801512c105a60b481d38a6201b20b4c16903a60ae428641d382d21754334919318764d0a0b4c28102d2172400a88c904820a74481823482d3172414085cf05d60ae400a83b702d2074a175c5f713864abc62a42b98a5a01b20e9c6550502172426082b9173227f40e942b989824ca211ec2a70cc60f6c38189dc83f7071c8c8417784e60ae2066c52f1add01b606683b7019a237414080cd0cd2464c957894f00da005432385c9128604dc57f8971124a0e2c11e8946819b05dc29480cd0756173c00a88eb1386258c15e8cb2819b07ec14092af0c8e3154066867f0e564bc41038c0e819b0a040fd92af18aa005432385c911be256c8bb80cc83f700542ea89a311d2258461d866a82ef05dc0fd83b682ef05dc2e78281002a17240fd82eb0a5e02140b442eb937a07ee14087b902ef05dc0fd81770f9625220fdc94f002a109c49d41778b3207ec14092af02ed07ee2cc817700da0a0400a85c918aa07ec15e934315fe04dc1c58b8d0c8e13ec471892f17f2264a0fdcc550cd2191c4af895911be333c4ad84911fc61b7c29b84b125e905de2ea849682d30ec40b48962819b379417b884a80db01b429781fb050201b424e841880db05dc4fa81fb019a148c2e78281076217241758169129e0a9c294806d14d10bae2e78281002a1724153852915622adc5619365153905a6323867f057a1cac0b482d2819b07ec14085c9019a0a9c1db40cd8b9e05dc4fa81fb090a0a0432385c9054e03343fb87d70cfe4d0c1a1876f0d3e1cac97882eb1222245c47884d70c3e098c22842eb8aa62692066c5c9050207ec15382eb0b9e05dc4fa8485002a23fc0668ac2854f0904464829d1ff5033632886470fae1a7c3fb87810ede1fc43d08f1d0a92173c00a85c924a21a0c30f914903760a1419c89d5110e2a54153809b089a10bc21880cc86733794375884b040e18cc1c585f10e5a096c4ed42eb85d63fec19c81fa884f1954926433985021724120859883f707ec29781fb02ee17543d284850c8e1fdc3b78339129e292c47b844d0862148c52f433983f614a40fd8177090a191c2ea87a5002a0ce41a1812d22d60e2c2ae43398a462ad454d8abf26ca2aba0fdc669232605dc2ea87a50c8e1fc478e85cf0502005441988cf157905de140849f084e172429481fb0936127425180150b9e31540bb8137134a23ac335896282ef173c14080150c8e03742e4894d127615cc3f4915d127a0ce40bb449f884e14a42ea8281084e12746b780150cd2464c47489a30cd62582213c281002a1724213813715d61662213c281093e14bc17580150cd23fec21390aa8a1b175497f89a2893f19a42ea9193092f268c98488e8884f0f6c33185c90c1a170431f921e88334abc2cc41fb850207ec20c849d0a5e166220cc1fb050219a420c8aeb215510660fd8651076e109c140866903f642ac2e484970832106c2ca855b1db9125e3348015060615840b1442783a6130496d41fb85021ee43348015050217241ed813703f6125c24e849f13be2bb446541fb8b92005414081fb026f0f6c5598573026e23220fdc28107b619a400a83030b3e09641f186470b92464c6b781fb0a92128c24d89df068e20a437187f70cfe1eec74787810e561f84213841b1d1a3bc43af87890a02135c97d92ce884f0f6c1f18635084e2f1c64b93010a4231a40c08cdf0fe6062c6c641fb85020f6c00a85c905d627447fd89c90b8214340fd823493bf17244be89e5207e277a4f2c0dd0b92143490680ea82ef00c400e8a83110609240bb80ea93bf29542e08f2b25ad1b8e00a88290dc527261ed88410c8627224e8c669002a0c0c41483471d26232c51684fb25be26e24e4ca8709dd26de2598d70935f2adc27d8aa692e3131442048cb8c8e19443ff8829802a25a22edc5db1051009e33183db004d23263318c2890670af47c488e9026a268a3dcc4bd10810a3e3f888030f424d8a140c28f05011cce64d82748cd70af43754637820a) (ReplayFast.packedGroup 6 0xbc409e81ed1392017a09ec203036602c42e081ed02820bc44e4813d0a4e0ed41d4888d03ba1324117816f154907761da83a9111a21e45788ab3040a091c20781dc845f199c264898883bb13bc56482f88367080c298813d00da06cc4be4141840614c4334813d00da080c29381dd0ce61f843bd814083bb13fc6f44141907602143298141071649820a0c1dd177649343008b3a827b14b4101405f8b3615dc31c86410c7e017c578813d147e0aba02fc0a90282017a0f6c22f03d9090e02987ac840701b4323928304060b8412180b113ea13fc1d8859b139215dc2ba81d08487080c12183b100da19cc3f084bd0b3645d42bb8575104627d2121c5c10486080a170c5290405074625e81d08407080c17085c113ca1944036866f0fc21f7c78e86c509fe0774594877b0e460cf429a8667098a2e0c56a817f067e166c320857703da0bbc17c433f87160ed4207925d1222165c09680930c82356c578433d8cce0b1c29a8b830a2a0c6c177c32305dd0b8605886690b822794333806d05c20bc46f481dd010a0cf42cd863f0c8215dc0f68c01055f0abc17d433d80da194c33787e11f661dec3918b2907160ed492e8911026a08fc4ed822b12250bc62e0806d0e1e0c8c6f480850ca619bc3ef8f1d05dd0b8621385c2855f29ac8118274840701b441d81dd165202143c186530c02493448941b38ca21382058c0b1181e17040d980b105fa199c4f4833d084906ce05881b307621704178833704062794157859b0aee12fa101c0b103660ec42e082f1066e01b417090028367170417880b103660d7c1ad8bf0836717041788337040606cc170c2e104e90cf631f84088407170417e82f1066e0cf405881b304fa09d445289dd040506ce19f81b30ca201b4270ccb50d8906ce2e082f1066e01b44be827514d615dc2cd85c105fa0bc419b80b100da25f413e8275114a27740d944bf960e0fdc8b642f18162303c17844258b3610742cb42f18b8202c417e82f11f3e13b456982370596166c06d8878867f14a42e0813101610bbe8e9808485c3166c2bb8a6a82630bf40f18bf08163170433480b105c204c41579261254227a2170c0b10b8219a409882af24c244c495089ed05c212f41d68af2855b0eec1d686aa8487444c8938a45084e0eb42cd4131848604c405885c1208a056a121c529026304c427e80b10542087e03691ba81631704058833f03bf14a40adc523145902c62e080b104fa056c57c80a9010627a20adc0b10b8209f463e89ed0fd102c609885c10cd2056c5008b1105ba018451189e905fa37ac12180b1043e21da0adc6690b8204c436b864702b62c4451d82dd14460bf415f842723ca0c8c1b381df0b2e166c7a589ec82b728042e04131855a14c433484bf02620ab493085c1055e4a8403682ef05fa076c0ad42ef825a20ec0ee866d16510ab625f85c105de15cc09882af0b3644c415682e184f6024c2b9859b0cca4a241d68425160e13848f142ad82620bbc2b9859b097e0abc898827b055a17043328b2b1ef2095c97782fd05c2145c0be48f183b237ea2dfc1e310d223c40b142ef897e170433485bf02620abc15692610bce44c41dd8597156609ec31c825701260bbc57846d785fa1b5a2dfc4bf0b8219a409882ad147a179c13d92f30b2e080c31c833705fa439a25fc5c113be15cc25f813104ea09f42cd88ab01520dec1d68c9886f7199459583bf06f60ddc8d1927d1c76171a25fc5c113be15cc098827504fa166c455913100ae16fc1d6888d0cca12fc2948f712225109612584248b7f2cac1df85bf06f6468a350c2c90d4106ce93e8597156629ac0d94a2d897a199c4c449df8cd217044ef85e7145928f62f3926100ae2ba2516cc850b2d280617e836893fb191c96449e983b627a24f6cbad05fa05824f4c2fd02c5145e163851725dd277e17e85c193be1a4c2e049e593ea17020b9c3b5075205ca4efc65500da31543624783826a19b63c192630cd91a4e2fb869293bb10740b149db8c021b122c2c585129d208e38e882303a127668ba87e089ff17dc3008b1309fe2d0a4ead2a10216057a117d1ed045e2c7a3d6c91107ee035412b45bf960e16fc12b424d849a2fca304d1ed0f5913f630484fd13d9234e0dc88d28133024c06e808f013127460a984289393024c04780cf01b6329a411c0931221026604c8822938723bc4ce809b12711fe663e87f902b926f65a48b6f08622e024d7d2d702f925c60fc910e82ef01540bb43398ada10c419c4559907625c436240df8732037a2abc5570ab1265e32490a0930f30ac656800692fb27d441d48f78c5623da2d1c5670b4525c63298655135d24be53e8aca924719248c4477f86324b5c1a6463b8c760cbc1948ac68c7729dc1928a84899b03a496643898c7618e41c4425d84ba2fba1f7c6590d061dfc40243e987d24c944918ed907da3b421f4c4cd07d23b541f78ecc92470fe41f38eec922f18041734911a50e09d241fc9d9064a0ca453c4827907e209a44cc86b048622623eecf110fb923fe5228e4891ef192496a44d58cae1352201c40304ed23c60268f4c919f443427947cb8f962b12465c3dd12f923262b185432241221e37189c690972a3c60f80349073046c5bf87c8906700c41e148298926123c4cb47e9884e166a3eecb1509222c9a3e5cb8112462b9c5ba864916c1)) (q (ReplayFast.packedGroup 6 0x387c3c5841707b614142608e28894f06ac7118e25030a3cd437886b114ea311c0cc8bbf1af10dd60e4834980e2058a16ec18503990ac667b8374839b288c21f844707ee311a004d097001217a42c78e28801304f484b8e25147604b409e90971c4a0734004860305b9002612c8009212e29742bf8e1d1c4a2ef420092610c02409462382b1011e09cc41d8e1306d61702158c009212e0d242139392839b3e241a182bb13f227ba0d4c8711779050e93a8d78801307341588e1f027a38942b38bbd07ea06a421f85551ed2116c7118467001236a40a187630d5a00dc9868c46828707341588e1f00b604f45be83cd1c420dac50b871f0aee050c52b400988ce0fd417b87751fce1a9c00483cc88b7116c2298c47147a38820d4c2b11c3e0fd409e8a2316360de47108a3d16fa311c3af83fb2262066437a8da9030a35e45b981a91c4e3cd42538e228acf016c5118082839b0ac470f813d024a04847bc8d1b1af210fc0d88567215a1b4436c86d31ed21ac43bc86f31c4a13bc27985370cbe27bc51d8555177a054c6d482f71c46116c6238a25031203c455681cc8aab1aa41fa875d006e388c22d8c468693048c2aa42b180b604f483d82b12602048c1a485558ae62a3a1a4d0af1c550ac609e805b06ee0ac20a1c121032a37ea09ec4e514c22ef42aa8e231c4a04f468d8349099e387429191850d463f5453385510285299e7da918494c304f452eca2310e10d2651183f9080e38745de805b010503de3ae80f71ed2050e6d490ad08c635e209ec5310aaa04f40a18e1f0a5e0f8c7128e23099e288c1fb8c47069238741d3841d177a1d7451e8f690f123884280854b1c4e24d452bcd79149342b468d434986ea010c2238348828714bc1f18e23099e288c20b840f177a38742918531007a461427a83f70d4a38845908751149104f61f18e250aaa388c2678a231c5203740a1852f1ede0fdc6238a5707ae2a6452e87890d5200dc5de841102a6148c6d4855115d604f252ec5010a06152c10184eb1c4d295e7b784bd1c5210841d88841215504f663e84f516422d1409e8b3e8aab14bc252855514ae38841f18e1d06de133c8648c47008611141ce874f0eae1d643568b7d006e387c20a8bbc94af14bc525ca23149515562978a230aaa292e23884aa8aab292c20d8bbd07c614bc511884f1c3e38942678e210aaa389c23a84aa8aab0dcc2aa8a3d1b5229561fd8c46949f47cc2814a4b8a5e1292524c36f073928fe8568d78947b0fd4516c37308d6492c01b4299853238421afd1f106bd27f64fe874e943311a47158a191c4d1aee22386ba9453111c52e8a749447445c715443388c6142428d84331c4128062328e20867f38842848465067e10ca4fec75906e927c630c8e28801300248fd49ed8c32384a4f5c18d1f861ff24f4c54d1c4d277e5d48d7893bb19248c549db802a3e624cfc661133d27562df8ab30bc62caa387c3250e1d18962188624939b192c97149bf8bee196429c8f7c937b17dc8ae432f8cb20cbc99d49998c9a33443198f8892fb00544b0832917c227f24a9c4ef1eba30cc32f84c709e124d628d8f0c9197149c2a3484ba5462d32162c2bf058a24ea016c02d1196212a489c67f260e1b1247bc2c711b30bfc8b242e38cb20b8c4e68f90843f17dc10f4899933226fc4da93651359177e2ef897e90ef042c7a5466b8e961cac39d866a9077084c1088034864322241904833820a4ba2411c2831dd5019e0f4806720251fa627984ef098a3dc23d6c05d00ae11323c1c06104a51dee27485aa8e1f19342fb86250f761fc440187310d0e142c54946738c9a3a9a275c4eb09d207e224cc673093210ca350d0c3235119ce23284410ff519b67ea875908de4b740d0466981d2413a332c01d106518fe90d843489fb192427e463791322362302c64d1451177e1528934899726f426542b784960ada2e1c47b0a8d061e0c38d6d030e47dc65845c181f2493a2dfc5770422166a2dec6370e6516ee89184608af714e47c78d628ad7449c1eb8a988acf199c2b54545826a29ba098c52d0261145e2b68cd08a2b14bc02f44058b2a165c02e840489ff19344a544fd8c96193452b44ed8c163a2a098c5290261030e2e490ab0186163a273ccab0c622e5a053c0a7022d037e32480de89c314bc1e084e689bb159c4cb44bf8b761a0a24ed1e3122110965458e08869345a41a4440982c621c40af43c393aa0582061c3db108213bc2628aef1cf2030a1bec24b27190dee4f8894e86d301441e1435f8fea0d6e0199292867f1d34852413d8baa04f41018207172104f64a185d50c0a080c103813c8487090c226433d87321372178c50909e907560ea8a2c85c317fc1704131826216fc1b442ef98fa44c421142e18c02292a15bc57b0d4108a611489ea855f12f466942a78bbe0a9a123c43f06f908f629b8d16846717fc2c3422f857a0afc4a9420380da017c0d941dd8c0a4c6a0d9c65102df35bc362414181aa42cc1b2413d91ee1b12058c0151bd102962a284ee80bf1704058805f13ca02942b992890b360eb44e4888d0939029609e805f0ae627942cd8c0f016217045958665089a015c1bd83bf122209d41bb80a5056e41d411985c6827b017c2b989e50b36303c2cb85c10cca02c41639109047a16f402b827b04fa137c0ae405f840606cc0a080b10b82) (ReplayFast.packedGroup 6 0x311c29583f680a704940918031012a387c0048e1d1c4a0f8c1fc83ff01b901360048e1d1c4a288c02683e3080206a2026c0050002014c1a48bbd009a4922029c0531af238940008549215a1b647b4878b0d5214042678375000a00dc9818c4680a7002470e80e31c4e03bc0a98bbd00a6388c23480be80a7001488884630a46054c5de8305012a387c51184730b62051c13f805300b2311c6f180370d461c348d282991c5503be07180951c3e0004511856302c6013479440e38122019404a8e1f001238740028a2308fe0714468851901d63884284827f011a038c6d481630356013404184151c46119407f86bc81c7002470e80010a92157c0a98e2309322ef204acd1b012a311c1e480091c3a0004277853f0a86049c2ad8d790562388a04ac3c9000a00042a480951c46346c277853f0a86157c28c8da91af202865df87e4812b38940048e1d07ce0014000854908ce073407a937909290026000852b0a42025470f80a10012388465c8e2a8143025470f8e2507da0fd40508e22801300145118def188e0004290854908d60dcc0718bbd1a36054c6d483cd035603c4004875f168206247b486f51af24c2c7028519064e070c70d40e3800a288c6f78c47147a389204ac095000a4c042948000812b00140008549144604640908d1b1af206c40718c4707ee042471180ef1fe21b643bc809525422ef204ac0050212388c51183f71c4a00042a480fb080e0252077c3e308222ef407d817c81c7346c0908d7906ee03bc1f1841101c62ef2077cd1b024235e40d881250246046471280010a923fc43698f690de61aa43f28da902a62ef401b8407081603767118e2908e616aa05fc005000215240e691850d221fea050cf431779025621f845714021252021ce23177a101c712400983561a6419f86ee800b14b4000c00907c6000406e8e1d000a02540c280a1087e1154623804301862ef420a8e1f1a3602fc04f86b30d5e1b4c33690ad13be389a05fc00900020f8c04a8185014210fc0028455188e037470e804301862ef420a8e1f1c4a346c05f80f1245236a43af81951ed228fa061c03701de43ea050c0011496001204ac0050002288c04a845507ed0256000800501ba387400483e3188e03dc5de841f082a38a470f81531b5203c404a8de30b020db4623804308e2288c255843f073e1d3c3a987590d660f440508e2b0b3e3a7438c409581ee2ef40048001082a107c714804d000a025406e8f6f24ca165406190ab1fd2176c24d40f7988e03dc0908d7900120f8c01b86a31faa292207bc001000a11c4004813d1c960f8c62380370d4a1ac45118de3095610fc81280f304b21c64709904510dd001671080dd1c3a000400483e31446346c0028413083e389470f8bbd007a03dc5168b7d188e1d7c3b183f71ed21ab421f90ad23f6286c6bc8da90a1206f409340059c42037470e800907c638a4712800500a6013402c8c47177a378c2c090d4800b346c71080dd1c3a000400483e30286105470f8b7d0eb61d7c3588f69215a35e40028185032a06646d48c47008603c4937400580120f8c00084151c3e2df43af8f69215a35e406e8e1d02a636a40d58ff1000a067c21f844518fa311a0cfc00907c62df43af87890eb61d4406e8e1d06de286c1cf850901a2146428281c513d1050e68d8e2101ba387400483e3027a2ef401e80f7029e1a8c7ea90ad0285053e03c8bbc81ef037470e803d00120f8c0c281b5188e067c0cc8da91af243648fd40dd800200241f1841b081a2ef470f8d1b01ba38845168b7d188e1d7c0848f69033228fa06ecbbd1c3e389422d8a4a8003346c7118e25000215446d482dd1c4e053c70e800907c6037470f824d083a2ef407b875d0a123da48568d790a36388450d8a2d087e2952126cd1b1c4a03740048e23000215444e88da881bb388c0008e250aa236a424580dc8003053c70e8e2300120b5c68d800108ce119470f8e21081e02547148a1913d9000616b814f1c3a016c09e80dd1c3e00040d88d79032a49d206ec2dd1c4e07040a78e1d00b6388c0048a2306ee103c208847f1c522ef406e80fb01d609fc5918d79024206548889273049a00d2000ce251c4600241f18001067e1a8c1a0935117790d060a982d7829e38747128e2300120f8c6d480ff02c6104420e8e1f1c52346c23382d7035609fc19f86ef1c0a18641a88df51c250cfe3ac8fd5079a004c7f8417d887e115c710846502fa125216ece2308d238942a58537029e3874004833f1b52346c219834105ba2ef21a0c3e3068110ce0dc8fd50f3242b429e8d790a12118a1a0c0fb12d50cfe0a78e1d0012072429b816305bb1044277417da1321dd20a7ce251c4600241f1833f1c4e10cc6d48d1b035e03fc234854b05ba14f4284814f1af2047c85690bd0db206143bc81cd0929053e09084a7039a05f424a81c30eea0d0470d86d30662053a253c185033228a462342dd81fe1e7c39f87770dee125416e86988867388c19f8e2708d238942a58d1b086606e46bc84630a1214f40a9879d177a1a9c8c244339c46346c8568f690d5246141bac15317790cfe19f8da902a60cfc6d48d1b1c462ef48c286a31faa1d342198a3e867f346c7118e250aa203fc00483e3094e07341ba8d7902420714468833f02f90dd6711800906ea2ef4712855107c604f485682b10db2))) (q (q (ReplayFast.packedGroup 6 0x4ec02986c680ab000466380951b521d3c029cfd50097305406440399c3e0014710837308d6346c01c83d51c56167c3054043862a29aa01cc001198e046c511875f1ed20684856918f1c4e35e470d8091107a38aa01bc3f500ea0cfc35140198eae1b32009d123188d00267b487fc800b004c62380090096001400c8e1d08ae10440524019806e061400c8d7900aa389c0008cc7023a389485c80430d8d00de0098c470012012c02a8e271c4a00046638a23015e115422b8e231c3a0fe42a584d70a02000466380430f0900160098c470012012c7128001198e288c70f8005015e10fc22a84571c4600dc70e400580aa389c7128e1f0002331c00c8d79023a004c6238185000a038c70e400980aa389c00c8d790026311c7128a23177a00e402980f91c46384c238845525da05dc70f83f5013e06148ce8008813f000466381090406387426b8a4f17c501560008161013e004c62384571c3a1154711843f1c4a00046638055006e387a02ac09f0026311c22b837f00aa02e420b8c331c5502e60008cc71bc6389470e84d70a5e38a42ce867d0b0201b45b14055813e004c6238055015611547118a230e023c544f88e1280ab00046638e250026311c04f84571c3a135c02384551c460fe4297843f003235e408e8a2300aa02b40c290b90d9a1d5c1d2857f042e00040098c47013e115c2978e1d1446331c00c8d79023a10fc22a8e2300aa02b40c28e252172011c1fc84d70d9a1d5c1ce8371074a1b1c36d8537085a2e246f185831e6e02e202ac001198e389426b804707f2012c02a8bbd1bc6461435287510d920e942f59078813f027c01082ce813f027c70e847b0002331c00c8d79023a004c6238e25144602bc0c290b90d8e1b6c21c8509017305ac0d88d1a813f004c0718c46806f27f45b34019806e389c00c818501b9006600c8e231c4a004c62380371c4e11ec28d92251c3a00046638d1b023642e4363875917164ce470f40378032388c0098c471c4a0004663854b013e02e40cb8da9035e03fc0e786f30da600da05cc09f0026311c00c8e2300a638940008cc718fa115c70e852f09ae238a04fc013188e006471180531c4a152c2348001198e061463e843f08ae387402384d707f2027c24a87750ea61e1c1d280d10a0d027e00c8e231c4a004c6238185085a014c63e84571c3a0fe40008cc7008e10fc34b854b08d2059405c80b701fe0404709826f0e02346c7088de303d6234c25c819080a72ef407d80388033004c6238a2308e2115400c818516d100665118013188e11542388b690026311c00c8e2708aa11c471281971b5210dc2a68001198e0dac1bc837f1c3a387c26b83e70b5d006628d826c8027014c009800102c1004e00c8013082a027c7b94013803202fc70e84790002331c7118013088e062c6bc8d1b01824ce471340c181ea11a406040bf94464d0200cce251c3e006470e80bf1c460fb406140199c3e389400c8d1b0002331c1f380ef018603267a88e26803338941f180c3090a02fc20f8e1d1c52346c70f836d0002331c26b8069039200fc0438a231712046c0778e27038203dc9148ef101921e6c3e48839219e006436886d9058238443a8878b03d618442e6850281ef135c01f875b0ebe1d443c4839d0a02112439240ef982a3dac5f140c39c3e38940008cc71c46004c07a8185031635e468d80ef01ee389c2a580c281ef146c23d8f6681df000466385490186389c06ec51b11a200c47af40c38236119c0dc866d02a21dc43c28495034e141204fc001198e3894511809f08a6387426b837f08f23db45c185090002331c28d8d1b1af206c441b409f88f212a201cc001198e2ef401c90690d46010e7ea8037982a346a009c001198e004c08d8d1a8027004c7118001198e00fc71280f706f2010c04f8bbd018600dc3f9843f0d4a09643648139099e03bc06e805d1e260efc2c9842881df0004663803f1c46004c71280f70086027c5de80c3087e4b6206ec259012e288c07791cb0e31027e0098a232682027a052c379190613d204fce230026389407b80430002331c01f809f087e029409c86cd0f161a04713854b0a01029671180f700260de404f843f00a2133c1df841d1c5218647158e13197202941dc409f9c46387c23380131c4a03dc02180f50002331c01f8a23013e1acc35c8fe70d961de409c849505ee133c2a58da91c4e0f4c13580dd083a38a430c879b0526384a021c3ed0086387a07bce250026388c0008cc7007e288c710844301ee2ef409183e32541048e0098001198e00fc7118e251c42110c07b8bbd144644b49a08e1e81ef101c06140139c46387400983f91c49004e7118e1d0002331c7128a750d661b2c07a84d72172004c35d40ef977a378c3608e1281c7288c22b91310a4e05ea06ed17b188e03d41bc8e1f08ce00045118d1b09de057c135827f16461f6c6bc404387c6288c95080428183021c0008cc71446046c0dc8fbf0f9209fc36885b10d620c046d4404387c6030422980428183460c1bc8a2309ea1484291884f077e0ef4711805d1e66017c3ee40bf86f2014420d8d74812b0724029c00102bd013607e907280130004663811d08de03042848f3d1c3a00165f182a32171000668d80091c3a01340908d7900a600045de803d21b2053a000c04d1446000400281531b5204846bc85490142) (ReplayFast.packedGroup 6 0x56c00e84bd21863e5c6088377153200d4522845d00ae014417c827d108a05720dad16b076601fc01a40298052090a0adc01d2402109c00e92010aee12f4333916d0a52148c4c480d90ad5033e2be89710053007c24e401d8ece056c3208029036a1654944801d224e179c1ee888d019e18d417e840882b706d429482c922da056c2b541b58a6200a416582c9058e199c25e852f22d60d7c12140298a5200a416482cb02b62f5c01a415b81b2056a014c2c70592008400d87ad03a100762948029003a14bc163853116be273c8898acd10a616f2014c52303a9007606c81de800300042648841140d00060da801d005e00a4018800118d906d62c889fa835f15d44e541a99f120afc4b941a78206108a0d0c37d00c100062c68000833f14cc585419d83ee07d44d78f76832b1534212419181aa40c20bec1f10c620cf20bdc1fd09e105de2628f1a82d712f48b584f3184e13c2056c275015905a6017801d1f022aa20a6c14d1f2d05862ff834282bf192427f4151930623b40e589b8818f031c183414f8cfe265c39591fc829b14bc33241498fc6050e036866e827b19341798c370cfe0a84103873b152209d209cc2070a2901360d6804c82630bfc0af4127905e0d6a092c5f90f95048e26388ce823b14a415741098bf6112a080c2e90c1103ee301826881df0a8436140eb81f6255c0758f8712ea250407780ff8c9a07ba07dc76701d503de30080f58c8e244a077c5f7131d03ae4c8806d1322401c3f18647085e263a071c015200d03762b683808197484c9058441172d032630187bc8187180490540c1876e1ec43e687af1e3a17fc8e9824525463b3c723861c817f185c7c440b99806253a057c02b003622ac10a40a591f60b62051c1351399027e16382fa812f2bdc32b923c812b24ec493820b12c1021646d87ef03964b2a040c2fd026101f65f08bfc80eb17dc3e8405f8ae6101202ac2a5127d014e02a80530f4a37a202ac0530baa25fc2ea897c80a724e415980cb042e420c6f8830300a62ae48c98b5104ce30dc4c2823f12e646f416392f680a727048418ab90b0e2542027c58706f500e611782d4800316747ae868f00be00044e28039127226741c583b11352192c027852711de14845fc89ba809f26741c589c70ada014c37189c323de1f143b787c30a5a26ea000c001054e136201ccf5d0d1e017c2ce859707160ed41d885650ae6271401c8097009e244429380539616271c4ce86e3078e17ba027c097161608fc4e3899d04561f143b7844f08a21b8c2488521137500e62cb805f0aca2c2c13d823f1352192c66889c680030004347805f1eba00e420883b109de14dc02786630e05013e52d8b0b0722271201cc0010b39001611e83351bb500060a6804f010a10440008093184622ac30f8813000a1f4c56a4005905612bc5464001810a0ea41d883af000a053420c8f5d107602541f1808108361044000803900f900068f4814d138a014c0ac82870002078c02a4053938a013c0a6805302ae051c296805580ea3ab2029c9c500a6330434084ee80a7014c4ce80550886321c2d08c50812b053420c860a80030acc2718303138a032c0008e630b423982042c085009e05340158093184622ac30f8f57102619044fc8a8d10550216002804f19b500e64fa803880fb296c4fa89c500da4a0a01cc65303a500167ae814d0832001401c80850822013c03e860b06061b52042c04f082201f427189c4807300141d883af029a10647ae803880fb00a401787ec80a737847858ef91a0e028c64a4039882213240a68ad509de38dc31e803902ae054c090860b0daa271429b805300da081c6f681fb22b2289c4638a8080a701b45ce83668073104471b863d09de132456a8081083600c4014804f029a04ac029815914e6021403e8038810b0714296854102fe03ac1248bf280fb00c42648e370c7a04ac49a807d033a0bba03ec60b198202140368de11e1633040a48ef91c8a341c6b0807d1929021630580751bc23be47228d071ac23c2c64a846b00fb0dcc111407593762674248805480a71044264886900a5015672185a11ddd014e3058ad50daa00e64e2808500da1562002c02f029a001420c8f5d1eae499420a803900da4e42025c9c712ce26f44b9403994e6182c01c8eab1d5a09cc30c8e64807301f496c801396422672002c159099204640188029005e053420c804f1eba004c1ec8415000a199c446916105f60c8c0e381d10102055c43a80eb0fb609fc148804b0a6e276a002c4c9007213c429b8013082a0f640ac8119006200a4017814d0832013c7ae8a7306063d5c0e8808102ae2fd400280eb0fb629c413f804b00da49b2025c60b00aa014c025816880a733746528cff1986014c67c40558c1613b47808d611bc23c2c029c0fd011a06ac8d9404b9352135c73986191db500e601786391ead004e0178288800b03640e28bf50069000601c80bf1c4a004c7118039000a38840008cc71c3a011c1b783f90882135c1ce87550f12012c20b8e2900da140a025c001198e38740028e210026388c2208e2509ae0fe402585bb1619012e000916a80273d0c68d8e251c3a00e420a8a2320fe378c0098001198e046c03280051c420dbc02380951b520234029868d0da2012a029c0051c420dbc2228001198e135c02380550746046c04a8da90412)) (q (ReplayFast.packedGroup 6 0x440068f3101562ea404480fb0e860a941aa832305fe267c6c38201049d03ee043808b0e2a03ea006c83501562ea4044808b001a04c41a3887f065235f2098c08901160bfc6bd400d8a6e022404589ff064a195c32c8d7d038e0d2c14d8d77001a342a095c32502c50316044808b10be21744ff86590262216a055c0110112022c055885f10ba45cc39b87b5011a022c2f98866815702ac04680870116031444780fb0e263c743d0898b11250316055808901160c3439b87b50e2e1cec062812a82c70224045830d0e6e1c5c04380fa8257021c04580fb11450316046808b0bfa02de2fa86270cfd02ae05b80ab0256058c0628199032e04c20b1c12b03660312095c32920690316440832510fd02de055801102c6147432f8bb081570044055878304aa03a401991dc8157004404480870116282c6c18a0d1afe36042a588a112de21940959172802302340b880870156322c0bd8169015605c4155816f011a021c6548c7309de02340438c190116315c30a80b7018a0234043859f0b720044625417b8a4e05a4055817105560234043808b18ae03a4073818282e305a4293817b08fa05c40d3417b82de05a429380ab033a282c0bd8cb7206e06ba0bdc17b141506be79180310a6610d20d3c0ab034d06760b48527256e05c60b180ab0112021c61a416f8a4e02ac32f816f01ce07141558533070905be29380ab0b86151c043808d0906322a0b4c5330156021c046816f055605c4293819d0a6e151c0d7847502d21244644419d82de023404380ab033a322c24084ee82df149c3d3816e8367021c04582ff18a5069e043808b18b90676043808d0116315c8248c8a8157149c0558089011a022c0d3808d033a22a43df88b2835f022445788cd04a223020d3c8cd118217cc3e2879522760e6a0cec19d019e230a0cec089011a456c3c9876d228105ee27a865f1d3e13dc31f80e7179105be15c843a82d30224046808b113622cc2f987bf0f8e22a439d817522e622420b1d2c3258a3c8a0a9c087011603ea0a0c85d10b619644ff412b8e6e1c5c07d41258e6a0c3a091cf87012d033e0468087011645443b585f2812f21ec326808d0116451446b4093922a2bdc0e58b4480ff14a4252404b83822cba014d02f04f9004e8558922800b14bc00e84bd0a621c74002852922d6148c09f807f002622ac04b81d10b7e158406784e300962444014865f16a22d3c049404b809622e463e883302c5033e06788b925d220cc0a040cf84fa0fdc1fd8140812f0f5c0d7835b04fa43240d382ee8027025c1ed83d70a5e00148b58523027e00740098f87019e01b40918c3911161b12091c20300da20ec0d940cf8a62007442b81d10b7e15840674013897a1c74297853124b6001400e8123012e0f5c8b5852300fe04fc27180130cbe22b41af817b0c6a010c01440138606004a091c09707b214a429791de812f14bc04b852909de11d48ef4097897a1c74297853124b60a84002916b0a4601fc00e842302a6055c84b884109de13cc31e83890b3207ec1b184e3138a275c590809680ff13d43d384ee80970c0c32f88ad06bd00161d884bd0e3a14c4297801d0096080c03f8f87169e2d4400285230a522444049c23f01260cec092400580fe3e1c297804b040600141d383b1071612f438e8281053a08fc4208529099642ac49489c680ff00141d384bd0e3a01fc251852f0a463cb40258203000a007409184bd0a6214bc03f804b0e3a1272091c65f025501fe294804b000a0e9c1d884bd0e3a14c4297801d09ca01fc48881b5108205bc0b481230cbe273c605416f889a095c06a8dee824701fc25e871d0a6214bc488801d1106222412487f91a1209f480a8c0a809700141d383b1097a1c7402592690501012e1d884bd0e3a434c32f864f0a5e148c10383b116a2012c5a781228257275c18188871d21048e331865f138a0ec41c5801d0a521374049cac116f62dbc1978ae4809701b40b74043806a22248a140058a6214bc00e8005143a010c02586df0371012e1d38005143a010c02585310a5e080c00e8123012604ac7c38856824704fc1d384bd0e3a007454c888904962e54091412b8d1246ac5924123a4ca1f3c102404b897a1c74298852f003a01fc4888fff07560a5c1a7824b025600d2021c005076213bc2918529143a12f438e8531003a151c36f821b20e20672002c3b1097a1c74297801d0f1a0f6c20784110086075c0df81c702c60574278865f1ade42ac0024043824610441ec83b10a5e12f438e83a7003a359c021802f03ee07e40fa865f101a148c18f8b510a52012c0688898800b04b40aa800512be0d0c4a44043897a1c74298852f0a52148c54c80350a8e4a34724815d025620cc80d804304f1048e207852f04064a9400e852f0a620f6409181b9074e12f438e8889037a2a6401a812b008624420dec52f097a1c74298824b122106e67d591912262213413b41238a5e080c20883b1097a0e9c00e81bf038e148c72484f102ba166432f80cf96a2012a00ec0cf02b6007409181b9224e0f7433384bd03f247c48388b1703a106e6889912708fe48bc1f04123a24e033c0ad801d0cce12f442083d712e1033e298852f224e048c1bb84bd03722104333801d02b6033c90041238a5e14c400e8667097a45ac0a2807f1222048c8f18a98837314bc889912708fe) (ReplayFast.packedGroup 6 0x46540f6413ba59625544bf893f0e4e260209ccbaf0a162f52099c261084603aa098c67306860252097cfa712063cac11a821501aa1cca094c01f003600841dd81d0811b149400a406b80da01aa00ac0151f0e02344bd409f875a0eec446408d928e023404f895c8203174407540f7857a0ca434e40b7864a04f204fc767002b0054299852d132a26ac4d9806d200e1f9c34f870a812f401c3ef8f1d0fce1a7c3288683043e17dc30d838f06660cc4098407d891e03aa00ac01513661d9c4ae807d128e023607f85f71361017e1cb80ea802b023407187e10c8e005424f891c802b027c07180150fc2191c24f8b56802b00544a3805f012e081c2958202815701b407b409f8a52017a03ec0ab12f5017e055897b128e26ac02f807d11c9023605584e280fb02dc0e5864d013e01f408081a680fb19340468ae313c201f49558a7b003a2b62080c6010bee0c943a2810117fa06d459e410180da2dd204fc1cb013e17dc3008ae1057e0c940cb87450d3a04d41038101166e14bc5a941019e662d542978b38813f19340e5809e816f072c32685ff013f069c4b6405f9356239402f80ab12f61d048b1405f80be257204dc06d027101f619481cb00fa4b9a02fc8e50156026c0ad89470c9a017c58289e3013e0c8c581864d015617dc3ff862f0dd600744bc409f858e02ac18c809f160608fc58085f71481017e4d589470c9a026c0ad80ab058e072c0d981b900be0c8c196832b06360c640b2823f013e23145ba85f7093e33440c780b7100618ac2b78571026604bc154853b0275027e163831904960c6c8798661013e0bd40808f33240642440948b1680bf43cc0e582c719764b9c2fb8b7516e2050c2ee805e8373282447b832326c24b9a0d9c1cb0c9a0b1c4d685ff13ba41543d08323063208fc53188d916e9056e055815b14ca252451981cb011a49e4324864b0e8e297c529869f045203ac65e936e82b702ac326815b0c061eec3e684b512f6172426d415b960a02345b6409b82b602c459480e30fc2191c24f801d0135056e07187e10c8e4d843dd40ab83663e1c42889b301c61f8c05581b902b60b0c50141b983663e1c4d980ab01c61f84391801d02b6252448c89a1163a1b5c4b7415b810206ca055c1b30dae06e42a48f87136606cc07187e1002a2144058849f18b6180c300815b15be281400e82bf0155056e0d981bb02b61eca0ddcf87013626ca0dccf87136619440d980150b0906ce7c381b3136506d609a852f16b106ce4a386511f0e21440d98995029245c20d9c1b30a5601b432886c50bee026a0d9c65100da14bc10182070d8a180452387eb152d06be1fc80ea80f30f8c03c41a7864a41520cec6570d2a1ffc62d920b204e1edc3e681bb0b4618741458130832f211c335880a819715a40654193a702252209cc1390fd5060e4a490dd12dd05ee41480ea82e300fc0d5881e82df11dc7f741698cae252447c8a37098628ba0b1cb290f75030610580c080731cac01c4125835a0a1402686f50249054e1fa80ea8287084415b40f5802a03d2001c003219d050600193108277000c7e3413180061c6a095c003168d0496001907c8247000c3b240fb80063f5a00bc003002d033e50a896e818b2b6c11b40c18c0e161a05bcb6d06b22c12055cb53123604d45ef409b96d624749558b56812f04d4948408d8c06072c508408b86fe0e1c2e3408987c63ee2043c3ed01d500661f380ea8023000c060400d8c9619fa005ca5111f2026c4e940038006002c0a186510005002e3f0800d129e1f8400586e70112021c3008011103a451c45d852f1165004629988b2801b3ecc8a4400b93b2000e00c80030016003400889a1012e0224460808d0116144487a85370cbe13c2045c0190006003400589490c9a00444d08f850a5e319c457401191820224046808722761e5c37691471291000e005800d00221f143ca80ab0ede1f1c37687b50116000c29588a88117002c00887c50f2a02ac3d08089011a144c31485f70fe10046005808d011600442f980ab81120234461913b0a5222ea008cf85229214ac29488b3002222ea006c019001a0234045881b01561e4c3da85f3103902ae005800d10320224046913b0a52205a00cc00d01562074006800b00322062055c00b01120234055913f0dca1bb47c2915b10e6193433f85f7118502ae0058123113e228c00cc08d0f7d003e3248bc28017003429280ab016e002c29088cc80170034046808b0be61f1c3e287b50dda1dbc40392bb018a2044001c5f7001e002c0018089011a021c045844f230e453c8bf927f0326123c1d080190275031604b8767110902de06285f7019e02dc40a40c5903a22cc89f9139228102de046808b227e1ba437687b5016d02ae29281231146226c0918097019e2d7445040118c96319a006c855024614b40088061106a02ac006882d05fe0224046808b1b1e394496083251d2102ae0068011011a021c04583470156031442e887f0652394c63982a51cd20a3481540c5802202ac044808b22e61ce43ca87370e2e02340a9886522b6149c43140ab8112023444788a111023ff439c879522b6149c44f400d811202ac29b800d018a223c4408ffd20322a8a062c011015614dc00680c5025620b2062c08901160502006c0ab0a6e00440448835001a217442c8671024a072409680c4801b)))) (q (q (q (ReplayFast.packedGroup 6 0x922005c0010a5245b414c9113224e04fc23f83d7054e036435540018ece00740298001005e007c25e801d0a5e14c405a866703f2478c12a826f053246540ba800b011d000600e801b0cce12f400082190b120742000c5310532024404982c72226000454390088003006c01881d100020532049c53102fe444a048c52f003a14c40488c59227a45aa047c531003a023a048c52f003a0954298826f0122023e0dc808f03e1024600e800b84d2002a047c20b011d002e297801d04aa14c413782990a52002c0de808f8ce6053c09680f4801709545a8800b03820b1c18d92ef063e0c8c11f822d0125002e12a8167184230dc005401b8a5e0a64298801d012200ac00d808f21e608743b381d7112a093412885ed0485042615c8ba281eb0e2c8b540b784d6145c07140a985f2080a045c53301fa02dc14e853114b61fc47c280a9011626dc071408b816e14c452d80a900d60a740e98979064a022a05bc53114b619fc3a587f10e6201ac299821b03aa082461b82bf0612407405b825b043d022e7f2862d011502a6296829d0a6214e44d0864b0a66080c035896f0c021fc43988237064a25240c182f3027a30dc12d81de81173ce4071406b89a600b6296829d0a66022c016826f01c601ac400820280d7038c016826f0ad2192429c93650a6208ac259806b047e263425b922b044501ae29c831d063e0c8c15d82c70d0a1964035408b83c60594045853301c614e40359365071e200c3c78531238e08aa045c02d04de02a404586492679022e05481650116038a054c53102ca00b41378533058e14e411591c70f261e543da880901c6298c8cd8686811710c48ad8bb5073500b614e802d01c614cc07a81b5037e10c432686950fee1fc47c187950f4217bc79786310c6608fc79382d302ca081c18e901f163d00b614e85310a5a14cc0da80f5005a193c054808b021204dc32680e304d615b403681728213050c08441738c9a080c111822b057a12cc29c87d91006099a045c5330a5a02a40da864d01c603d4609808b04d502a6331826b0c1602a2084c33721e605ca054c4a504ae167c2f381011e1500b6016852d036a1934071853301ea022e0df806d886203740369318805b14b4299826b061a02a4016813704ad00b609b8213042215cc29680e30a6612940ed872d005a16542e48109061e065c0454109934226fc0f5402d8ae6164c01690ea811710c41238ed3054611f404540a984d614b4071853301ea495c60792670716095c2e481db061e0424150827504fa0d94054831122110c3e10189bf044504262e481090ede1f54311430d866e16da183c43101c50bf607182fb8212427c57d426d84da08020a7c649029d0be684581de85ef1a2426684ac85eb172c4b042ef8a9a2dcc8df823c80f70f8c03d423d87c608f2075c3cb01d50ba61c680ea85bb0f9407542d7890e03aa16ac48901d50b3e1f580ea85970fc407542c987fa03aa161c40101d50b061f980ea8573124c07542b787fe03aa158c40701d50abe20580ea855713e407542a98a1214d2153c5090a8d0a8e28484388303142479141758a12060200ac17500290a7629380148533148c00a42978a42005214ac4c500290a4e1c1877a832b164c350415b83920652078c0f113d5050e0a1815a8523198c14a400380ca000a06ec56d0cae037421884b30f8228e4953931e851f1eec147428d8c9a002c5c24289a5f217c2143c5d701d50a0621083e901d509fe4a4896f0fde30da13cc6ff07c109de37f8a4484e705540b5418f891a03aa049c09320aa0822035c06b031d09be03589c082d301ac0b4400b80d6002a136c06b17fd024e0358092835301ac0d4426b80d62712134c06b2105099e035884a84c301ac31b425780d61f7212ac06b1425094603588d4849f01ac9af424d80d622da124c06b10f9090e0358820847b01ac282423780d62c22115c06b1665088e0358aa0843f01ac4fb421b80d62942104c06b15ed080e0358b44840301ac47741fb80d624520f8c06b11e507b60358a3683d701ac55541e380d626ea0efc06b141d075e035886a83ab01ac56b41d380d62b720e7c06b112d0736035890a838b01ac48241c180d625ca0dfc06b133906f603589d2837701ac49c41b980d623e20dac06b12a1067e0358984829301ac4b3412580d626a207ec06b161503d6035819e81c701ac4e340d1862a4b0205cc2c70c8902ae79582390f9e4e32052c0fd0249025e9789001014901b629c89a080d701ac04b806d200e1f9c34f870b0aba269c297899a812f01ac27d91550fc6191c04b8c550d29025e03584fb22aa1f8404b92ab0171025e299806b09f645543f08647012d026e8b8899280d701ac297809a812f127c476406b812e080c103806b0156315407a40b1893e269a04bc52b012d02ae03580e30fc22ca424b409b98aa02c4035409780d6038c3f08647093e26e2035c14904b201ac0c281b480d7052427180d1012e25244da895f11ce026c03589a0812f14ac1018097040e06e40558958837301b43f54149829214ac4f241498c8e24cc4af865502920b0a04bc93b104a0d4412c806d012e253a0dac4e306a206d4296884312be01b404b89b8836b138c1a8880f11be01b404b88ec83674a5c00a41a7a3e22722035c13500d5065e1c980ea831f2b149b28aa082b70b1c108824b26e2) (ReplayFast.packedGroup 6 0x2e62bd8a21017219643b44027800a02c417f80d9004d03d600a831c804f009c05881551a7236ec0028085060a02c417f80e5127e251449d81cb11ba417c6c8869b0029009e00280b102aa0bfc07280bd1d7e36fc29b8945127624f416282ab05c60884456802701e904062c98533048103f675f8e811c7a2f9c3848d5281cb001405880e5129103d64a58a59129903be7ae800481cb0bfc49d800501ca311406c80930c961964066852b05c23f94306905481cb2534042893f012624ec32580e38a56245c4a140d992760ca4066c085127d02f60428b9b0ee502e604289790652288205bcf6f000901e601d80788163425c00240ad806602a6444824b0631027e03e8a4c8127024c04a895a8127024c4d18085000a25e462289a51d9e2cc405888028127024c04ac7670009024e4a285ff010a25e4048c0ff12b5023e2ff920a8117163447840859f0e0012040c091176501fe769850b1b25014e3268053051d01be037807f179a0b0c75c407f80320b3c5e8406f9d662f2c0a98eae80d713bc2798a87009705dc2e940498a5a14cc2524027800a1784013403186862ad2016c8e912fe26d44b09305129500160008005036900363eb86950f461df40be400580d600140188048800b012c0968005005a0034296864d0062078c0e081db053a0cbc05e814880970014016804a800b0014071800d0c9a06ec0e088610c0a052419185b6809700c40d4404984da47fa00bc05f009500360cf8031011600340928005036a038c037864b0cfe1cac09a82d90fae1ed4376807f064a0cac0e786eb0146491c89b89990c6601242f7836f05d6005c3708711234a18bc8a39215204d01fe32587ff0c5e1baa037c0e3038a07ec387808c801b0494006806b800a0702029c2bb0dd50036018808b0c961a5400691871f061cec3da8053039a2c740f6405381c6127c40183250d06262c31286870c5e10b429b830b02ca06ca027c1c7054d012e14384e6806317dc071400580d6001200dc38b1399001600d800501c5006e000826c800b06d4326849f100617dc3f887a1000a18cc15d862f051100167c481b48003006c01880050b1e0004002801b0a5214bc12b40018a5e0004002807e800314bc000801b006200142f44001853200c4002800105e23bb4781828102a60de41e0805117d5000677d801b0002012c29480528097006c1834031800a013c040804b00de00c48b583bb0a62013c00d80050a5214bc12b84a50002021412c83c31aae0c0c0978e41011e31f4419815c811f0d44648808f02e23762047cc2506c20d745f58e851d8644ac81d4085809601bc018916b07760a64298804f00360014294852f04ae129462c8c9114e6085400981750402062c6ce404b806245ac14c8529000a006c25e810104d6198c38283df09e20a9c069804a80df006c2978001036a06fc03781488103109c2cb4057973e33ec1578cfc809f00c4027859322d5013e2e4801b000a015c027926080af14a4297801b0532001412b800100a70c3c071404f81021724029804f0716006c00285290a5e095c300805712921934054917d054209f202bc01b000a0a6429885290a5e095c2528057036a09f432680ee80af0a3402b40818036001414c85310b9214a4297825703f649841c582fc809f006c0029261003614c42978001097a0eec62c88a52262496c48881b506ca08fc3268fab06224b4c0274057860e1ea2029c031000a45ac1e1801b00020c0a027c0fd016d00c600d8005084e13942ca859b0a5212f42f386630e0a0a4427881d90fea0f7c06c889c802700bc1668f7703ea4b5c80440058036004c0968001036a1934002886d0291001600d80050a5e093c7b04013a2d60014297801b071645b412787b904de004c135401b897a197c0408f5d22d6014c7ae801b0bca12f438280810a5214bc252801b22d63e5c8618f5d032a0a641c585c9097a14c47c3800106ee169427082d100a2015c066804f04f609f418b84df006202143248c490fe224049588908810b243c48f8921031e0bea027c5c90566021402785df1bf237dc1588bb8810b4b2c3f78095010a2f4a040c529097a020438284bd0cbe13c40fe84bd0cbe13c47c3801b011e02040d383dd15320f7c09f81450a62010c82091e3113a03940699037015a100a048cbe50a162fa2040c0810036197c2f28676811f197c33b8529097a0514040812d0036197c14c852f09e213cc23f8293054e03642f289f30b92057c14888890fae002c9044081800a006c32f8f870a5e12f4298814513e604b400084f109e614dc1eb8529023a0a640fe8883026209fc00e9365129d014e20784f280373114114865f003613940b5403197422e3c1588186803708a432f909704e60a642978529094a12f42988f87000245ac09684f109e6109c29b81fd08fe09dc8c1859b0c8a0c1410382bb054e034c1fb80310036064a018c01b1292253c00e843104e211b482f8d96803b23d4518873d143d006e7c48693155a2bd2000c7670001002e06791ff03250006889912708fe000400e808105320ad41534001800204a4005813f0035002e33384bd0016000421380b90a620074294916b2402027c12182610a3e229a00dc5290016000421384bd0cce191415d812d017214c4297801d00361aac15682910b3609ac103824f0ce605a200dc8271f12)) (q (ReplayFast.packedGroup 6 0x46604284cc8203021449740fb810a1dfa07cc0850c7503ae042896881cb021447e40db810a29fa068c0850d110326042883e818f02142e940c585fe001205fc677000902e633a8004815f197c00240ab8cba001204cc08512a902460428906811302144bf407b810a20c203cc08512f101de042897680e702144704071810a0d1a035c08503c9016e042834480b302141a64057810a260a021c5dd000901062f08004807b0214159403b810a260201cc5e3000900de33c8004806b02144954027810a2a22007c0ef000a003c058802705fe00142f08035010a385c3348f471c8500d600285e1212616a47434027800a17842f185c9001e009c01a85c50f9a188201ac94d129617fc521918c804f009c37d86a500f1009e04281e9007617240078027041e096415980c8804f172400785ff0c9245f2007c00f000200dc00a8027006a0af407c803b17561a9437d86a31f960104132892c806f0254000800f0036001407c80b1002a01ec3518fcb02aa0a0c456803700b244bc838814703ce14cc1138d6f22f100de04280f900f61aa43c48e071a32368c5e28dff047a056c8ea8e0c806b03e401d80891045003e00080051262001400d8057001e016c01a802f260202c417f815501f201ec35286b1006600dc0218015030a00f401c4043830a379c7e281a3189900f6055822f017d00e67208e0b1bb21f3c0398ec2806f0014042838b054217242f185e1078a008c2ef87a502760a944918936806b001400d800f00ae02c401a85e1081e00e402d80f90162379c71e8e3300762eac3518fd502aa34746d681ab1fe200dc08c846b142e38e201ac01b001e016c02b80f9054201c4058803d1bce026401d8bab0d463f540aa84291a3a36b41bb80350232052a01ec005016200e4002801b00b601c4058865d05fe08d421480db06ee16cc0ec8034801f01c42158005010a015c00780f9003602c42f185e1008638bc6f38e3d007a2eac354878905fe05546d6806b0126134403b8091127e25fc4aa8583068502460e5823c80ef23ac47488dd0cb6237a035c0b102aa36b471e818500e6153c7168e3f21ca390a021c005016200e617f8238801f00140428071003610ac2f0802f003e051c09981850162055417f805701f201ec35286a90d621bec37a800f0b521f3c0558969265a3afc76082ef1b85003e2e4818503ce00cc017802b003e006c7178de71a3a36b471e803d0d163f140398a2b189a22fc0cc820d041e1afc00780430071015e038801b0162016402b804f225e44cc83881551c5e36b40a381331c7a06142a784eb1c7d015e002801b01620a8402b806b1c82049c4568059225e085c83883c503ea32dc0a3406b800a19d492c85e3208207dc0808e4c80af00140f991330b220ea402b865d03b202bc43c4057800a07cc02c8ff5018a19840ec401b800a008400d85e10c1633fa020c03b03d2208c8eb8161041d006e002808519fa000401080b105fe005401388ad003625fc0b0895480370014456872105ea25844b185ff00362bfa010c001000a02c402b8cfd19f601ac6778153173e008464f8877197e06ac7a580ed2246001c17f911519ae01a41c58b8700a2332c1418077198a010413181e900ce03ac07d86fd048a083a03bc59321ad01460028f4b01aa014403b823b0bba2aea035c05719fa00840bc8cfe8043015c67e8cfb19d6006467782c3173e008404180d519fe169c9c1402180ae33f467d8ceb003233bc0108c3319fd015e02b8cef058233ea02bccff00d633ac2e490af0b3e16e46658057000a021405892a105fe034c64f904d03fe338a035c2b719f5013e4568004804f021404a801512f230340484015800a02c417f80d9002900764988004802b001400a800d01ca338c75f89450556135c456894b048a24c44a64015800a0394058801d004e01ac17f8085000a05941918549068e133451080150a72013c57e88030f1e197c27884b10a1d01ae002808502ca0c8c05882ff068e005434d893a804f007400680e50126021400281c301620bfc1a6829f1e0a001404280b105fe152434482ed05560574002808501620bfc1a38d410cbe01ac20b8676803b039400e8085000a152405882ff0d120bb41a383050646033446e81cb06ae35b46888749018e1eac7aa401d800a02140c280e50a9202c417f8347099a0c1414e8539009e0072006c0b9053a02e40068027016205540728005010a02c417f8347060a2374042811d018e03446b6411d810a3444068c1cb127d031e0d8811c81730014042800d004e02c417f8347060a13340aa80e50a9214e405c804f000a35546eb8d9b20be0624647865f1eb2076498140b9800a021401380b105fe06140728539099a152405c834d054e0a7c78440b9800a0214006802701620bfc1a38305038e00766aa905f1b3500360028085004e02c417f84cd068e055c072854901a2070c8d5800d030a00540cc8539054e2fa46478e8304ba396a006c005010a009c05882ff0386048405c8157025a03942a480932602392c981864b055610ac4f385c90cea05dc278853717521184170801d0e4a003451a40b9800a021401380b105fe0d1c18284cd0d1205540ab812d01ca02e46a98be71baa06ac08e8d990626048406881c3002a212472593031cb246ac14d8e07191a097c74080c71c790476856811f02d9) (ReplayFast.packedGroup 6 0xac444804901de035c1f085a5052a0344054806e809b00bc0698033003e00ac4448049028e009e06881a08027006c01780d30052002c0078033003e00ac44480490002009c01e8551010e06bc0778103009a0da4595859315e210fc02882050a66004c64e818d11cd004e0d580a11726004c7ff8cae809b34fc67481ab01e1006e013800b021e0134068801a809b009c01e802f01a6002c0078033003e00ac444804901de0004081810d01da035c06a83691656164c5788043087e0144102860f049601840a3804d19b239ac6328d2b031a0c047ff86b51b1501366498e0f04c60ae4499403d81de00040058103021a00a40f38033007a373c6d98c4105ba37241b48b2b0b2615fc21f8bc11b4900f60f38033035e021c6e28daf187a0da459585930afe10fc5e08da0804f00a400580ef0002079c013803d035e021c6e2805100b500f607780010016040c086802901da00cc6e78db31a26310403482dd08ce0a140db8dc902460da459585930d5e10fc0798da4804f002c0868103005e034c014810f001e00cc00f802b1112012419181a10002051c0778027009a0b74076808500a200f2026cd4b190233c473b8065031a0d4c052848b0121009e0d780870aa2009a024d121018d009e0d68323005e007c4a489a10342051c0248027009a01446744027934206b4024804d19aa33241a982df004d01360d680f1026a463c63090170099012669f8c17193a2cac21f8ba6807b00f46508c1d1a960124695403d80ca018c70c8ccd189e00f471a4063835a0a2c16f8063190233c45b282d70281018e233812a80b7021c68780631b5500760058103021a043c0018c4d191a318c60d82df06a601e415580268007002c0878021007e06340d6800b021a043c0f3801d087e2cac023918f0236000c36982e90de6013473740479aa6352400c8d42803b06b45c98ba71aa634a4155835300f1004e009801d008e36e40438dbc808f2e4c5d385511a750076672808719c1004e638808718ed003e06980d500b603bc000800b02060434087802901da079c019802f0162055c00e804306d2004c25d8c33001e3ad404580211b7634e463a804705b6046c5c982e90005022e0d78d3b19ca31dc6de84471725003e064800f011604041558ed51b92351471882d50255022e29688c9130e0392009c01b0192003c04282ab020214b4464801301c9021676a8ced1d9a39c46e48c7b009301a401ec467031a029200dc01b1d723afc16e8eb28037006c75b80191d61007600580b101de02e4017800102ae034c06a805b0206043c01480d700660f8430987e90a5614b4595912100260394763801b00423adc4868eb0803706bc0438eae80272e846168087030d002e00080ef00161794017802b003e2bc400e859b0016007406b803307c204cc0248013007a00cc00f802b003607d401780d30642402414b403d812a0342009c00b01ae007401983e10266006c02484a50026023200ecb2b08b22cac01e8029005e007408b403d81de006c06b803300160f8408a81070266000455d8593264600f2037c033003e00ac44480d301aa00bc06380fb0f06402200dc09501ae00cc00583e1015e1fa400080d70066002c1f0801b01a6035402d80d70066002c1f084a11656022a00dc52b165604ca005c00b0462007c019802b111a031497e400b805200bc000806f001600f408b801b003b14cc981815c803701bc0148067001600f408b8043010a006c2d684e90ac6190c015802f003e15e406a80b50f0622f2005c03301ae006c0008029010a13a4037856300ce03440218abb052a034c06a802f0056007c0568181003a023c08f843d1ade0aa40d2812d0015023e3b080a7055101be0148001005e007c0ae8049028d006e033804300360214068806f01d6190c015802f003e15e406a911725723cac07d408b81d601ba042c001003e00bc01480e1015613c406b80d30a5a232a033c0ab017d013e0c98c37019d00a60f08028805b06bc158813917b500a607780d7006600b41f081050222044c2d6804300022aec01485c90b3e13f410b843d072a05ec63c8e6f1c5e019c700402d83c202bc3f4401b80022aea006c001009e006c00680ef015e00b45fb808b0e3d013e00080b1018a14b4027895f1342252443687290f020a74567838b0059013e00d80b102ae013c5f38d530346066c64686cf1b31013e00680b100022cc406282ab128a256c4368f830a66026a016c00d003603bc01680b102ae04cc2f285a71db602c40ab808e805b02c40ab80ef0172031409980050002013c0428279005a182c047cbed05863c12042c13309022fb478282c31db500b60168d42809f109c478402d860a061482f819b1b250076038801d1daa3ac406482ab02010076038800f1d7e0b0c5e7400f8192017c06d400d8002006c00680ef0b9200e400e8b31016203140aa85630a5614dc6b790ef007607bc4b1400d8002006c006800f010a2cc405880c1009e03bc00e8be70b92023c0628155176e1534097802d12c217642998d6e825f17fc52c834312c5023e04789b481832cc403d804f01de007404485c9007617fc060819c810b006c0ab80b080ff01fc76b404b810a012a016c085005904a604282f6800b31140024127810a054202ac08500a904964ea80048243254c002411f810a423208ec0850cd1))) (q (q (ReplayFast.packedGroup 5 0x332002c0010162001400980670082056402183bd001e003400b8bdd05623b6a00bc0b100ce01040ac800500860ef40078ee1001b019c0218041072a001629980b10002004c03380410086072427e80c50a56024c00b800d129204d400c8005006100662fb85ce801b0ae4155800d0a8a042200bc8e724aa0ae41558ba28027044c0338041002611cc05d401380ce01047a884ee801f01042d3816f0265002e2ff8016800f48ec49d400580be17fc4e640038ac6000c0ac810b016e00dc43b907f2295000e05884ef000e03bc05c8e49052e14ac2968563039200140908003230644341f080e901ae039c08e8095047613c42648177001e3d942da87330166002c02e8013005a3b1c77080f905922cd2005c9f5166203ac45890550069001e07780b91c920014277910d07c2025408c40038066001c00288ff012a001c019800507c203a40738059015e000c00f80830aee00bc322800b001e06840a3806b02b9003e073852d0095002e0038033000a15dc04a9183015e191414a83e101ce03a4522805904760474001801f010600bc0c080ef0016094c10282070b26003c4fa8013009e14b4598867f0f761cac4018097017a474c04f401380fe020416180fc801f4c5c617400b806600bc01585bf1076049422f827c800f002c00380ab008648d2005c9030086001e04a80071576004c0078003003e020c00587cf023200ac0178af101de164c50e802480270c8c0038abb001e2cac00f8533006602bc9b384ef2232220a007c003003e020c03880eb0017003c00582b1010e2f32007cbcf1d6e054c75f400b97a20b2c75c40078006007c041813280070254077800100160434087802903ce00cc003801300b6000c6ea8dcd1b6200646e383691656164c2bf843f1782368a001c05b0016043c000800f009a001c0108013007e007c06a80d300520c1407681e70006063400d8ebf1886354c35b8e5903ea3ffc7038d990d6a027200dc0130016043c000800f009a001c010818d00b600fc07780d501ae006c02381ab02361ff407886d10556438a00dc03306d22cac021843f1726183c6ac40138016043c000800f009a001c01080d30052040c0178033003e00ac4448049060a03bc06b8c3f18361ff436886dd212a30c400983e10b4a009c0bb40138016043c0038103005230fc007830500020134010802f01a600cc00f802b111201246468c1b0ffa1b4436e9095186203bc63f801918f20da42c9805115e2081400e8fff18e9001e069800b0206003c000804d005e00cc00f802b1112012402d80130036001c01e80870aa2305c4a489a1035647d43fe405b81a6003c0178033003e) (ReplayFast.packedGroup 4 0x3e0008b3106a6172403a896480070004077800700122cc42e4800f12c6195c65d80eb0022258401c896517f617dc8138485057214dc001895e802300044ad85c90bfe037c4ac853311be014c4b2400f800203bc003800912b62cc42e48041008625842ff805f0146237c299896501962562004c00116620ca46028329057a17248de80ff0bfe003c1f783290cb21a0c9938803100a4714391872f0e0e21b400482e4801f0ca45d291d303d2200c40287230e5e21b41728045041e302437c4007800e003c45a8001000e003c19480ef0b922514008894b1be6006a008c0011662001c007832901de010c4a691d302c6200a007c0cd000201e400382bd0022003c37540118002001c00c825900e601ec03c80ef0b92009400f802101120e640ee80110f9a00ec020807d0c350086077853300720084296817a80431724021803b0042015a012c601003d008619c829c803f01cc2998076802f005c4b14007800e007604a893a8037162c4a680178082017a003c0ef0b92001c04a823312c1001e00b852d012a001c2fb8964802f000407780391662172400b853302f602540618958802f025400b40198c9a00d411292f0802f001c2fb805712ca049c07b40078002024c326867f0ce61cac9788006802725947d18962801f17dc02b400d8f22)) (q (ReplayFast.packedGroup 3 0x25140668b310556010404a894d05ce24ea005c0010bfe03bc0018009124a251400382070b92003c6ee860b0082002a007c001128a03340e588dd09ce008c91940098002000c0668b310c060154990801c800702540008b310006000404c8659057a01e40778009011217fc37587ff000201cc03c85c9064603ac02b801f0a1a0e6407a823f125100260008099057a01e42e48039008600ec00480eb00ae17dc3758073003e14b4036829c8013000432c80790d06200c391855300e614cc03b860100fa1352001c0011662001c07780090006003c00889610086004a008c00112b62cc42e485ff0ffe18ac32b8017172d) (q (ReplayFast.packedGroup 2 0x195c2ff8b310ffd001e000800501de000c0668b310086253404a80e31275001600080ef000625144a48005129600e402182b90556005404a81910252036488d8ec6800b03bc0018009124a001c10385c90bfe004400982a1001e002c002894d0cae155c1e7808d1285004e00085ff166219ea008c0010bfe) (ReplayFast.packedGroup 1 0x40018945000e252c07780050012010402f85c9012a24ec06c8659097e253a004c0010bfe2514598894d00120034295894f1286037414b40098002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28193 : (runProg 6 (evenMask 217) (s28193,get4 s28193 0) p28193).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H4_R1_H1_R1_H1_R1.H2 := by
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
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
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
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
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
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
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
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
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
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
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
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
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
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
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
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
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
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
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
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1360 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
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
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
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
  have Z1713 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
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
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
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
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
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
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2725 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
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
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2891 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2903 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2933 := (m.upC 56 0 [57, 58] (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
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
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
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
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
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
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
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
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z4049 := (m.poolC true [13, 19] [2] 0 0 (by decide))
  have Z4051 := (m.poolC true [13, 19] [4] 0 0 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4125 := (m.poolC true [19, 25] [2] 0 0 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4132 := (m.poolC true [19, 26] [4] 0 1 (by decide))
  have Z4135 := (m.poolC true [19, 28] [4] 0 0 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4137 := (m.poolC true [19, 31] [2] 0 0 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4148 := (m.poolC true [19, 37] [4] 0 1 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4152 := (m.poolC true [19, 41] [4] 0 1 (by decide))
  have Z4160 := (m.poolC true [19, 44] [4] 0 1 (by decide))
  have Z4161 := (m.poolC true [19, 47] [2] 0 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4164 := (m.poolC true [19, 47] [4] 0 1 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4327 := (m.poolC true [26, 37] [4] 0 0 (by decide))
  have Z4329 := (m.poolC true [26, 41] [2] 0 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4413 := (m.poolC true [28, 59] [2] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4469 := (m.poolC true [35, 37] [2] 0 0 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4526 := (m.poolC true [37, 47] [2] 1 0 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4622 := (m.poolC true [44, 47] [2] 1 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4641 := (m.poolC true [44, 59] [2] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4665 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6081 := (m.poolC false [5, 39] [57] 0 0 (by decide))
  have Z6149 := (m.poolC false [9, 39] [57] 0 0 (by decide))
  have Z6409 := (m.poolC false [18, 27] [57] 0 0 (by decide))
  have Z6513 := (m.poolC false [23, 39] [57] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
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
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 20, 30] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 20, 51] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 54] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [20, 39, 46] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 43, 54] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [23, 36, 54] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [36, 39, 54] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h20 h28 h30 h46 h55 h56 h63 h64 h75 h76 h84 h90 h107 h108 h110 h117 h120 h127
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u43 := (R u107 Z2189 107)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u125 := (R u126 (R u110 Z3198 110) 126)
  have u128 := (R u126 (R u110 Z3202 110) 126)
  have u122 := (R u126 (R u110 Z3205 110) 126)
  have u118 := (R u126 (R u110 Z3207 110) 126)
  have u94 := (R u126 (R u110 Z3209 110) 126)
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have good : Claims4 f s28193 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3881,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u65 Z854 65),Z5275,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1833,Z6892,Z1833,Z1833⟩,⟨(R u62 (R u56 Z2786 56) 62),Z7541,(R u62 (R u56 Z2786 56) 62),(R u62 (R u56 Z2786 56) 62)⟩⟩,⟨⟨(R u76 Z185 76),Z4319,(R u76 Z185 76),(R u76 Z185 76)⟩,⟨(R u7 Z1132 7),Z5426,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u71 Z2022 71),(R Z7018 u108 108),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R (R u63 (R (R Z3232 u55 55) u61 61) 63) u64 64),(R Z7723 u108 108),(R (R u63 (R (R Z3232 u55 55) u61 61) 63) u64 64),(R (R u63 (R (R Z3232 u55 55) u61 61) 63) u64 64)⟩⟩,⟨⟨(R u7 Z344 7),(R Z4962 u117 117),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u76 Z1439 76),Z5626,(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨(R (R Z2264 u12 12) u43 43),(R Z7167 u108 108),(R (R Z2264 u12 12) u43 43),(R (R Z2264 u12 12) u43 43)⟩,⟨Z3498,(R Z7842 u55 55),Z3498,Z3498⟩⟩,⟨⟨Z650,(R (R Z5122 u20 20) u84 84),Z650,Z650⟩,⟨(R u65 Z1700 65),(R Z5858 u117 117),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2576,(R Z7339 u108 108),Z2576,Z2576⟩,Z3713⟩⟩,⟨⟨⟨(R u65 Z23 65),Z4116,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z917,(R Z5317 u90 90),Z917,Z917⟩,⟨(R Z1865 u108 108),Z6918,(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨(R (R u56 (R Z2903 u55 55) 56) u64 64),(R Z7591 u28 28),(R (R u56 (R Z2903 u55 55) 56) u64 64),(R (R u56 (R Z2903 u55 55) 56) u64 64)⟩⟩,⟨⟨Z270,Z4443,Z270,Z270⟩,⟨Z1182,Z5462,Z1182,Z1182⟩,⟨Z2071,(R (R Z7049 u75 75) u108 108),Z2071,Z2071⟩,⟨Z3341,(R Z7752 u28 28),Z3341,Z3341⟩⟩,⟨⟨(R u65 Z418 65),(R Z5043 u117 117),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R Z1499 u125 125),Z5687,(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨(R u126 (R u110 Z2377 110) 126),(R Z7236 u75 75),(R u126 (R u110 Z2377 110) 126),(R u126 (R u110 Z2377 110) 126)⟩,Z3563⟩,⟨⟨(R u110 Z693 110),(R (R Z5150 u20 20) u84 84),(R u110 Z693 110),(R u110 Z693 110)⟩,⟨Z1736,(R Z6744 u108 108),Z1736,Z1736⟩,⟨Z2623,Z7404,Z2623,Z2623⟩,Z3756⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4160 u20 20) u84 84),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1030,(R (R Z5359 u90 90) u117 117),Z1030,Z1030⟩,⟨Z1925,(R Z6942 u108 108),Z1925,Z1925⟩,⟨(R u121 Z2962 121),Z7625,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u7 Z308 7),Z4623,(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R u57 Z1244 57),Z5497,(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R u121 Z2117 121),(R Z7078 u108 108),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3386,Z7788,Z3386,Z3386⟩⟩,⟨⟨(R u76 Z477 76),(R (R (R Z5076 u20 20) u84 84) u90 90),(R u76 Z477 76),(R u76 Z477 76)⟩,⟨Z1590,Z5733,Z1590,Z1590⟩,⟨(R u107 Z2432 107),(R Z7266 u75 75),(R u107 Z2432 107),(R u107 Z2432 107)⟩,Z3614⟩,⟨⟨(R u71 Z740 71),(R (R Z5181 u20 20) u84 84),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1761,Z6813,Z1761,Z1761⟩,⟨Z2662,Z7459,Z2662,Z2662⟩,Z3805⟩⟩,⟨⟨⟨Z88,Z4212,Z88,Z88⟩,⟨Z1083,(R Z5392 u90 90),Z1083,Z1083⟩,⟨(R Z1973 u118 118),Z6985,(R Z1973 u118 118),(R Z1973 u118 118)⟩,⟨(R u121 Z3048 121),(R Z7690 u28 28),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u71 Z328 71),(R (R Z4908 u20 20) u84 84),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1360,(R Z5562 u117 117),Z1360,Z1360⟩,⟨(R u110 Z2167 110),Z7138,(R u110 Z2167 110),(R u110 Z2167 110)⟩,⟨Z3446,(R (R Z7814 u55 55) u108 108),Z3446,Z3446⟩⟩,⟨⟨(R (R u76 (R Z596 u75 75) 76) u108 108),(R (R Z5096 u20 20) u84 84),(R (R u76 (R Z596 u75 75) 76) u108 108),(R (R u76 (R Z596 u75 75) 76) u108 108)⟩,⟨Z1649,(R Z5775 u117 117),Z1649,Z1649⟩,⟨(R u110 Z2495 110),(R (R Z7292 u55 55) u75 75),(R u110 Z2495 110),(R u110 Z2495 110)⟩,Z3649⟩,⟨⟨(R u76 Z802 76),Z5227,(R u76 Z802 76),(R u76 Z802 76)⟩,⟨Z1814,(R Z6865 u108 108),Z1814,Z1814⟩,⟨Z2700,(R Z7488 u55 55),Z2700,Z2700⟩,Z3859⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3885,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z873,Z5290,Z873,Z873⟩,⟨Z1837,Z6896,Z1837,Z1837⟩,⟨(R u62 Z2792 62),Z7558,(R u62 Z2792 62),(R u62 Z2792 62)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z4330,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u7 Z1143 7),Z5436,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2035,Z7022,Z2035,Z2035⟩,⟨Z3317,(R (R Z7729 u55 55) u108 108),Z3317,Z3317⟩⟩,⟨⟨(R u71 Z364 71),(R Z4987 u117 117),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R (R Z1469 u30 30) u61 61),Z5636,(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨Z2295,(R Z7173 u75 75),Z2295,Z2295⟩,⟨Z3505,(R Z7847 u55 55),Z3505,Z3505⟩⟩,⟨⟨Z654,(R (R Z5128 u20 20) u84 84),Z654,Z654⟩,⟨Z1706,(R Z6409 u28 28),Z1706,Z1706⟩,⟨Z2585,Z7346,Z2585,Z2585⟩,Z3729⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R Z4130 u20 20) u84 84),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z940 u20 20),(R (R Z5323 u90 90) u117 117),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R Z1869 u108 108),Z6923,(R Z1869 u108 108),(R Z1869 u108 108)⟩,⟨(R u57 Z2936 57),(R Z7595 u28 28),(R u57 Z2936 57),(R u57 Z2936 57)⟩⟩,⟨⟨Z290,Z4523,Z290,Z290⟩,⟨(R u56 Z1202 56),(R Z5469 u117 117),(R u56 Z1202 56),(R u56 Z1202 56)⟩,⟨(R Z2079 u120 120),Z7056,(R Z2079 u120 120),(R Z2079 u120 120)⟩,⟨Z3355,(R Z7761 u28 28),Z3355,Z3355⟩⟩,⟨⟨(R u65 Z431 65),(R (R Z5059 u20 20) u84 84),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u63 Z1560 63),(R Z5703 u117 117),(R u63 Z1560 63),(R u63 Z1560 63)⟩,⟨(R u126 (R u110 Z2386 110) 126),(R Z7243 u75 75),(R u126 (R u110 Z2386 110) 126),(R u126 (R u110 Z2386 110) 126)⟩,Z3569⟩,⟨⟨(R u7 Z707 7),(R (R Z5155 u20 20) u84 84),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1741,(R Z6759 u75 75),Z1741,Z1741⟩,⟨Z2646,(R Z7413 u28 28),Z2646,Z2646⟩,Z3760⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z4166 u20 20) u84 84),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1051,(R Z5366 u90 90),Z1051,Z1051⟩,⟨Z1943,Z6964,Z1943,Z1943⟩,⟨(R u62 (R u57 Z2970 57) 62),Z7634,(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨(R u7 Z315 7),Z4643,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u121 Z1276 121),Z5511,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u121 (R u107 Z2125 107) 121),Z7100,(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,⟨Z3413,(R Z7796 u55 55),Z3413,Z3413⟩⟩,⟨⟨(R Z514 u12 12),(R (R (R Z5081 u20 20) u84 84) u90 90),(R Z514 u12 12),(R Z514 u12 12)⟩,⟨(R Z1602 u127 127),Z5741,(R Z1602 u127 127),(R Z1602 u127 127)⟩,⟨Z2454,(R Z7273 u75 75),Z2454,Z2454⟩,Z3618⟩,⟨⟨Z758,(R Z5197 u90 90),Z758,Z758⟩,⟨Z1765,(R Z6841 u28 28),Z1765,Z1765⟩,⟨Z2666,(R Z7464 u108 108),Z2666,Z2666⟩,Z3823⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4240 u117 117),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R Z1100 u30 30),(R Z5398 u90 90),(R Z1100 u30 30),(R Z1100 u30 30)⟩,⟨(R u7 Z1986 7),(R Z6992 u28 28),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨Z3071,Z7699,Z3071,Z3071⟩⟩,⟨⟨(R u71 Z332 71),(R (R Z4915 u20 20) u84 84),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1369,Z5587,Z1369,Z1369⟩,⟨(R u107 Z2226 107),Z7145,(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨Z3455,(R Z7823 u108 108),Z3455,Z3455⟩⟩,⟨⟨Z620,(R (R Z5102 u20 20) u84 84),Z620,Z620⟩,⟨(R (R Z1658 u94 94) u128 128),Z5818,(R (R Z1658 u94 94) u128 128),(R (R Z1658 u94 94) u128 128)⟩,⟨(R u57 Z2512 57),Z7299,(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3670⟩,⟨⟨(R u1 Z814 1),(R Z5254 u117 117),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1821,Z6875,Z1821,Z1821⟩,⟨(R (R Z2718 u84 84) u120 120),(R Z7502 u28 28),(R (R Z2718 u84 84) u120 120),(R (R Z2718 u84 84) u120 120)⟩,Z3863⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z4051 u20 20) u84 84),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z897,(R Z5299 u117 117),Z897,Z897⟩,⟨Z1848,(R Z6900 u55 55),Z1848,Z1848⟩,⟨(R (R (R Z2875 u117 117) u120 120) u127 127),(R Z7568 u28 28),(R (R (R Z2875 u117 117) u120 120) u127 127),(R (R (R Z2875 u117 117) u120 120) u127 127)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z4379,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u71 Z1163 71),Z5447,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u56 Z2044 56),Z7029,(R u56 Z2044 56),(R u56 Z2044 56)⟩,⟨Z3322,(R Z7735 u28 28),Z3322,Z3322⟩⟩,⟨⟨(R u71 Z368 71),Z5007,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1484,Z5656,Z1484,Z1484⟩,⟨(R (R Z2319 u46 46) u61 61),(R Z7197 u75 75),(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,Z3524⟩,⟨⟨(R (R Z676 u30 30) u46 46),(R (R Z5136 u20 20) u84 84),(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨Z1718,Z6716,Z1718,Z1718⟩,⟨Z2596,Z7365,Z2596,Z2596⟩,Z3737⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z4137 u20 20) u84 84),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z958,(R Z5341 u90 90),Z958,Z958⟩,⟨Z1879,Z6927,Z1879,Z1879⟩,⟨(R u57 Z2945 57),(R Z7608 u108 108),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨Z296,Z4528,Z296,Z296⟩,⟨(R Z1229 u84 84),Z5483,(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨Z2083,Z7063,Z2083,Z2083⟩,⟨Z3373,Z7771,Z3373,Z3373⟩⟩,⟨⟨Z450,(R (R Z5065 u20 20) u84 84),Z450,Z450⟩,⟨(R u63 Z1571 63),(R Z5713 u117 117),(R u63 Z1571 63),(R u63 Z1571 63)⟩,⟨(R u126 (R u110 Z2393 110) 126),(R (R Z7255 u28 28) u75 75),(R u126 (R u110 Z2393 110) 126),(R u126 (R u110 Z2393 110) 126)⟩,Z3589⟩,⟨⟨(R u7 Z716 7),(R (R (R Z5168 u20 20) u84 84) u117 117),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1752,Z6772,Z1752,Z1752⟩,⟨Z2652,Z7439,Z2652,Z2652⟩,Z3776⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z4172 u20 20) u84 84),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z1072 u117 117),(R Z5371 u90 90),(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨(R Z1950 u46 46),(R Z6970 u55 55),(R Z1950 u46 46),(R Z1950 u46 46)⟩,⟨(R u63 (R u57 Z3019 57) 63),(R Z7646 u28 28),(R u63 (R u57 Z3019 57) 63),(R u63 (R u57 Z3019 57) 63)⟩⟩,⟨⟨(R u71 Z319 71),Z4666,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R Z1282 u90 90),Z5521,(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2138,(R Z7114 u108 108),Z2138,Z2138⟩,⟨Z3424,Z7801,Z3424,Z3424⟩⟩,⟨⟨(R Z519 u43 43),(R (R (R Z5086 u20 20) u84 84) u90 90),(R Z519 u43 43),(R Z519 u43 43)⟩,⟨Z1606,Z5761,Z1606,Z1606⟩,⟨Z2472,(R Z7281 u75 75),Z2472,Z2472⟩,Z3633⟩,⟨⟨(R Z783 u12 12),(R (R Z5204 u90 90) u117 117),(R Z783 u12 12),(R Z783 u12 12)⟩,⟨(R Z1789 u43 43),(R Z6852 u108 108),(R Z1789 u43 43),(R Z1789 u43 43)⟩,⟨(R u56 Z2672 56),Z7472,(R u56 Z2672 56),(R u56 Z2672 56)⟩,Z3829⟩⟩,⟨⟨⟨Z141,(R Z4276 u90 90),Z141,Z141⟩,⟨Z1108,(R Z5406 u90 90),Z1108,Z1108⟩,⟨(R u71 Z2007 71),Z7002,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R (R Z3094 u28 28) u64 64),(R Z7708 u108 108),(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩⟩,⟨⟨(R u7 Z336 7),Z4932,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R Z1388 u75 75),Z5601,(R Z1388 u75 75),(R Z1388 u75 75)⟩,⟨(R (R u107 (R Z2238 u75 75) 107) u108 108),(R Z7154 u108 108),(R (R u107 (R Z2238 u75 75) 107) u108 108),(R (R u107 (R Z2238 u75 75) 107) u108 108)⟩,⟨Z3470,(R Z7827 u108 108),Z3470,Z3470⟩⟩,⟨⟨Z628,(R (R Z5110 u20 20) u84 84),Z628,Z628⟩,⟨(R u1 Z1668 1),(R Z5828 u117 117),(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨(R u57 Z2525 57),Z7308,(R u57 Z2525 57),(R u57 Z2525 57)⟩,Z3689⟩,⟨⟨(R u1 Z827 1),Z5261,(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1825,(R Z6884 u75 75),Z1825,Z1825⟩,⟨(R (R Z2741 u55 55) u61 61),(R Z7512 u28 28),(R (R Z2741 u55 55) u61 61),(R (R Z2741 u55 55) u61 61)⟩,Z3873⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4091,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z913 u84 84),(R Z5313 u90 90),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1856,(R Z6911 u75 75),Z1856,Z1856⟩,⟨(R u56 Z2897 56),(R Z7584 u108 108),(R u56 Z2897 56),(R u56 Z2897 56)⟩⟩,⟨⟨Z263,Z4416,Z263,Z263⟩,⟨(R u71 Z1171 71),Z5457,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2058,(R Z7042 u75 75),Z2058,Z2058⟩,⟨Z3328,(R Z7742 u28 28),Z3328,Z3328⟩⟩,⟨⟨Z387,Z5029,Z387,Z387⟩,⟨(R (R Z1495 u94 94) u125 125),Z5665,(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,⟨Z2334,(R Z7210 u75 75),Z2334,Z2334⟩,Z3534⟩,⟨⟨Z683,(R (R Z5142 u20 20) u84 84),Z683,Z683⟩,⟨Z1729,Z6732,Z1729,Z1729⟩,⟨(R Z2610 u122 122),(R Z7388 u108 108),(R Z2610 u122 122),(R Z2610 u122 122)⟩,Z3750⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z4144 u20 20) u84 84),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z967 u84 84),(R Z5352 u90 90),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R Z1921 u117 117),Z6937,(R Z1921 u117 117),(R Z1921 u117 117)⟩,⟨(R u121 Z2955 121),Z7618,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u7 Z303 7),Z4562,(R u7 Z303 7),(R u7 Z303 7)⟩,⟨(R (R Z1234 u84 84) u120 120),(R Z5490 u117 117),(R (R Z1234 u84 84) u120 120),(R (R Z1234 u84 84) u120 120)⟩,⟨(R u57 Z2100 57),Z7073,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨Z3380,(R Z7778 u108 108),Z3380,Z3380⟩⟩,⟨⟨(R Z462 u12 12),(R (R Z5071 u20 20) u84 84),(R Z462 u12 12),(R Z462 u12 12)⟩,⟨Z1581,Z5727,Z1581,Z1581⟩,⟨(R u63 Z2404 63),(R Z7260 u75 75),(R u63 Z2404 63),(R u63 Z2404 63)⟩,Z3595⟩,⟨⟨(R u7 Z723 7),(R (R (R Z5174 u20 20) u84 84) u117 117),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1757,Z6795,Z1757,Z1757⟩,⟨Z2658,Z7454,Z2658,Z2658⟩,Z3794⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4191 u90 90),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1076,(R (R Z5378 u90 90) u117 117),Z1076,Z1076⟩,⟨(R u110 Z1961 110),(R Z6978 u108 108),(R u110 Z1961 110),(R u110 Z1961 110)⟩,⟨(R u63 (R u57 Z3031 57) 63),(R Z7678 u108 108),(R u63 (R u57 Z3031 57) 63),(R u63 (R u57 Z3031 57) 63)⟩⟩,⟨⟨(R u71 Z324 71),(R Z4716 u117 117),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R (R Z1314 u28 28) u30 30),Z5543,(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,⟨(R Z2157 u46 46),(R Z7124 u108 108),(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨Z3430,Z7810,Z3430,Z3430⟩⟩,⟨⟨(R u76 Z589 76),(R (R Z5091 u20 20) u84 84),(R u76 Z589 76),(R u76 Z589 76)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),Z5766,(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R (R Z2480 u46 46) u64 64),(R (R Z7286 u55 55) u75 75),(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,Z3642⟩,⟨⟨(R u76 Z795 76),Z5216,(R u76 Z795 76),(R u76 Z795 76)⟩,⟨(R u107 Z1796 107),(R Z6859 u108 108),(R u107 Z1796 107),(R u107 Z1796 107)⟩,⟨(R u56 Z2683 56),Z7481,(R u56 Z2683 56),(R u56 Z2683 56)⟩,Z3835⟩⟩,⟨⟨⟨(R (R Z165 u12 12) u20 20),(R Z4306 u90 90),(R (R Z165 u12 12) u20 20),(R (R Z165 u12 12) u20 20)⟩,⟨(R (R Z1126 u94 94) u118 118),Z5421,(R (R Z1126 u94 94) u118 118),(R (R Z1126 u94 94) u118 118)⟩,⟨(R u71 Z2016 71),Z7011,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R (R (R Z3120 u108 108) u122 122) u128 128),Z7716,(R (R (R Z3120 u108 108) u122 122) u128 128),(R (R (R Z3120 u108 108) u122 122) u128 128)⟩⟩,⟨⟨(R u7 Z340 7),(R Z4950 u90 90),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R Z1392 u75 75),Z5610,(R Z1392 u75 75),(R Z1392 u75 75)⟩,⟨Z2253,(R Z7162 u55 55),Z2253,Z2253⟩,⟨Z3488,(R Z7832 u55 55),Z3488,Z3488⟩⟩,⟨⟨Z644,(R (R Z5117 u20 20) u84 84),Z644,Z644⟩,⟨(R u65 Z1692 65),(R Z5839 u117 117),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u121 Z2547 121),(R Z7322 u28 28),(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3696⟩,⟨⟨(R u65 Z847 65),Z5269,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1829,Z6888,Z1829,Z1829⟩,⟨(R u62 Z2777 62),(R Z7518 u108 108),(R u62 Z2777 62),(R u62 Z2777 62)⟩,Z3877⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3882,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u65 Z856 65),Z5285,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1834,Z6893,Z1834,Z1834⟩,⟨(R u62 (R u56 Z2787 56) 62),Z7547,(R u62 (R u56 Z2787 56) 62),(R u62 (R u56 Z2787 56) 62)⟩⟩,⟨⟨(R Z190 u84 84),Z4322,(R Z190 u84 84),(R Z190 u84 84)⟩,⟨(R u7 Z1135 7),Z5429,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u71 Z2023 71),Z7019,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R (R u63 (R (R Z3233 u55 55) u61 61) 63) u64 64),Z7724,(R (R u63 (R (R Z3233 u55 55) u61 61) 63) u64 64),(R (R u63 (R (R Z3233 u55 55) u61 61) 63) u64 64)⟩⟩,⟨⟨(R u71 Z361 71),Z4966,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R (R Z1442 u84 84) u90 90),(R Z5628 u117 117),(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨(R (R Z2266 u12 12) u43 43),(R Z7168 u108 108),(R (R Z2266 u12 12) u43 43),(R (R Z2266 u12 12) u43 43)⟩,⟨Z3500,(R Z7844 u108 108),Z3500,Z3500⟩⟩,⟨⟨Z651,(R (R (R Z5123 u20 20) u84 84) u117 117),Z651,Z651⟩,⟨(R u65 Z1701 65),Z6029,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2579,Z7340,Z2579,Z2579⟩,Z3715⟩⟩,⟨⟨⟨(R u65 Z25 65),(R (R Z4124 u20 20) u84 84),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z928,(R Z5319 u90 90),Z928,Z928⟩,⟨(R Z1866 u108 108),Z6919,(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨(R (R u56 Z2904 56) u64 64),(R Z7592 u28 28),(R (R u56 Z2904 56) u64 64),(R (R u56 Z2904 56) u64 64)⟩⟩,⟨⟨Z271,(R Z4455 u117 117),Z271,Z271⟩,⟨(R u56 Z1186 56),Z5466,(R u56 Z1186 56),(R u56 Z1186 56)⟩,⟨Z2074,(R Z7051 u75 75),Z2074,Z2074⟩,⟨Z3351,(R (R Z7753 u28 28) u55 55),Z3351,Z3351⟩⟩,⟨⟨(R u65 Z421 65),(R Z5052 u117 117),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1553,Z5688,Z1553,Z1553⟩,⟨(R u126 (R u110 Z2380 110) 126),(R Z7239 u75 75),(R u126 (R u110 Z2380 110) 126),(R u126 (R u110 Z2380 110) 126)⟩,Z3564⟩,⟨⟨(R u110 Z696 110),(R (R Z5151 u20 20) u84 84),(R u110 Z696 110),(R u110 Z696 110)⟩,⟨Z1737,Z6745,Z1737,Z1737⟩,⟨(R Z2635 u55 55),Z7406,(R Z2635 u55 55),(R Z2635 u55 55)⟩,Z3757⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4161 u20 20) u84 84),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1032,(R Z5361 u90 90),Z1032,Z1032⟩,⟨Z1928,Z6950,Z1928,Z1928⟩,⟨(R u121 Z2963 121),(R Z7626 u55 55),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u7 Z309 7),(R Z4635 u117 117),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R u57 Z1245 57),(R Z5499 u117 117),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R u121 Z2119 121),(R Z7081 u55 55),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3388,Z7789,Z3388,Z3388⟩⟩,⟨⟨(R u76 Z479 76),(R (R (R Z5077 u20 20) u84 84) u90 90),(R u76 Z479 76),(R u76 Z479 76)⟩,⟨Z1591,(R Z5734 u117 117),Z1591,Z1591⟩,⟨(R u107 Z2434 107),(R Z7267 u75 75),(R u107 Z2434 107),(R u107 Z2434 107)⟩,Z3615⟩,⟨⟨(R u71 Z745 71),(R (R (R Z5183 u20 20) u84 84) u117 117),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1762,Z6822,Z1762,Z1762⟩,⟨Z2663,(R Z7460 u55 55),Z2663,Z2663⟩,Z3806⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4223,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1088,(R (R Z5393 u90 90) u117 117),Z1088,Z1088⟩,⟨Z1977,Z6987,Z1977,Z1977⟩,⟨(R u121 (R u107 Z3058 107) 121),(R Z7695 u28 28),(R u121 (R u107 Z3058 107) 121),(R u121 (R u107 Z3058 107) 121)⟩⟩,⟨⟨(R u71 Z329 71),(R (R Z4911 u20 20) u84 84),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R Z1363 u28 28),Z5564,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2171,Z7140,Z2171,Z2171⟩,⟨Z3449,(R Z7819 u108 108),Z3449,Z3449⟩⟩,⟨⟨(R (R u76 (R Z597 u75 75) 76) u108 108),(R (R Z5097 u20 20) u84 84),(R (R u76 (R Z597 u75 75) 76) u108 108),(R (R u76 (R Z597 u75 75) 76) u108 108)⟩,⟨(R (R Z1655 u94 94) u128 128),Z5777,(R (R Z1655 u94 94) u128 128),(R (R Z1655 u94 94) u128 128)⟩,⟨(R (R Z2505 u108 108) u128 128),Z7294,(R (R Z2505 u108 108) u128 128),(R (R Z2505 u108 108) u128 128)⟩,Z3651⟩,⟨⟨(R u76 Z803 76),Z5239,(R u76 Z803 76),(R u76 Z803 76)⟩,⟨Z1818,Z6867,Z1818,Z1818⟩,⟨Z2706,(R Z7491 u28 28),Z2706,Z2706⟩,Z3860⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3886,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z882,Z5292,Z882,Z882⟩,⟨Z1838,(R Z6897 u108 108),Z1838,Z1838⟩,⟨(R (R (R Z2872 u117 117) u120 120) u127 127),Z7559,(R (R (R Z2872 u117 117) u120 120) u127 127),(R (R (R Z2872 u117 117) u120 120) u127 127)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z4352,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u7 Z1146 7),Z5437,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u56 Z2038 56),(R Z7026 u55 55),(R u56 Z2038 56),(R u56 Z2038 56)⟩,⟨Z3318,(R Z7732 u55 55),Z3318,Z3318⟩⟩,⟨⟨(R u71 Z365 71),Z4989,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R (R Z1470 u30 30) u61 61),(R Z5639 u117 117),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨Z2310,(R Z7176 u75 75),Z2310,Z2310⟩,⟨Z3506,(R Z7848 u55 55),Z3506,Z3506⟩⟩,⟨⟨Z657,(R (R Z5132 u20 20) u84 84),Z657,Z657⟩,⟨Z1712,Z6513,Z1712,Z1712⟩,⟨Z2586,(R Z7349 u108 108),Z2586,Z2586⟩,Z3732⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R Z4132 u20 20) u84 84),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z942 u20 20),(R Z5325 u90 90),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨(R Z1870 u108 108),Z6924,(R Z1870 u108 108),(R Z1870 u108 108)⟩,⟨(R u57 Z2939 57),(R (R Z7596 u28 28) u55 55),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨Z293,Z4524,Z293,Z293⟩,⟨(R Z1203 u20 20),Z5471,(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R Z2080 u120 120),Z7059,(R Z2080 u120 120),(R Z2080 u120 120)⟩,⟨Z3357,(R (R Z7762 u28 28) u55 55),Z3357,Z3357⟩⟩,⟨⟨(R Z436 u75 75),(R (R Z5060 u20 20) u84 84),(R Z436 u75 75),(R Z436 u75 75)⟩,⟨(R u63 Z1562 63),Z5709,(R u63 Z1562 63),(R u63 Z1562 63)⟩,⟨(R u126 (R u110 Z2388 110) 126),(R (R Z7244 u75 75) u108 108),(R u126 (R u110 Z2388 110) 126),(R u126 (R u110 Z2388 110) 126)⟩,Z3570⟩,⟨⟨(R u7 Z710 7),(R (R Z5165 u20 20) u84 84),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1744,(R (R Z6760 u75 75) u108 108),Z1744,Z1744⟩,⟨Z2647,Z7416,Z2647,Z2647⟩,Z3762⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4168 u20 20) u84 84),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1054,(R Z5367 u90 90),Z1054,Z1054⟩,⟨(R Z1945 u46 46),Z6965,(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨(R u62 (R u57 Z2971 57) 62),Z7636,(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨(R u7 Z316 7),Z4644,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u121 Z1277 121),Z5514,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u121 Z2126 121),Z7102,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3415,Z7798,Z3415,Z3415⟩⟩,⟨⟨(R (R Z515 u12 12) u43 43),(R (R (R Z5082 u20 20) u84 84) u90 90),(R (R Z515 u12 12) u43 43),(R (R Z515 u12 12) u43 43)⟩,⟨(R Z1603 u127 127),(R Z5743 u117 117),(R Z1603 u127 127),(R Z1603 u127 127)⟩,⟨Z2459,(R (R Z7274 u75 75) u108 108),Z2459,Z2459⟩,Z3619⟩,⟨⟨Z774,(R Z5198 u90 90),Z774,Z774⟩,⟨Z1771,Z6848,Z1771,Z1771⟩,⟨(R u56 Z2667 56),Z7465,(R u56 Z2667 56),(R u56 Z2667 56)⟩,Z3826⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4248,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R Z1101 u30 30),(R (R Z5399 u90 90) u117 117),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨(R u7 Z1990 7),(R Z6993 u28 28),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z3079,(R Z7701 u108 108),Z3079,Z3079⟩⟩,⟨⟨(R u71 Z333 71),(R (R Z4916 u20 20) u84 84),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨Z1372,Z5588,Z1372,Z1372⟩,⟨(R u107 Z2232 107),Z7147,(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨Z3456,Z7824,Z3456,Z3456⟩⟩,⟨⟨Z621,(R (R Z5105 u20 20) u84 84),Z621,Z621⟩,⟨Z1659,(R Z5819 u117 117),Z1659,Z1659⟩,⟨(R u57 Z2515 57),Z7300,(R u57 Z2515 57),(R u57 Z2515 57)⟩,Z3671⟩,⟨⟨(R u1 Z817 1),Z5256,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1822,Z6876,Z1822,Z1822⟩,⟨Z2725,Z7503,Z2725,Z2725⟩,Z3864⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R Z4052 u20 20) u84 84),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z909,Z5301,Z909,Z909⟩,⟨Z1850,(R Z6901 u75 75),Z1850,Z1850⟩,⟨(R (R Z2876 u120 120) u127 127),(R Z7578 u28 28),(R (R Z2876 u120 120) u127 127),(R (R Z2876 u120 120) u127 127)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4407 u117 117),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u71 Z1165 71),Z5452,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u56 Z2047 56),(R (R Z7033 u55 55) u108 108),(R u56 Z2047 56),(R u56 Z2047 56)⟩,⟨Z3323,(R (R Z7737 u28 28) u108 108),Z3323,Z3323⟩⟩,⟨⟨(R u71 Z369 71),(R Z5008 u117 117),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨Z1485,(R Z5659 u117 117),Z1485,Z1485⟩,⟨(R (R Z2320 u46 46) u61 61),(R (R Z7198 u75 75) u108 108),(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,Z3527⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R (R Z5138 u20 20) u84 84),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨Z1723,Z6724,Z1723,Z1723⟩,⟨Z2602,Z7372,Z2602,Z2602⟩,Z3738⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z4138 u20 20) u84 84),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z961,(R Z5344 u90 90),Z961,Z961⟩,⟨Z1893,(R Z6928 u108 108),Z1893,Z1893⟩,⟨(R u57 Z2946 57),Z7613,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨Z297,(R Z4539 u117 117),Z297,Z297⟩,⟨(R (R Z1230 u84 84) u120 120),Z5486,(R (R Z1230 u84 84) u120 120),(R (R Z1230 u84 84) u120 120)⟩,⟨(R u57 Z2089 57),(R Z7064 u108 108),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3375,(R Z7772 u108 108),Z3375,Z3375⟩⟩,⟨⟨Z457,(R (R Z5066 u20 20) u84 84),Z457,Z457⟩,⟨(R u63 Z1572 63),Z5715,(R u63 Z1572 63),(R u63 Z1572 63)⟩,⟨(R u126 (R u110 Z2394 110) 126),(R (R (R Z7256 u28 28) u55 55) u75 75),(R u126 (R u110 Z2394 110) 126),(R u126 (R u110 Z2394 110) 126)⟩,Z3591⟩,⟨⟨(R u7 Z719 7),(R (R Z5170 u20 20) u84 84),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1753,Z6774,Z1753,Z1753⟩,⟨Z2655,(R Z7440 u108 108),Z2655,Z2655⟩,Z3778⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4182 u20 20) u84 84),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z1073 u117 117),(R Z5374 u90 90),(R Z1073 u117 117),(R Z1073 u117 117)⟩,⟨Z1951,(R Z6972 u28 28),Z1951,Z1951⟩,⟨(R u57 Z3020 57),Z7654,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u71 Z320 71),Z4667,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R (R Z1310 u28 28) u30 30),Z5522,(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨Z2140,Z7116,Z2140,Z2140⟩,⟨Z3425,Z7803,Z3425,Z3425⟩⟩,⟨⟨(R u76 Z583 76),(R (R Z5088 u20 20) u84 84),(R u76 Z583 76),(R u76 Z583 76)⟩,⟨Z1614,Z5762,Z1614,Z1614⟩,⟨(R (R Z2475 u46 46) u64 64),(R (R Z7283 u75 75) u108 108),(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,Z3635⟩,⟨⟨(R u76 Z785 76),(R Z5206 u90 90),(R u76 Z785 76),(R u76 Z785 76)⟩,⟨(R Z1790 u43 43),Z6856,(R Z1790 u43 43),(R Z1790 u43 43)⟩,⟨Z2674,Z7474,Z2674,Z2674⟩,Z3830⟩⟩,⟨⟨⟨(R (R Z162 u12 12) u20 20),(R Z4283 u90 90),(R (R Z162 u12 12) u20 20),(R (R Z162 u12 12) u20 20)⟩,⟨Z1114,(R (R Z5408 u90 90) u117 117),Z1114,Z1114⟩,⟨(R u71 Z2010 71),Z7003,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R (R Z3097 u28 28) u64 64),(R Z7711 u55 55),(R (R Z3097 u28 28) u64 64),(R (R Z3097 u28 28) u64 64)⟩⟩,⟨⟨(R u7 Z337 7),Z4935,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1389,Z5602,Z1389,Z1389⟩,⟨(R (R u107 (R Z2239 u75 75) 107) u108 108),Z7155,(R (R u107 (R Z2239 u75 75) 107) u108 108),(R (R u107 (R Z2239 u75 75) 107) u108 108)⟩,⟨Z3471,(R Z7828 u108 108),Z3471,Z3471⟩⟩,⟨⟨Z631,(R (R Z5113 u20 20) u84 84),Z631,Z631⟩,⟨(R u1 Z1672 1),Z5830,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u121 Z2535 121),Z7309,(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3690⟩,⟨⟨(R u65 Z840 65),Z5262,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1826,Z6885,Z1826,Z1826⟩,⟨(R (R Z2743 u55 55) u61 61),Z7513,(R (R Z2743 u55 55) u61 61),(R (R Z2743 u55 55) u61 61)⟩,Z3874⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4095,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R (R Z914 u84 84) u90 90),(R Z5314 u90 90),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨Z1857,(R Z6912 u75 75),Z1857,Z1857⟩,⟨(R (R u56 (R Z2899 u55 55) 56) u64 64),(R Z7588 u28 28),(R (R u56 (R Z2899 u55 55) 56) u64 64),(R (R u56 (R Z2899 u55 55) 56) u64 64)⟩⟩,⟨⟨Z267,Z4427,Z267,Z267⟩,⟨(R u71 Z1172 71),Z5458,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2061,(R Z7044 u75 75),Z2061,Z2061⟩,⟨Z3331,(R Z7743 u28 28),Z3331,Z3331⟩⟩,⟨⟨(R u1 Z389 1),Z5030,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R (R Z1496 u94 94) u125 125),(R Z5668 u117 117),(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,⟨Z2336,(R (R Z7217 u28 28) u75 75),Z2336,Z2336⟩,Z3545⟩,⟨⟨(R u110 Z685 110),(R (R (R Z5144 u20 20) u84 84) u117 117),(R u110 Z685 110),(R u110 Z685 110)⟩,⟨Z1730,Z6733,Z1730,Z1730⟩,⟨(R (R Z2611 u118 118) u122 122),Z7389,(R (R Z2611 u118 118) u122 122),(R (R Z2611 u118 118) u122 122)⟩,Z3752⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4148 u20 20) u84 84),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z968 u84 84),(R Z5353 u90 90),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨(R Z1922 u117 117),Z6938,(R Z1922 u117 117),(R Z1922 u117 117)⟩,⟨(R u121 Z2956 121),(R Z7622 u55 55),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u7 Z304 7),(R Z4575 u117 117),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1235,Z5492,Z1235,Z1235⟩,⟨(R u57 Z2102 57),Z7074,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨Z3382,Z7780,Z3382,Z3382⟩⟩,⟨⟨(R Z464 u12 12),(R (R (R Z5073 u20 20) u84 84) u90 90),(R Z464 u12 12),(R Z464 u12 12)⟩,⟨Z1582,(R Z5728 u117 117),Z1582,Z1582⟩,⟨(R u63 Z2409 63),(R (R Z7261 u75 75) u108 108),(R u63 Z2409 63),(R u63 Z2409 63)⟩,Z3596⟩,⟨⟨(R u7 Z725 7),(R (R Z5176 u20 20) u84 84),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1758,Z6801,Z1758,Z1758⟩,⟨Z2659,Z7456,Z2659,Z2659⟩,Z3795⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4195,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1077,(R Z5380 u90 90),Z1077,Z1077⟩,⟨Z1963,Z6980,Z1963,Z1963⟩,⟨(R u57 Z3033 57),Z7679,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u71 Z325 71),(R (R Z4904 u20 20) u84 84),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1341,Z5544,Z1341,Z1341⟩,⟨(R Z2159 u46 46),Z7126,(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨Z3441,(R Z7811 u55 55),Z3441,Z3441⟩⟩,⟨⟨(R u76 (R Z593 u75 75) 76),(R (R Z5092 u20 20) u84 84),(R u76 (R Z593 u75 75) 76),(R u76 (R Z593 u75 75) 76)⟩,⟨Z1637,Z5768,Z1637,Z1637⟩,⟨(R u110 Z2482 110),(R (R Z7287 u75 75) u108 108),(R u110 Z2482 110),(R u110 Z2482 110)⟩,Z3644⟩,⟨⟨(R u76 Z796 76),Z5217,(R u76 Z796 76),(R u76 Z796 76)⟩,⟨(R u107 Z1799 107),Z6860,(R u107 Z1799 107),(R u107 Z1799 107)⟩,⟨(R Z2690 u20 20),(R Z7484 u108 108),(R Z2690 u20 20),(R Z2690 u20 20)⟩,Z3837⟩⟩,⟨⟨⟨(R (R Z166 u12 12) u20 20),(R Z4307 u90 90),(R (R Z166 u12 12) u20 20),(R (R Z166 u12 12) u20 20)⟩,⟨(R (R Z1127 u94 94) u118 118),Z5423,(R (R Z1127 u94 94) u118 118),(R (R Z1127 u94 94) u118 118)⟩,⟨(R u71 Z2018 71),(R Z7012 u108 108),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R (R Z3121 u108 108) u122 122),(R Z7717 u55 55),(R (R Z3121 u108 108) u122 122),(R (R Z3121 u108 108) u122 122)⟩⟩,⟨⟨(R u7 Z341 7),Z4952,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R Z1393 u75 75),Z5611,(R Z1393 u75 75),(R Z1393 u75 75)⟩,⟨Z2254,(R Z7163 u108 108),Z2254,Z2254⟩,⟨Z3489,Z7835,Z3489,Z3489⟩⟩,⟨⟨Z646,(R (R Z5119 u20 20) u84 84),Z646,Z646⟩,⟨(R u65 Z1694 65),Z5841,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u121 Z2548 121),(R Z7333 u28 28),(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3708⟩,⟨⟨(R u65 Z849 65),Z5270,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1830,Z6889,Z1830,Z1830⟩,⟨(R u62 Z2780 62),Z7520,(R u62 Z2780 62),(R u62 Z2780 62)⟩,Z3878⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3883,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z859,Z5286,Z859,Z859⟩,⟨Z1835,Z6894,Z1835,Z1835⟩,⟨(R u62 Z2789 62),(R Z7548 u108 108),(R u62 Z2789 62),(R u62 Z2789 62)⟩⟩,⟨⟨Z194,Z4327,Z194,Z194⟩,⟨(R u7 Z1137 7),Z5432,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2030,Z7020,Z2030,Z2030⟩,⟨(R (R u63 (R Z3234 u61 61) 63) u64 64),Z7725,(R (R u63 (R Z3234 u61 61) 63) u64 64),(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩⟩,⟨⟨(R u71 Z362 71),Z4977,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1447,Z5630,Z1447,Z1447⟩,⟨(R (R Z2267 u12 12) u43 43),(R (R Z7169 u55 55) u108 108),(R (R Z2267 u12 12) u43 43),(R (R Z2267 u12 12) u43 43)⟩,⟨Z3501,(R (R Z7845 u55 55) u108 108),Z3501,Z3501⟩⟩,⟨⟨Z652,(R (R Z5125 u20 20) u84 84),Z652,Z652⟩,⟨(R u65 Z1703 65),Z6081,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2581,Z7341,Z2581,Z2581⟩,Z3725⟩⟩,⟨⟨⟨(R u65 Z26 65),(R (R (R Z4125 u20 20) u84 84) u90 90),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z935,(R Z5320 u90 90),Z935,Z935⟩,⟨Z1867,Z6920,Z1867,Z1867⟩,⟨(R u57 Z2933 57),(R (R Z7593 u28 28) u108 108),(R u57 Z2933 57),(R u57 Z2933 57)⟩⟩,⟨⟨Z287,Z4469,Z287,Z287⟩,⟨(R u56 Z1197 56),Z5467,(R u56 Z1197 56),(R u56 Z1197 56)⟩,⟨(R Z2077 u120 120),(R (R Z7052 u55 55) u75 75),(R Z2077 u120 120),(R Z2077 u120 120)⟩,⟨Z3352,(R Z7754 u28 28),Z3352,Z3352⟩⟩,⟨⟨(R u65 Z422 65),(R (R (R Z5057 u20 20) u84 84) u90 90),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u63 Z1557 63),(R Z5689 u117 117),(R u63 Z1557 63),(R u63 Z1557 63)⟩,⟨(R u126 (R u110 Z2382 110) 126),(R Z7240 u75 75),(R u126 (R u110 Z2382 110) 126),(R u126 (R u110 Z2382 110) 126)⟩,Z3566⟩,⟨⟨(R Z699 u94 94),(R (R Z5152 u20 20) u84 84),(R Z699 u94 94),(R Z699 u94 94)⟩,⟨Z1738,(R Z6756 u75 75),Z1738,Z1738⟩,⟨Z2642,(R Z7407 u108 108),Z2642,Z2642⟩,Z3758⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z4162 u20 20) u84 84),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1044,(R Z5363 u90 90),Z1044,Z1044⟩,⟨Z1931,Z6957,Z1931,Z1931⟩,⟨(R (R (R u121 Z2964 121) u122 122) u125 125),(R Z7632 u55 55),(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R (R u121 Z2964 121) u122 122) u125 125)⟩⟩,⟨⟨(R u7 Z310 7),Z4641,(R u7 Z310 7),(R u7 Z310 7)⟩,⟨(R u57 Z1248 57),(R Z5504 u117 117),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u121 (R u107 Z2121 107) 121),Z7090,(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,⟨Z3390,(R Z7792 u108 108),Z3390,Z3390⟩⟩,⟨⟨(R u76 Z481 76),(R (R (R Z5078 u20 20) u84 84) u90 90),(R u76 Z481 76),(R u76 Z481 76)⟩,⟨Z1600,Z5736,Z1600,Z1600⟩,⟨(R u107 Z2440 107),(R (R Z7268 u75 75) u108 108),(R u107 Z2440 107),(R u107 Z2440 107)⟩,Z3616⟩,⟨⟨(R u71 Z746 71),(R (R Z5185 u20 20) u84 84),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1763,Z6832,Z1763,Z1763⟩,⟨Z2664,Z7461,Z2664,Z2664⟩,Z3808⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4227,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1089,(R Z5395 u90 90),Z1089,Z1089⟩,⟨(R u7 Z1981 7),(R Z6988 u108 108),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u121 Z3059 121),(R (R Z7696 u28 28) u55 55),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u71 Z330 71),(R (R Z4913 u20 20) u84 84),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R Z1364 u28 28),Z5575,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u110 Z2180 110),(R Z7141 u108 108),(R u110 Z2180 110),(R u110 Z2180 110)⟩,⟨Z3451,Z7821,Z3451,Z3451⟩⟩,⟨⟨Z599,(R (R (R Z5098 u20 20) u84 84) u117 117),Z599,Z599⟩,⟨(R (R Z1656 u94 94) u128 128),(R Z5784 u117 117),(R (R Z1656 u94 94) u128 128),(R (R Z1656 u94 94) u128 128)⟩,⟨Z2507,Z7295,Z2507,Z2507⟩,Z3661⟩,⟨⟨Z808,Z5247,Z808,Z808⟩,⟨Z1819,Z6869,Z1819,Z1819⟩,⟨(R (R Z2715 u84 84) u120 120),Z7494,(R (R Z2715 u84 84) u120 120),(R (R Z2715 u84 84) u120 120)⟩,Z3861⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R (R Z3903 u20 20) u84 84),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R Z885 u20 20),(R Z5294 u117 117),(R Z885 u20 20),(R Z885 u20 20)⟩,⟨Z1845,Z6898,Z1845,Z1845⟩,⟨(R (R (R Z2873 u117 117) u120 120) u127 127),(R Z7560 u55 55),(R (R (R Z2873 u117 117) u120 120) u127 127),(R (R (R Z2873 u117 117) u120 120) u127 127)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z4362,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u71 Z1158 71),Z5441,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2041,(R Z7027 u108 108),Z2041,Z2041⟩,⟨Z3319,(R Z7733 u28 28),Z3319,Z3319⟩⟩,⟨⟨(R u71 Z366 71),Z4992,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R (R Z1471 u30 30) u61 61),Z5653,(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨(R (R Z2316 u46 46) u61 61),(R Z7186 u75 75),(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3517,(R Z7849 u108 108),Z3517,Z3517⟩⟩,⟨⟨Z663,(R (R Z5133 u20 20) u84 84),Z663,Z663⟩,⟨Z1713,Z6713,Z1713,Z1713⟩,⟨Z2589,(R Z7353 u28 28),Z2589,Z2589⟩,Z3733⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z4135 u20 20) u84 84),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z943,(R Z5327 u90 90),Z943,Z943⟩,⟨Z1871,Z6925,Z1871,Z1871⟩,⟨(R u57 Z2940 57),Z7600,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨Z294,Z4526,Z294,Z294⟩,⟨Z1210,Z5481,Z1210,Z1210⟩,⟨(R Z2081 u120 120),Z7060,(R Z2081 u120 120),(R Z2081 u120 120)⟩,⟨Z3359,(R (R Z7768 u28 28) u55 55),Z3359,Z3359⟩⟩,⟨⟨Z440,(R (R Z5061 u20 20) u84 84),Z440,Z440⟩,⟨(R u63 Z1563 63),Z5710,(R u63 Z1563 63),(R u63 Z1563 63)⟩,⟨(R u126 (R u110 Z2390 110) 126),(R Z7246 u75 75),(R u126 (R u110 Z2390 110) 126),(R u126 (R u110 Z2390 110) 126)⟩,Z3572⟩,⟨⟨(R u7 Z713 7),(R (R Z5166 u20 20) u84 84),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1746,Z6764,Z1746,Z1746⟩,⟨Z2649,Z7418,Z2649,Z2649⟩,Z3763⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4170 u20 20) u84 84),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1060,(R Z5368 u90 90),Z1060,Z1060⟩,⟨(R Z1948 u46 46),Z6966,(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨(R u62 (R u57 Z2972 57) 62),Z7641,(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩⟩,⟨⟨(R u7 Z317 7),(R Z4659 u117 117),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u121 Z1279 121),Z5515,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u121 Z2128 121),(R Z7103 u108 108),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3420,(R Z7799 u108 108),Z3420,Z3420⟩⟩,⟨⟨(R (R Z517 u12 12) u43 43),(R (R (R Z5083 u20 20) u84 84) u90 90),(R (R Z517 u12 12) u43 43),(R (R Z517 u12 12) u43 43)⟩,⟨(R Z1604 u127 127),Z5745,(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨Z2461,(R Z7276 u75 75),Z2461,Z2461⟩,Z3620⟩,⟨⟨(R Z779 u12 12),(R Z5200 u90 90),(R Z779 u12 12),(R Z779 u12 12)⟩,⟨(R Z1787 u43 43),Z6849,(R Z1787 u43 43),(R Z1787 u43 43)⟩,⟨Z2668,Z7469,Z2668,Z2668⟩,Z3827⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4272 u90 90),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1103,(R Z5401 u90 90),Z1103,Z1103⟩,⟨(R u7 Z1992 7),(R Z6995 u28 28),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R Z3092 u64 64),(R Z7704 u55 55),(R Z3092 u64 64),(R Z3092 u64 64)⟩⟩,⟨⟨Z334,(R (R (R Z4917 u20 20) u84 84) u117 117),Z334,Z334⟩,⟨Z1376,Z5591,Z1376,Z1376⟩,⟨(R (R u107 Z2236 107) u108 108),(R Z7148 u108 108),(R (R u107 Z2236 107) u108 108),(R (R u107 Z2236 107) u108 108)⟩,⟨Z3458,Z7825,Z3458,Z3458⟩⟩,⟨⟨Z625,(R (R Z5107 u20 20) u84 84),Z625,Z625⟩,⟨(R u1 Z1663 1),Z5821,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u57 Z2518 57),Z7302,(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3675⟩,⟨⟨(R u1 Z823 1),Z5258,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1823,(R Z6877 u55 55),Z1823,Z1823⟩,⟨Z2738,Z7505,Z2738,Z2738⟩,Z3866⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4079,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R (R Z911 u84 84) u90 90),Z5305,(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z1851,(R Z6909 u75 75),Z1851,Z1851⟩,⟨(R (R Z2877 u117 117) u127 127),Z7581,(R (R Z2877 u117 117) u127 127),(R (R Z2877 u117 117) u127 127)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4408 u117 117),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u71 Z1167 71),Z5454,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2052,(R Z7036 u55 55),Z2052,Z2052⟩,⟨Z3325,(R Z7739 u28 28),Z3325,Z3325⟩⟩,⟨⟨(R u71 Z370 71),Z5010,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1487,Z5661,Z1487,Z1487⟩,⟨(R u110 Z2325 110),(R (R Z7201 u55 55) u75 75),(R u110 Z2325 110),(R u110 Z2325 110)⟩,Z3528⟩,⟨⟨Z679,(R (R Z5140 u20 20) u84 84),Z679,Z679⟩,⟨Z1724,Z6725,Z1724,Z1724⟩,⟨(R (R Z2607 u118 118) u122 122),Z7381,(R (R Z2607 u118 118) u122 122),(R (R Z2607 u118 118) u122 122)⟩,Z3739⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z4139 u20 20) u84 84),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z964 u84 84),(R Z5346 u90 90),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1919,(R Z6931 u55 55),Z1919,Z1919⟩,⟨(R u57 Z2947 57),(R Z7614 u108 108),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z298,(R Z4540 u117 117),Z298,Z298⟩,⟨(R (R Z1231 u84 84) u120 120),Z5488,(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,⟨(R u57 Z2091 57),Z7066,(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨Z3376,(R Z7775 u55 55),Z3376,Z3376⟩⟩,⟨⟨Z459,(R (R Z5067 u20 20) u84 84),Z459,Z459⟩,⟨Z1574,Z5725,Z1574,Z1574⟩,⟨(R u110 Z2396 110),(R Z7257 u75 75),(R u110 Z2396 110),(R u110 Z2396 110)⟩,Z3593⟩,⟨⟨(R u7 Z720 7),(R (R Z5172 u20 20) u84 84),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1754,Z6786,Z1754,Z1754⟩,⟨Z2656,(R Z7443 u55 55),Z2656,Z2656⟩,Z3780⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4183 u20 20) u84 84),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z1074 u117 117),(R Z5375 u90 90),(R Z1074 u117 117),(R Z1074 u117 117)⟩,⟨Z1954,Z6973,Z1954,Z1954⟩,⟨(R u57 Z3022 57),Z7671,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u71 Z321 71),Z4688,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R (R Z1311 u28 28) u30 30),Z5525,(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨Z2145,Z7121,Z2145,Z2145⟩,⟨Z3427,(R Z7808 u108 108),Z3427,Z3427⟩⟩,⟨⟨(R u76 Z584 76),(R (R Z5089 u20 20) u84 84),(R u76 Z584 76),(R u76 Z584 76)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z5763,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R (R Z2477 u46 46) u64 64),(R Z7284 u75 75),(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,Z3637⟩,⟨⟨(R u76 Z790 76),Z5212,(R u76 Z790 76),(R u76 Z790 76)⟩,⟨(R Z1791 u43 43),Z6857,(R Z1791 u43 43),(R Z1791 u43 43)⟩,⟨(R u56 Z2677 56),(R Z7479 u108 108),(R u56 Z2677 56),(R u56 Z2677 56)⟩,Z3831⟩⟩,⟨⟨⟨(R Z163 u12 12),(R Z4284 u90 90),(R Z163 u12 12),(R Z163 u12 12)⟩,⟨(R (R Z1124 u94 94) u118 118),(R (R Z5413 u90 90) u117 117),(R (R Z1124 u94 94) u118 118),(R (R Z1124 u94 94) u118 118)⟩,⟨(R u71 Z2012 71),Z7004,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨Z3106,Z7713,Z3106,Z3106⟩⟩,⟨⟨(R u7 Z338 7),(R Z4941 u90 90),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R Z1390 u75 75),(R Z5604 u117 117),(R Z1390 u75 75),(R Z1390 u75 75)⟩,⟨(R (R u107 (R Z2240 u75 75) 107) u108 108),Z7156,(R (R u107 (R Z2240 u75 75) 107) u108 108),(R (R u107 (R Z2240 u75 75) 107) u108 108)⟩,⟨Z3472,(R (R Z7829 u55 55) u108 108),Z3472,Z3472⟩⟩,⟨⟨Z635,(R (R Z5115 u20 20) u84 84),Z635,Z635⟩,⟨(R u1 Z1675 1),(R Z5833 u117 117),(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨(R u121 Z2541 121),Z7313,(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3691⟩,⟨⟨(R u65 Z843 65),(R Z5264 u117 117),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1827,Z6886,Z1827,Z1827⟩,⟨(R Z2744 u61 61),Z7515,(R Z2744 u61 61),(R Z2744 u61 61)⟩,Z3875⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4107 u117 117),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z915 u90 90),(R Z5315 u90 90),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨Z1860,(R (R Z6913 u75 75) u108 108),Z1860,Z1860⟩,⟨(R (R u56 (R Z2900 u55 55) 56) u64 64),(R Z7589 u28 28),(R (R u56 (R Z2900 u55 55) 56) u64 64),(R (R u56 (R Z2900 u55 55) 56) u64 64)⟩⟩,⟨⟨Z268,Z4430,Z268,Z268⟩,⟨(R u71 Z1174 71),Z5459,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2067,(R Z7046 u75 75),Z2067,Z2067⟩,⟨Z3333,(R Z7749 u28 28),Z3333,Z3333⟩⟩,⟨⟨(R u1 Z392 1),(R Z5032 u117 117),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R (R Z1497 u94 94) u125 125),Z5680,(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,⟨Z2339,(R Z7222 u75 75),Z2339,Z2339⟩,Z3547⟩,⟨⟨(R u110 Z687 110),(R (R Z5146 u20 20) u84 84),(R u110 Z687 110),(R u110 Z687 110)⟩,⟨Z1734,Z6741,Z1734,Z1734⟩,⟨(R (R Z2612 u118 118) u122 122),Z7390,(R (R Z2612 u118 118) u122 122),(R (R Z2612 u118 118) u122 122)⟩,Z3753⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4150 u20 20) u84 84),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z969,(R Z5355 u90 90),Z969,Z969⟩,⟨(R Z1923 u117 117),Z6939,(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨(R u121 Z2957 121),(R Z7623 u108 108),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u7 Z305 7),Z4582,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u57 Z1239 57),Z5494,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u121 (R u107 Z2112 107) 121),Z7075,(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,⟨Z3384,Z7785,Z3384,Z3384⟩⟩,⟨⟨(R u76 Z467 76),(R (R (R Z5074 u20 20) u84 84) u90 90),(R u76 Z467 76),(R u76 Z467 76)⟩,⟨Z1584,Z5730,Z1584,Z1584⟩,⟨(R Z2423 u43 43),(R (R Z7264 u55 55) u75 75),(R Z2423 u43 43),(R Z2423 u43 43)⟩,Z3611⟩,⟨⟨(R u71 Z733 71),(R (R Z5178 u20 20) u84 84),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1759,(R Z6808 u28 28),Z1759,Z1759⟩,⟨Z2660,(R Z7457 u108 108),Z2660,Z2660⟩,Z3801⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4199,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1079,(R Z5390 u90 90),Z1079,Z1079⟩,⟨(R u110 Z1965 110),(R Z6981 u55 55),(R u110 Z1965 110),(R u110 Z1965 110)⟩,⟨(R u121 Z3046 121),(R Z7683 u108 108),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u71 Z326 71),(R (R (R Z4905 u20 20) u84 84) u90 90),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1353,Z5549,Z1353,Z1353⟩,⟨(R Z2161 u46 46),(R Z7127 u55 55),(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨Z3443,(R Z7812 u108 108),Z3443,Z3443⟩⟩,⟨⟨(R (R u76 (R Z594 u75 75) 76) u108 108),(R (R Z5094 u20 20) u84 84),(R (R u76 (R Z594 u75 75) 76) u108 108),(R (R u76 (R Z594 u75 75) 76) u108 108)⟩,⟨Z1638,(R Z5770 u117 117),Z1638,Z1638⟩,⟨(R u110 Z2484 110),(R (R (R Z7289 u55 55) u75 75) u108 108),(R u110 Z2484 110),(R u110 Z2484 110)⟩,Z3645⟩,⟨⟨(R u76 Z797 76),(R Z5218 u117 117),(R u76 Z797 76),(R u76 Z797 76)⟩,⟨(R u107 Z1805 107),(R Z6862 u55 55),(R u107 Z1805 107),(R u107 Z1805 107)⟩,⟨Z2694,(R (R Z7485 u55 55) u108 108),Z2694,Z2694⟩,Z3854⟩⟩,⟨⟨⟨(R u76 Z178 76),(R Z4308 u90 90),(R u76 Z178 76),(R u76 Z178 76)⟩,⟨(R (R Z1128 u94 94) u118 118),Z5424,(R (R Z1128 u94 94) u118 118),(R (R Z1128 u94 94) u118 118)⟩,⟨(R u71 Z2019 71),Z7016,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R (R (R Z3123 u108 108) u122 122) u128 128),Z7721,(R (R (R Z3123 u108 108) u122 122) u128 128),(R (R (R Z3123 u108 108) u122 122) u128 128)⟩⟩,⟨⟨(R u7 Z342 7),Z4953,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u76 Z1426 76),Z5615,(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨Z2256,Z7165,Z2256,Z2256⟩,⟨Z3491,(R Z7836 u55 55),Z3491,Z3491⟩⟩,⟨⟨Z647,(R (R Z5120 u20 20) u84 84),Z647,Z647⟩,⟨(R u65 Z1695 65),Z5845,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R Z2556 u117 117),Z7334,(R Z2556 u117 117),(R Z2556 u117 117)⟩,Z3710⟩,⟨⟨(R u65 Z851 65),Z5271,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1831,Z6890,Z1831,Z1831⟩,⟨(R u62 Z2781 62),Z7532,(R u62 Z2781 62),(R u62 Z2781 62)⟩,Z3879⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3884,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z864,(R Z5288 u117 117),Z864,Z864⟩,⟨Z1836,Z6895,Z1836,Z1836⟩,⟨(R u62 Z2790 62),(R Z7557 u108 108),(R u62 Z2790 62),(R u62 Z2790 62)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z4329,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u7 Z1141 7),Z5433,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2031,(R Z7021 u55 55),Z2031,Z2031⟩,⟨(R (R u63 (R (R Z3235 u55 55) u61 61) 63) u64 64),(R Z7726 u55 55),(R (R u63 (R (R Z3235 u55 55) u61 61) 63) u64 64),(R (R u63 (R (R Z3235 u55 55) u61 61) 63) u64 64)⟩⟩,⟨⟨(R u71 Z363 71),Z4984,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1461,(R Z5634 u117 117),Z1461,Z1461⟩,⟨(R Z2268 u12 12),(R Z7172 u55 55),(R Z2268 u12 12),(R Z2268 u12 12)⟩,⟨Z3503,Z7846,Z3503,Z3503⟩⟩,⟨⟨Z653,(R (R Z5127 u20 20) u84 84),Z653,Z653⟩,⟨(R u65 Z1704 65),Z6149,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2582,(R Z7343 u28 28),Z2582,Z2582⟩,Z3727⟩⟩,⟨⟨⟨(R u65 Z27 65),(R (R (R Z4128 u20 20) u84 84) u90 90),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z938 u20 20),(R Z5322 u90 90),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R Z1868 u108 108),Z6921,(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨(R u57 Z2935 57),(R Z7594 u28 28),(R u57 Z2935 57),(R u57 Z2935 57)⟩⟩,⟨⟨Z289,Z4516,Z289,Z289⟩,⟨(R u56 Z1198 56),Z5468,(R u56 Z1198 56),(R u56 Z1198 56)⟩,⟨Z2078,Z7055,Z2078,Z2078⟩,⟨Z3353,(R (R Z7759 u28 28) u108 108),Z3353,Z3353⟩⟩,⟨⟨(R u65 Z430 65),(R (R Z5058 u20 20) u84 84),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1558,Z5691,Z1558,Z1558⟩,⟨(R u126 (R u110 Z2384 110) 126),(R Z7241 u75 75),(R u126 (R u110 Z2384 110) 126),(R u126 (R u110 Z2384 110) 126)⟩,Z3568⟩,⟨⟨Z705,(R (R (R Z5153 u20 20) u84 84) u117 117),Z705,Z705⟩,⟨Z1740,(R Z6757 u75 75),Z1740,Z1740⟩,⟨Z2645,Z7408,Z2645,Z2645⟩,Z3759⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z4164 u20 20) u84 84),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1050,(R Z5365 u90 90),Z1050,Z1050⟩,⟨Z1937,(R Z6961 u28 28),Z1937,Z1937⟩,⟨(R u62 (R u57 Z2966 57) 62),(R Z7633 u28 28),(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨(R u7 Z312 7),Z4642,(R u7 Z312 7),(R u7 Z312 7)⟩,⟨(R u121 Z1274 121),Z5510,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u121 (R u107 Z2123 107) 121),(R Z7097 u28 28),(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,⟨Z3412,(R (R Z7793 u55 55) u108 108),Z3412,Z3412⟩⟩,⟨⟨(R Z491 u90 90),(R (R (R Z5080 u20 20) u84 84) u90 90),(R Z491 u90 90),(R Z491 u90 90)⟩,⟨(R Z1601 u127 127),(R Z5739 u117 117),(R Z1601 u127 127),(R Z1601 u127 127)⟩,⟨(R Z2451 u127 127),(R (R Z7271 u55 55) u75 75),(R Z2451 u127 127),(R Z2451 u127 127)⟩,Z3617⟩,⟨⟨(R u71 Z751 71),(R (R (R Z5188 u20 20) u84 84) u117 117),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1764,(R Z6839 u28 28),Z1764,Z1764⟩,⟨Z2665,Z7463,Z2665,Z2665⟩,Z3809⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4239 u117 117),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R Z1098 u30 30),(R Z5397 u90 90),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨(R u7 Z1984 7),Z6990,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u121 (R u107 Z3060 107) 121),Z7698,(R u121 (R u107 Z3060 107) 121),(R u121 (R u107 Z3060 107) 121)⟩⟩,⟨⟨(R u71 Z331 71),(R (R Z4914 u20 20) u84 84),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R Z1365 u28 28),(R Z5582 u117 117),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R (R Z2186 u108 108) u122 122),Z7143,(R (R Z2186 u108 108) u122 122),(R (R Z2186 u108 108) u122 122)⟩,⟨Z3452,(R Z7822 u55 55),Z3452,Z3452⟩⟩,⟨⟨Z609,(R (R Z5100 u20 20) u84 84),Z609,Z609⟩,⟨(R Z1657 u128 128),Z5817,(R Z1657 u128 128),(R Z1657 u128 128)⟩,⟨(R u57 Z2509 57),Z7298,(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3663⟩,⟨⟨Z811,Z5251,Z811,Z811⟩,⟨Z1820,(R Z6874 u108 108),Z1820,Z1820⟩,⟨(R (R Z2717 u84 84) u120 120),Z7496,(R (R Z2717 u84 84) u120 120),(R (R Z2717 u84 84) u120 120)⟩,Z3862⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R (R Z4049 u20 20) u84 84),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R Z887 u20 20),Z5296,(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1847,Z6899,Z1847,Z1847⟩,⟨(R (R Z2874 u117 117) u120 120),(R (R Z7563 u55 55) u108 108),(R (R Z2874 u117 117) u120 120),(R (R Z2874 u117 117) u120 120)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z4371,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u71 Z1161 71),Z5444,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u56 Z2042 56),Z7028,(R u56 Z2042 56),(R u56 Z2042 56)⟩,⟨Z3321,(R Z7734 u28 28),Z3321,Z3321⟩⟩,⟨⟨(R u71 Z367 71),Z5006,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R (R Z1472 u30 30) u61 61),Z5655,(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R (R Z2318 u46 46) u61 61),(R Z7195 u75 75),(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3519,(R (R Z7851 u55 55) u108 108),Z3519,Z3519⟩⟩,⟨⟨(R (R Z675 u30 30) u46 46),(R (R (R Z5134 u20 20) u84 84) u117 117),(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨Z1717,Z6715,Z1717,Z1717⟩,⟨Z2590,(R Z7356 u28 28),Z2590,Z2590⟩,Z3735⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z4136 u20 20) u84 84),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z954,(R Z5338 u90 90),Z954,Z954⟩,⟨Z1874,Z6926,Z1874,Z1874⟩,⟨(R u57 Z2941 57),Z7607,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨Z295,Z4527,Z295,Z295⟩,⟨Z1222,Z5482,Z1222,Z1222⟩,⟨(R Z2082 u120 120),Z7061,(R Z2082 u120 120),(R Z2082 u120 120)⟩,⟨Z3372,Z7769,Z3372,Z3372⟩⟩,⟨⟨Z446,(R (R Z5063 u20 20) u84 84),Z446,Z446⟩,⟨(R u63 Z1566 63),Z5711,(R u63 Z1566 63),(R u63 Z1566 63)⟩,⟨(R u126 (R u110 Z2391 110) 126),(R (R Z7247 u55 55) u75 75),(R u126 (R u110 Z2391 110) 126),(R u126 (R u110 Z2391 110) 126)⟩,Z3575⟩,⟨⟨(R u7 Z714 7),(R (R Z5167 u20 20) u84 84),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1750,Z6771,Z1750,Z1750⟩,⟨Z2651,Z7437,Z2651,Z2651⟩,Z3775⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z4171 u20 20) u84 84),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1070,(R (R Z5369 u90 90) u117 117),Z1070,Z1070⟩,⟨(R Z1949 u46 46),(R Z6967 u108 108),(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨Z3018,(R Z7642 u55 55),Z3018,Z3018⟩⟩,⟨⟨(R u71 Z318 71),Z4665,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u121 Z1280 121),Z5519,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2136,Z7109,Z2136,Z2136⟩,⟨Z3422,Z7800,Z3422,Z3422⟩⟩,⟨⟨(R (R Z518 u12 12) u43 43),(R (R (R (R Z5084 u20 20) u84 84) u90 90) u117 117),(R (R Z518 u12 12) u43 43),(R (R Z518 u12 12) u43 43)⟩,⟨(R Z1605 u127 127),(R Z5748 u117 117),(R Z1605 u127 127),(R Z1605 u127 127)⟩,⟨Z2463,(R Z7278 u75 75),Z2463,Z2463⟩,Z3632⟩,⟨⟨(R Z780 u12 12),(R Z5202 u90 90),(R Z780 u12 12),(R Z780 u12 12)⟩,⟨Z1788,Z6851,Z1788,Z1788⟩,⟨(R u56 Z2671 56),(R Z7470 u108 108),(R u56 Z2671 56),(R u56 Z2671 56)⟩,Z3828⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4274 u90 90),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1105,(R (R Z5404 u90 90) u117 117),Z1105,Z1105⟩,⟨(R u7 Z1995 7),(R Z6996 u28 28),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R (R Z3093 u28 28) u64 64),Z7707,(R (R Z3093 u28 28) u64 64),(R (R Z3093 u28 28) u64 64)⟩⟩,⟨⟨(R u7 Z335 7),(R (R Z4919 u20 20) u84 84),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1378,Z5596,Z1378,Z1378⟩,⟨(R (R u107 (R Z2237 u75 75) 107) u108 108),Z7153,(R (R u107 (R Z2237 u75 75) 107) u108 108),(R (R u107 (R Z2237 u75 75) 107) u108 108)⟩,⟨Z3469,(R Z7826 u55 55),Z3469,Z3469⟩⟩,⟨⟨Z626,(R (R Z5108 u20 20) u84 84),Z626,Z626⟩,⟨(R u1 Z1666 1),Z5826,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u57 Z2524 57),(R Z7303 u108 108),(R u57 Z2524 57),(R u57 Z2524 57)⟩,Z3677⟩,⟨⟨(R u1 Z825 1),Z5260,(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1824,(R Z6879 u108 108),Z1824,Z1824⟩,⟨(R (R Z2740 u55 55) u61 61),Z7510,(R (R Z2740 u55 55) u61 61),(R (R Z2740 u55 55) u61 61)⟩,Z3868⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4083,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R (R Z912 u84 84) u90 90),(R Z5308 u117 117),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨Z1854,(R Z6910 u75 75),Z1854,Z1854⟩,⟨(R u56 Z2891 56),Z7583,(R u56 Z2891 56),(R u56 Z2891 56)⟩⟩,⟨⟨Z247,Z4413,Z247,Z247⟩,⟨(R u71 Z1169 71),Z5456,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2057,(R Z7037 u75 75),Z2057,Z2057⟩,⟨Z3326,(R (R Z7740 u28 28) u55 55),Z3326,Z3326⟩⟩,⟨⟨Z386,Z5016,Z386,Z386⟩,⟨Z1490,Z5664,Z1490,Z1490⟩,⟨(R u110 Z2328 110),(R Z7208 u75 75),(R u110 Z2328 110),(R u110 Z2328 110)⟩,Z3531⟩,⟨⟨Z680,(R (R Z5141 u20 20) u84 84),Z680,Z680⟩,⟨Z1726,Z6726,Z1726,Z1726⟩,⟨(R (R Z2608 u118 118) u122 122),Z7383,(R (R Z2608 u118 118) u122 122),(R (R Z2608 u118 118) u122 122)⟩,Z3741⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z4142 u20 20) u84 84),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z966 u84 84),(R Z5350 u90 90),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R Z1920 u117 117),Z6934,(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨(R (R u57 Z2948 57) u61 61),Z7616,(R (R u57 Z2948 57) u61 61),(R (R u57 Z2948 57) u61 61)⟩⟩,⟨⟨(R u7 Z302 7),Z4548,(R u7 Z302 7),(R u7 Z302 7)⟩,⟨(R (R Z1233 u84 84) u120 120),Z5489,(R (R Z1233 u84 84) u120 120),(R (R Z1233 u84 84) u120 120)⟩,⟨(R u57 Z2093 57),Z7070,(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨Z3378,Z7777,Z3378,Z3378⟩⟩,⟨⟨Z460,(R (R Z5068 u20 20) u84 84),Z460,Z460⟩,⟨Z1580,Z5726,Z1580,Z1580⟩,⟨Z2401,(R Z7258 u75 75),Z2401,Z2401⟩,Z3594⟩,⟨⟨(R u7 Z722 7),(R (R Z5173 u20 20) u84 84),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1755,Z6788,Z1755,Z1755⟩,⟨Z2657,(R Z7451 u28 28),Z2657,Z2657⟩,Z3787⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4184 u20 20) u84 84),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z1075 u117 117),(R Z5376 u90 90),(R Z1075 u117 117),(R Z1075 u117 117)⟩,⟨Z1957,Z6976,Z1957,Z1957⟩,⟨(R u63 (R u57 Z3029 57) 63),Z7676,(R u63 (R u57 Z3029 57) 63),(R u63 (R u57 Z3029 57) 63)⟩⟩,⟨⟨(R u71 Z322 71),(R Z4715 u117 117),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R Z1312 u28 28),Z5540,(R Z1312 u28 28),(R Z1312 u28 28)⟩,⟨Z2151,Z7123,Z2151,Z2151⟩,⟨Z3428,Z7809,Z3428,Z3428⟩⟩,⟨⟨(R u76 Z586 76),(R (R Z5090 u20 20) u84 84),(R u76 Z586 76),(R u76 Z586 76)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R Z5764 u117 117),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R (R Z2478 u46 46) u64 64),(R Z7285 u75 75),(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩,Z3641⟩,⟨⟨(R u76 Z791 76),Z5215,(R u76 Z791 76),(R u76 Z791 76)⟩,⟨(R u107 Z1793 107),Z6858,(R u107 Z1793 107),(R u107 Z1793 107)⟩,⟨(R u56 Z2678 56),Z7480,(R u56 Z2678 56),(R u56 Z2678 56)⟩,Z3833⟩⟩,⟨⟨⟨(R Z164 u20 20),(R Z4288 u90 90),(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R Z1125 u118 118),Z5420,(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨(R u71 Z2013 71),(R Z7005 u108 108),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R (R (R Z3118 u108 108) u122 122) u128 128),(R Z7714 u108 108),(R (R (R Z3118 u108 108) u122 122) u128 128),(R (R (R Z3118 u108 108) u122 122) u128 128)⟩⟩,⟨⟨(R u7 Z339 7),(R Z4946 u90 90),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R Z1391 u75 75),Z5606,(R Z1391 u75 75),(R Z1391 u75 75)⟩,⟨(R u107 (R Z2241 u75 75) 107),Z7158,(R u107 (R Z2241 u75 75) 107),(R u107 (R Z2241 u75 75) 107)⟩,⟨Z3475,Z7830,Z3475,Z3475⟩⟩,⟨⟨Z637,(R (R Z5116 u20 20) u84 84),Z637,Z637⟩,⟨(R u65 Z1689 65),Z5838,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u121 Z2542 121),Z7320,(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3692⟩,⟨⟨(R u65 Z845 65),Z5266,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1828,Z6887,Z1828,Z1828⟩,⟨(R u62 (R u56 Z2774 56) 62),Z7517,(R u62 (R u56 Z2774 56) 62),(R u62 (R u56 Z2774 56) 62)⟩,Z3876⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4114,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R (R Z916 u84 84) u90 90),(R Z5316 u90 90),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨Z1863,(R Z6915 u75 75),Z1863,Z1863⟩,⟨(R (R u56 (R Z2902 u55 55) 56) u64 64),(R Z7590 u28 28),(R (R u56 (R Z2902 u55 55) 56) u64 64),(R (R u56 (R Z2902 u55 55) 56) u64 64)⟩⟩,⟨⟨Z269,Z4439,Z269,Z269⟩,⟨(R u71 Z1175 71),(R Z5460 u117 117),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2069,(R Z7048 u75 75),Z2069,Z2069⟩,⟨Z3335,(R (R Z7750 u28 28) u108 108),Z3335,Z3335⟩⟩,⟨⟨(R u1 Z398 1),Z5036,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R (R Z1498 u94 94) u125 125),Z5685,(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,⟨(R Z2347 u125 125),(R Z7227 u75 75),(R Z2347 u125 125),(R Z2347 u125 125)⟩,Z3548⟩,⟨⟨Z689,(R (R Z5149 u20 20) u84 84),Z689,Z689⟩,⟨Z1735,Z6743,Z1735,Z1735⟩,⟨Z2613,(R Z7393 u108 108),Z2613,Z2613⟩,Z3754⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4152 u20 20) u84 84),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1023,(R Z5356 u90 90),Z1023,Z1023⟩,⟨Z1924,Z6941,Z1924,Z1924⟩,⟨(R u121 Z2961 121),Z7624,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u7 Z306 7),Z4622,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u57 Z1242 57),(R Z5495 u117 117),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u121 Z2115 121),Z7077,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z3385,(R Z7787 u108 108),Z3385,Z3385⟩⟩,⟨⟨(R u76 Z470 76),(R (R (R Z5075 u20 20) u84 84) u90 90),(R u76 Z470 76),(R u76 Z470 76)⟩,⟨Z1585,Z5732,Z1585,Z1585⟩,⟨(R u107 Z2428 107),(R Z7265 u75 75),(R u107 Z2428 107),(R u107 Z2428 107)⟩,Z3613⟩,⟨⟨(R u71 Z739 71),(R (R (R Z5179 u20 20) u84 84) u117 117),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1760,Z6811,Z1760,Z1760⟩,⟨Z2661,Z7458,Z2661,Z2661⟩,Z3803⟩⟩,⟨⟨⟨Z87,Z4203,Z87,Z87⟩,⟨Z1082,(R Z5391 u90 90),Z1082,Z1082⟩,⟨(R u110 Z1968 110),Z6983,(R u110 Z1968 110),(R u110 Z1968 110)⟩,⟨(R u121 (R u107 Z3047 107) 121),(R (R Z7684 u55 55) u108 108),(R u121 (R u107 Z3047 107) 121),(R u121 (R u107 Z3047 107) 121)⟩⟩,⟨⟨(R u71 Z327 71),(R (R Z4906 u20 20) u84 84),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1358,Z5560,Z1358,Z1358⟩,⟨(R Z2162 u46 46),(R Z7128 u28 28),(R Z2162 u46 46),(R Z2162 u46 46)⟩,⟨Z3445,(R Z7813 u108 108),Z3445,Z3445⟩⟩,⟨⟨(R (R u76 (R Z595 u75 75) 76) u108 108),(R (R Z5095 u20 20) u84 84),(R (R u76 (R Z595 u75 75) 76) u108 108),(R (R u76 (R Z595 u75 75) 76) u108 108)⟩,⟨Z1640,Z5772,Z1640,Z1640⟩,⟨Z2489,(R Z7290 u75 75),Z2489,Z2489⟩,Z3647⟩,⟨⟨(R u76 Z801 76),Z5220,(R u76 Z801 76),(R u76 Z801 76)⟩,⟨(R u107 Z1808 107),Z6864,(R u107 Z1808 107),(R u107 Z1808 107)⟩,⟨Z2695,Z7486,Z2695,Z2695⟩,Z3858⟩⟩,⟨⟨⟨(R u76 Z182 76),Z4315,(R u76 Z182 76),(R u76 Z182 76)⟩,⟨Z1129,Z5425,Z1129,Z1129⟩,⟨(R u71 Z2021 71),Z7017,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R (R u62 (R (R (R Z3194 u30 30) u46 46) u61 61) 62) u64 64),(R Z7722 u55 55),(R (R u62 (R (R (R Z3194 u30 30) u46 46) u61 61) 62) u64 64),(R (R u62 (R (R (R Z3194 u30 30) u46 46) u61 61) 62) u64 64)⟩⟩,⟨⟨(R u7 Z343 7),Z4961,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u76 Z1430 76),Z5625,(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨Z2259,(R Z7166 u55 55),Z2259,Z2259⟩,⟨Z3495,(R Z7838 u108 108),Z3495,Z3495⟩⟩,⟨⟨Z649,(R (R Z5121 u20 20) u84 84),Z649,Z649⟩,⟨(R u65 Z1698 65),(R Z5848 u117 117),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2560,Z7338,Z2560,Z2560⟩,Z3712⟩,⟨⟨(R u65 Z853 65),(R Z5273 u117 117),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1832,(R Z6891 u28 28),Z1832,Z1832⟩,⟨(R u62 (R u56 Z2783 56) 62),Z7534,(R u62 (R u56 Z2783 56) 62),(R u62 (R u56 Z2783 56) 62)⟩,Z3880⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28193 ok28193)
