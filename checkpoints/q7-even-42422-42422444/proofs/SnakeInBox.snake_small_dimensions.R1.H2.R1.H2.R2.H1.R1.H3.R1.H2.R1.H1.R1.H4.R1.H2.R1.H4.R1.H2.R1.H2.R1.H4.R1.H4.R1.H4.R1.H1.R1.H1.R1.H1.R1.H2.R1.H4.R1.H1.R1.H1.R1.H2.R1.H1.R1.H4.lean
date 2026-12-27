import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1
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
private def s12479 : Store4 := (node (node (node (node (node (lf 90117) (lf 15235326147) (lf 3391829) (lf 7114162234)) (node (lf 1187979) (lf 2023641) (lf 9328918604) (lf 136347495694420)) (node (lf 2080595991) (lf 57731273498697) (lf 12214550582) (lf 828755801064947750)) (node (lf 4228243495) (lf 17114783967) (lf 16643981418) (lf 4228243495))) (node (node (lf 1089541) (lf 125357547602052) (lf 3506533) (lf 105559559340096)) (node (lf 1204243) (lf 53332287234073) (lf 16643981336) (lf 1144050653250650218)) (node (lf 1318945) (lf 974931) (lf 17046683706) (lf 909834883848290372)) (node (lf 20669825044) (lf 3244303) (lf 94565114150956) (lf 20669825044))) (node (node (lf 13221666949) (lf 13490495625) (lf 3539321) (lf 109957605916744)) (node (lf 84022336846697872777953286) (lf 53332690018337) (lf 109957605818392) (lf 5534689831825006821388)) (node (lf 15235113123) (lf 8121147495) (lf 688204) (lf 15235113123)) (node (lf 136352328261814) (lf 3309861) (lf 8486367065097252634678) (lf 136352328261814))) (node (node (lf 221195) (lf 101553310987325458780586000) (lf 11543863340) (lf 125351037141068)) (node (lf 1269787) (lf 57731139018789) (lf 136347495694360) (lf 882806691430170636)) (node (lf 15436406946) (lf 1693419988264484952) (lf 15435874394) (lf 15436406946)) (node (lf 105565935550622) (lf 3359031) (lf 1035927976699232310) (lf 105565935550622)))) (node (node (node (lf 286731) (lf 1613893) (lf 3539285) (lf 125351037141050)) (node (lf 1187857) (lf 1728663) (lf 9328918618) (lf 125351037239386)) (node (lf 6375596055) (lf 13355992207901063921738) (lf 12214681654) (lf 101166210482214)) (node (lf 1581201) (lf 3318163) (lf 819749697295401004) (lf 1581201))) (node (node (lf 4630585349) (lf 15436677314) (lf 3441003) (lf 1026926274868314176)) (node (lf 10134659219) (lf 16644776136) (lf 94565113888792) (lf 693629114774667272)) (node (lf 12953329823) (lf 811091) (lf 12885639232) (lf 122052770775120)) (node (lf 65425170161703) (lf 3162391) (lf 94565114265644) (lf 65425170161703))) (node (node (lf 319495) (lf 58829979623499) (lf 3391869) (lf 1144024264971288648)) (node (lf 10256632915856606773254) (lf 1585320401457315872) (lf 6443073560) (lf 6124985642184786214924)) (node (lf 125905692565667) (lf 7986798647) (lf 868428) (lf 125905692565667)) (node (lf 32439015923739) (lf 3309863) (lf 8412616117599299239990) (lf 32439015923739))) (node (node (lf 1269899) (lf 6107603027) (lf 1138778) (lf 7114276940)) (node (lf 10805797013) (lf 15369781444) (lf 11543412780) (lf 828753600833699860)) (node (lf 90067113590792198824411146) (lf 16712122584) (lf 15301640288) (lf 90067113590792198824411146)) (node (lf 1581121) (lf 3350935) (lf 1026926274868150330) (lf 1581121)))) (node (node (node (lf 1335429) (lf 55531042086981) (lf 3277151) (lf 125351037239354)) (node (lf 5435957257) (lf 1777753) (lf 13422362648) (lf 1035953265466703962)) (node (lf 12819112095) (lf 7315742797) (lf 622650) (lf 909828291207708714)) (node (lf 483379) (lf 3260681) (lf 94565114003500) (lf 483379))) (node (node (lf 4630814725) (lf 48933166948361) (lf 3359091) (lf 1035933474257371200)) (node (lf 12013723795) (lf 12765696388194831515674) (lf 100062672109592) (lf 855785093397463048)) (node (lf 11208532131) (lf 2023651) (lf 12885770304) (lf 11208532131)) (node (lf 101717107859607) (lf 3293463) (lf 9150611975841031946284) (lf 101717107859607))) (node (node (lf 9740205138888510980100) (lf 44535388921869) (lf 3506557) (lf 1117002666804461640)) (node (lf 18143619768341) (lf 7181475939) (lf 126450682986520) (lf 7231790286609372577804)) (node (lf 125355399856260) (lf 16712130743) (lf 786516) (lf 125355399856260)) (node (lf 69823350956091) (lf 3309867) (lf 100061195894838) (lf 69823350956091))) (node (node (lf 11610988677) (lf 46734814781461) (lf 94567328743468) (lf 125351439925324)) (node (lf 1319053) (lf 1892455) (lf 126455380754476) (lf 855785094336987158)) (node (lf 11476942986) (lf 1007723) (lf 17046683744) (lf 11476942986)) (node (lf 12953575609) (lf 3522881) (lf 109957203165242) (lf 12953575609)))) (node (node (node (lf 1335443) (lf 125907571875973) (lf 3514795) (lf 900825484228100160)) (node (lf 1187981) (lf 66526426865737) (lf 786456) (lf 1144040757645852768)) (node (lf 14966579355) (lf 7315497005) (lf 15301640250) (lf 111063023091786)) (node (lf 100067571941522) (lf 3244301) (lf 94564040409132) (lf 100067571941522))) (node (node (lf 13221568645) (lf 57729796874249) (lf 3408249) (lf 9372062987713613070400)) (node (lf 1220629) (lf 12913288357382577569822) (lf 105558217064472) (lf 909801896888844296)) (node (lf 11476983971) (lf 1859763) (lf 13422510152) (lf 11476983971)) (node (lf 9076653869361651826838) (lf 3211553) (lf 1144008871808679980) (lf 9076653869361651826838))) (node (node (lf 109960827576452) (lf 5436465227) (lf 3408255) (lf 1026930673317609544)) (node (lf 48929945346057) (lf 15369789603) (lf 126450683035672) (lf 8191020978444014092300)) (node (lf 10847144907794593103878) (lf 16577781943) (lf 16643981396) (lf 10847144907794593103878)) (node (lf 106115691372703) (lf 3424565) (lf 1035927976699134006) (lf 106115691372703))) (node (node (lf 385055) (lf 1531270608053633044) (lf 100064886947894) (lf 7114276948)) (node (lf 2214846491) (lf 2023655) (lf 12214288438) (lf 84669375315994)) (node (lf 11611185293) (lf 2089087) (lf 139653278580836) (lf 11611185293)) (node (lf 5033730115) (lf 3457357) (lf 1117002666804314170) (lf 5033730115))))) (node (node (node (node (lf 155653) (lf 1663171) (lf 3424597) (lf 136347495530554)) (node (lf 1302673) (lf 1777815) (lf 9329000524) (lf 125351439925332)) (node (lf 4228112411) (lf 66527500755017) (lf 12214599734) (lf 855785095410728998)) (node (lf 12953428113) (lf 17114587327) (lf 17046683754) (lf 12953428113))) (node (node (lf 872488965) (lf 125357748953220) (lf 3539301) (lf 1035933474257207360)) (node (lf 1543675923) (lf 66526963769369) (lf 17046683672) (lf 5460866824533992112136)) (node (lf 53330676293657) (lf 974899) (lf 109964048269376) (lf 999906875724660804)) (node (lf 1499191) (lf 3260687) (lf 1144008871808434220) (lf 1499191))) (node (node (lf 13221798021) (lf 14564270217) (lf 3187075) (lf 1026930672914825288)) (node (lf 10256524826167014998022) (lf 53332689952801) (lf 1117002666804314136) (lf 5682263784414951669772)) (node (lf 1351717) (lf 8121147447) (lf 737356) (lf 1351717)) (node (lf 136352328261814) (lf 3162407) (lf 9150449851752004452406) (lf 136352328261814))) (node (node (lf 352267) (lf 12396576851988690042896) (lf 12214255627) (lf 7114227788)) (node (lf 85232590957989897410068490) (lf 13134568226422340206660) (lf 1035953265466703896) (lf 909828289194442764)) (node (lf 126456052375714) (lf 206716307161192) (lf 868442) (lf 126456052375714)) (node (lf 139650863194294) (lf 3359035) (lf 8486529194683838267446) (lf 139650863194294)))) (node (node (node (lf 286739) (lf 46734412161093) (lf 3359067) (lf 7114227770)) (node (lf 1140957193) (lf 2023647) (lf 9329000544) (lf 126450683084890)) (node (lf 6375858207) (lf 13355992207901063921706) (lf 136351656640566) (lf 972878685722574886)) (node (lf 12886311056) (lf 3178761) (lf 94563100737580) (lf 12886311056))) (node (node (lf 1409392645) (lf 1646665) (lf 3457387) (lf 1116998268757901376)) (node (lf 12013707411) (lf 52232909840411) (lf 900819985864507416) (lf 693629116385280008)) (node (lf 105563922088080) (lf 811059) (lf 12885688384) (lf 105563922088080)) (node (lf 11437512784544503578646) (lf 3211543) (lf 1026915279752134700) (lf 11437512784544503578646))) (node (node (lf 1122313) (lf 13624688778) (lf 3416479) (lf 109957605965896)) (node (lf 12282159251) (lf 1585320401054597152) (lf 125351037075480) (lf 6272559594774731063308)) (node (lf 125905692565637) (lf 17114800375) (lf 16643981388) (lf 125905692565637)) (node (lf 11585104751532957909034) (lf 3326247) (lf 8486403093894271664182) (lf 11585104751532957909034))) (node (node (lf 1400971) (lf 1728707) (lf 1138784) (lf 125351037239372)) (node (lf 10403094669) (lf 15369781412) (lf 11543461932) (lf 855785094202769428)) (node (lf 90068884532267569981440010) (lf 16712122552) (lf 15435874400) (lf 90068884532267569981440010)) (node (lf 21475369022) (lf 3408193) (lf 1116998268757737530) (lf 21475369022)))) (node (node (node (lf 1597573) (lf 97926090784102505085681668) (lf 3318163) (lf 125351439925306)) (node (lf 5436088337) (lf 53332287332425) (lf 622616) (lf 125351439925338)) (node (lf 14966595743) (lf 7315742765) (lf 688186) (lf 101166479114282)) (node (lf 3959873587) (lf 3293449) (lf 8412580083304722071596) (lf 3959873587))) (node (node (lf 9463472261) (lf 57729259970569) (lf 3391859) (lf 105560230592576)) (node (lf 14161207443) (lf 1826911) (lf 5637619736) (lf 101164197412872)) (node (lf 11476967587) (lf 2023635) (lf 136352327729216) (lf 11476967587)) (node (lf 7010591510958326464662) (lf 3326231) (lf 9371972904725949218860) (lf 7010591510958326464662))) (node (node (lf 9740205143286557491204) (lf 42336231399437) (lf 3539325) (lf 1035937872303882312)) (node (lf 13745439023113) (lf 7181492323) (lf 7114227736) (lf 7453151215494289850380)) (node (lf 125355869642884) (lf 2089207) (lf 15301640276) (lf 125355869642884)) (node (lf 69823350956087) (lf 3457325) (lf 1035927976699068470) (lf 69823350956087))) (node (node (lf 774698310208405636) (lf 48933972254741) (lf 94567328809004) (lf 126450951569484)) (node (lf 1220749) (lf 1612353544764842082) (lf 11543593004) (lf 828753601236353050)) (node (lf 1417261) (lf 1007707) (lf 126459138850916) (lf 1417261)) (node (lf 106115691389089) (lf 3547567) (lf 109957605818426) (lf 106115691389089)))) (node (node (node (lf 1597587) (lf 125357748953282) (lf 3391845) (lf 900825484630753344)) (node (lf 10805715081) (lf 48933972287513) (lf 15301640216) (lf 139646433312864)) (node (lf 12819095703) (lf 2089191) (lf 15435874362) (lf 12348883024)) (node (lf 20669939748) (lf 3326221) (lf 94564443062316) (lf 20669939748))) (node (node (lf 11074117765) (lf 57730333745161) (lf 3424633) (lf 109957203198024)) (node (lf 5704458261) (lf 17114587295) (lf 105558753935384) (lf 909801898499457032)) (node (lf 12013854883) (lf 1728691) (lf 13422559304) (lf 12013854883)) (node (lf 9076653868811560468630) (lf 3244321) (lf 900819985864540214) (lf 9076653868811560468630))) (node (node (lf 13422895236) (lf 6376005711) (lf 1138712) (lf 9150611991234194735176)) (node (lf 48930482233365) (lf 15504007363) (lf 7114276888) (lf 666609717644263436)) (node (lf 88859811120685952352403462) (lf 2023607) (lf 17046683732) (lf 88859811120685952352403462)) (node (lf 140200686117047) (lf 3473717) (lf 100062672355382) (lf 140200686117047))) (node (node (lf 647199) (lf 1531272257522401300) (lf 100064887046198) (lf 136347495645268)) (node (lf 2214846487) (lf 1892519) (lf 109963377180726) (lf 828753601639006240)) (node (lf 95119165653132) (lf 1720444884832141406) (lf 15435907174) (lf 95119165653132)) (node (lf 1614019) (lf 3178833) (lf 1144024264971190330) (lf 1614019))))) (node (node (node (node (lf 286725) (lf 1728707) (lf 3473749) (lf 6040485946)) (node (lf 1302667) (lf 1827027) (lf 9328918612) (lf 1144040757645852756)) (node (lf 6375596059) (lf 66527500738633) (lf 125356540198966) (lf 882806693175001126)) (node (lf 1581229) (lf 140204243140798) (lf 7379517379178834346028) (lf 1581229))) (node (node (lf 1409359877) (lf 1892553) (lf 3457383) (lf 105560230428736)) (node (lf 1812111379) (lf 66526426767385) (lf 94561892663320) (lf 828739306377019400)) (node (lf 10625756950164884619280) (lf 1007699) (lf 12885524544) (lf 999906876395864132)) (node (lf 34638307680295) (lf 3293455) (lf 1026915279752036396) (lf 34638307680295))) (node (node (lf 73735) (lf 119310502109321) (lf 3219847) (lf 1035937872303784008)) (node (lf 10256632912558071889926) (lf 53332287299617) (lf 1144024264971190296) (lf 5903624713299868942348)) (node (lf 6778363941) (lf 8523800679) (lf 15301640268) (lf 6778363941)) (node (lf 16644571321) (lf 3227943) (lf 900819986669961270) (lf 16644571321))) (node (node (lf 614411) (lf 12396644407632502292496) (lf 1138746) (lf 136347495596108)) (node (lf 10671579283) (lf 13134568226422340206628) (lf 125351439925272) (lf 101164465651724)) (node (lf 15436529831) (lf 206716307161176) (lf 16643981402) (lf 15436529831)) (node (lf 139650863194270) (lf 3440955) (lf 9371981917422762115126) (lf 139650863194270)))) (node (node (node (lf 1138821) (lf 55530505183301) (lf 3440987) (lf 126450683035706)) (node (lf 5435957261) (lf 1826967) (lf 12214255640) (lf 7114326106)) (node (lf 10805829787) (lf 109412288167125515646877738) (lf 12885426234) (lf 999900283486847014)) (node (lf 1466419) (lf 3211529) (lf 94564040261676) (lf 1466419))) (node (node (lf 4630618117) (lf 57729796874309) (lf 3285391) (lf 105560230543424)) (node (lf 14161191059) (lf 50033349713947) (lf 100062001020952) (lf 828753600028393480)) (node (lf 2617548835) (lf 679987) (lf 125357211287616) (lf 2617548835)) (node (lf 105015777091751) (lf 3227927) (lf 94565114314796) (lf 105015777091751))) (node (node (lf 9739988966106397196292) (lf 13624688778) (lf 3441021) (lf 1026930672914874440)) (node (lf 12282224791) (lf 1859683) (lf 136347495530520) (lf 828743704692031500)) (node (lf 94569074278532) (lf 16712130791) (lf 17046683724) (lf 94569074278532)) (node (lf 1564735) (lf 3195179) (lf 9150485880549023481910) (lf 1564735))) (node (node (lf 1663115) (lf 1728659) (lf 16644137080) (lf 7114326092)) (node (lf 1269901) (lf 125909249589412) (lf 11543511084) (lf 909808493958610964)) (node (lf 11544125578) (lf 136905708208312) (lf 868448) (lf 11544125578)) (node (lf 175926223028256) (lf 3440961) (lf 109956263641146) (lf 175926223028256)))) (node (node (node (lf 1204363) (lf 97926681079912863791333380) (lf 3408225) (lf 126450951569466)) (node (lf 9731940489) (lf 66526963769429) (lf 688152) (lf 139646433312858)) (node (lf 10671579287) (lf 7315693645) (lf 737338) (lf 909834889216999492)) (node (lf 12282388643) (lf 3326217) (lf 864785693569187884) (lf 12282388643))) (node (node (lf 10000343173) (lf 57730333810761) (lf 3252619) (lf 1116998268757999680)) (node (lf 12013756563) (lf 69825498701915) (lf 6442926104) (lf 7453367386077380771848)) (node (lf 12013838499) (lf 2023603) (lf 13422395464) (lf 12013838499)) (node (lf 9076653869361651925158) (lf 3277083) (lf 1035922479409578028) (lf 9076653869361651925158))) (node (node (lf 9740205143287027277830) (lf 44535388872717) (lf 3359103) (lf 1117002666804510792)) (node (lf 18143619768329) (lf 15504023779) (lf 136347495596056) (lf 666609716033650700)) (node (lf 56628540203047) (lf 17114783927) (lf 15435874388) (lf 56628540203047)) (node (lf 69823216705591) (lf 3375413) (lf 100062672289846) (lf 69823216705591))) (node (node (lf 647185) (lf 1531272257522516036) (lf 94567328858156) (lf 139646433312844)) (node (lf 87971266199692) (lf 1892579) (lf 136350985551916) (lf 882790194729222170)) (node (lf 1351139264859291684) (lf 1007675) (lf 15301689444) (lf 1351139264859291684)) (node (lf 12953575585) (lf 3227973) (lf 1026930672914726970) (lf 12953575585)))) (node (node (node (lf 1597603) (lf 109964384813188) (lf 3424613) (lf 900825485033406528)) (node (lf 1187977) (lf 66526426865689) (lf 15435874328) (lf 1117018059967381604)) (node (lf 14966579351) (lf 2080998) (lf 868410) (lf 118759604682840)) (node (lf 20669939732) (lf 3162383) (lf 1026915279751970860) (lf 20669939732))) (node (node (lf 13221601413) (lf 12101532535098593321028) (lf 3449251) (lf 1035937872303718472)) (node (lf 10182981044251920580612) (lf 17047478430) (lf 105559559241752) (lf 999873890375827464)) (node (lf 15235080355) (lf 135255098540210) (lf 13422641224) (lf 15235080355)) (node (lf 136902151184567) (lf 3277089) (lf 1116992771199549494) (lf 136902151184567))) (node (node (lf 13422952585) (lf 6375989323) (lf 100064886702104) (lf 1035937872572366920)) (node (lf 48929945329673) (lf 15504007331) (lf 126450683084824) (lf 828753600296828940)) (node (lf 127005875298467) (lf 2039929) (lf 786522) (lf 127005875298467)) (node (lf 140200686117023) (lf 3506485) (lf 1026920777310224438) (lf 140200686117023))) (node (node (lf 647215) (lf 1777875) (lf 100064887128118) (lf 125351037239380)) (node (lf 4228128799) (lf 16577781927) (lf 12214435894) (lf 7453250307880231714852)) (node (lf 3154468903) (lf 1720444884832141374) (lf 136354877866086) (lf 3154468903)) (node (lf 13624713411) (lf 3244369) (lf 6040420410) (lf 13624713411))))) (node (node (node (node (lf 155659) (lf 1859779) (lf 3490133) (lf 6443139130)) (node (lf 10604380298) (lf 14967005335) (lf 9329000532) (lf 139646433312852)) (node (lf 4228112407) (lf 1621361843598295112) (lf 126456051843126) (lf 909828290939273254)) (node (lf 1417361) (lf 3252619) (lf 819749695282135084) (lf 1417361))) (node (node (lf 2483101701) (lf 1892547) (lf 3342697) (lf 105559559405632)) (node (lf 1812127763) (lf 16711885001) (lf 1026915279751708696) (lf 7231817306008113594376)) (node (lf 87046201075363972919787536) (lf 1007667) (lf 12885590080) (lf 111057654382666)) (node (lf 34638307581975) (lf 3195157) (lf 94565114216492) (lf 34638307581975))) (node (node (lf 188423) (lf 118760746287240) (lf 3375485) (lf 1117002666804412488)) (node (lf 10256632915856673923078) (lf 1585320401457315920) (lf 5637767192) (lf 6051198665889813790732)) (node (lf 10773348923200854310916) (lf 8523800631) (lf 15435874380) (lf 10773348923200854310916)) (node (lf 34638576050203) (lf 3260711) (lf 900819987475267638) (lf 34638576050203))) (node (node (lf 1155211) (lf 12396644407632502259728) (lf 1138772) (lf 125351037190220)) (node (lf 86871821664394) (lf 125909316706469) (lf 11543347244) (lf 101164465848332)) (node (lf 58827831877675) (lf 206716307046488) (lf 17046683738) (lf 58827831877675)) (node (lf 1144019871287656606) (lf 3277119) (lf 9372062982216054931510) (lf 1144019871287656606)))) (node (node (node (lf 1204357) (lf 55531042054213) (lf 3162463) (lf 7114276922)) (node (lf 2214731785) (lf 1108007568621060246) (lf 475160) (lf 136347495694426)) (node (lf 10805829783) (lf 7315742821) (lf 13422362682) (lf 101166210678822)) (node (lf 450611) (lf 3227913) (lf 1026915279751823404) (lf 450611))) (node (node (lf 4630683653) (lf 44535120437257) (lf 3482023) (lf 1116998268757950528)) (node (lf 10403111059) (lf 12765696389844703002698) (lf 1035927976698888216) (lf 828755799051681800)) (node (lf 2886000675) (lf 13651140118577370775602) (lf 126456722931776) (lf 2886000675)) (node (lf 105015777091735) (lf 3277079) (lf 1026915280154820652) (lf 105015777091735))) (node (node (lf 79791760533807327459983364) (lf 44535388921925) (lf 3473789) (lf 109958277054536)) (node (lf 100066162565266) (lf 6913040483) (lf 6443139096) (lf 7010429357724455305228)) (node (lf 125355869642914) (lf 2040055) (lf 737364) (lf 125355869642914)) (node (lf 35738356244535) (lf 3244331) (lf 9371846809433940754486) (lf 35738356244535))) (node (node (lf 9887797105876965343236) (lf 48933972369429) (lf 819749699509993516) (lf 136347495694412)) (node (lf 10805747853) (lf 15369535652) (lf 125355869110316) (lf 828753600967917590)) (node (lf 94569476931722) (lf 1040507) (lf 16643981408) (lf 94569476931722)) (node (lf 21475368992) (lf 3506497) (lf 109956800512058) (lf 21475368992)))) (node (node (node (lf 1335435) (lf 125907571876035) (lf 3490145) (lf 1144050653250650170)) (node (lf 10805715085) (lf 53332287332377) (lf 737304) (lf 125351439925344)) (node (lf 12819095707) (lf 7315693613) (lf 786490) (lf 107764488208452)) (node (lf 12282388627) (lf 3195149) (lf 94563637755948) (lf 12282388627))) (node (node (lf 11074084997) (lf 48933703852041) (lf 3375481) (lf 1144019866924957760)) (node (lf 7748434236364146507923) (lf 12913288357932668928030) (lf 7114014744) (lf 8191237149027105013768)) (node (lf 15235063971) (lf 1859795) (lf 13422461000) (lf 15235063971)) (node (lf 9076626847213796245654) (lf 3178785) (lf 1116987273641803820) (lf 9076626847213796245654))) (node (node (lf 9664798852) (lf 12249124497688531386436) (lf 3383707) (lf 8486529204579442917448)) (node (lf 48930482233367) (lf 15369789635) (lf 125351037190168) (lf 7969660049559096819724)) (node (lf 10846928735012479320070) (lf 2023655) (lf 868436) (lf 10846928735012479320070)) (node (lf 96114251522628260181950494) (lf 3391797) (lf 100062001266742) (lf 96114251522628260181950494))) (node (node (lf 385035) (lf 1531272257522515988) (lf 94567328907308) (lf 125351037190228)) (node (lf 1302559) (lf 15504007335) (lf 139649520484396) (lf 882790196339834906)) (node (lf 11611234469) (lf 25502367852) (lf 136354743648356) (lf 11611234469)) (node (lf 12953526433) (lf 3408201) (lf 109958276907066) (lf 12953526433)))) (node (node (node (lf 873787397950750852) (lf 1026930679425286276) (lf 3457381) (lf 9150485886046581620800)) (node (lf 1319057) (lf 66526963769417) (lf 868376) (lf 1144039658134257764)) (node (lf 14966841503) (lf 974947) (lf 16643981370) (lf 909834882237677636)) (node (lf 169328146415636) (lf 3211535) (lf 1035922479140929580) (lf 169328146415636))) (node (node (lf 11074183301) (lf 14564270277) (lf 3506553) (lf 109957203263560)) (node (lf 10000416900) (lf 53332690018385) (lf 109956800512024) (lf 999873891047030792)) (node (lf 12013887651) (lf 8523817079) (lf 139651399532616) (lf 12013887651)) (node (lf 12886417590) (lf 3326241) (lf 7379562420672666271798) (lf 12886417590))) (node (node (lf 106507) (lf 53331750395977) (lf 9328820248) (lf 1117002666804592712)) (node (lf 48930482233353) (lf 1876069) (lf 7114326040) (lf 828755799320117260)) (node (lf 12215181474) (lf 66528440295513) (lf 15301640282) (lf 12215181474)) (node (lf 140200551833759) (lf 3522869) (lf 100062672404534) (lf 140200551833759))) (node (node (lf 81605370723245044590002182) (lf 1827033) (lf 9328754746) (lf 126450683084884)) (node (lf 6375612447) (lf 66527500755045) (lf 12214501430) (lf 101166076461092)) (node (lf 4228243499) (lf 14093884496544902398014) (lf 139653412798566) (lf 4228243499)) (node (lf 14161584323) (lf 3342673) (lf 126450682921018) (lf 14161584323))))))
set_option maxRecDepth 524288 in
private def p12479 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x11743f4848508f10f661ec83cc8e6b1f6421c4485852a113c21884070f69117e22f8479090a1e0c39a44838626120a3f7c1f70fc11fb614b87eb84d209da3f4c0bb08f11bf612486fc8fcf09dc3f2c19d0fc70f7c20447e180ce00540068069017e03d23efc06700d605ea3eec44d08260b8a3d6c2d506790c263d683088fb70dd41f9447d862611f23ecc75507991f5e3dd8274828300f4039413f827e050419e47d5813e07dc0c5410b8302042c3bd47d3813e044404347d1813e044c04347cf84a2093c36847cd8f061cb23e5c6d701b21b0204bc0970da91f26011825100bd1f1e01f80be8f8b1e5413147c3882e113a05ec02f01791f060358086814f028c05386c28edf011c3b747bf8086007a3dec11703c11d463a583ec88530754396872f0ea1106616782e48407080c1144223883210a210dc21b0026088a3ddc407089d0ca6200841b05c60ca413a430b889a109418547b9867e0d923dbc43906c91ed621d827706420d923d9c2d905ae007a3d8c78903d91ebe1a983848f5b1094226416f8f060d82099c13302dd1eae3c18364881b10343d4c43b06c91e9e0338097010d1e96007814c83af071c0eb42f9820e069c03742f585ea0be419e4207840e0816102833c82d7018c0bf81c702d50f0e09687790786055a3cfc11b010d1e3e011822f04aa013c3c7805e8f370e541ff82668f2f07c40f04775823e021a3b9c19103951dae12a805e848b091402d47338752114222bc2c502490f3e0fd821c817b09cc05e41b9879e040405381b883930724399445387861d920f9c1f3037d114608080a70185112e1c181e684030ddc1f881ec83ff08040ff833c889301343b487728887026c01a43c7878e0ebc063443d81aa1dca217c35b036906e61d680c6836706cc19a81b8885b029c063442b81f61dd20b4c06302d1109e048879e883b096c3b5437f83021e6a186c36f06fd01460228050809b01140264053808a014a027c045009d0c2e1b8830c86130dc418542af86e20c220adc373055d055e024815681c7018407140c98092056a063c0470191031602380c48183011c063406f808e030202fc05f00dd0dee1b7837a83970dd40e5437d86de0df220cc43d08390fce225844882b3110c0ac43f187e60fc21efc3f307bd105e20c8416880f10642034425885e10aa20fc42f08490fe621783f8882710bc20f432f88ae0cba1f4c3e9084d0ffe1f483fe8783104c1e04411885a10421dec42d07790dde2298376889f11441bb444988920dda226c44f06ed10c62268376865f10c4197476580921d923b9c0a7008e1dca039c06700e505c6035817082df01ac0b7473b869a0da21e9c42f07a50a9e153873c8747043c3cb40578066015a1cfc10f010d05ae1cf816a82db01ac0b642ad855a1cca03fc3a300fd00de01b873a8e8b00dc3a24797819e003c39d439d80fe1e5c1ce476582fa1d923d1c0df0249054e022807f073a110c1c58051000a054a3d0c3fb04cd1e7e11782608f37040c030879a8f3b069c1e4479b814e069c1c34799830e021a1d0c3a100fd1e5e22183fb04c50e861d0838f00a11ce616187388f2b0e3c1fe4159873a01fa0a9c15302b110ce2258433065d1de602280270099015602280548ed70b0c13343c9808a1de420983c902ae002c002876a8ef301141c983b10ef11e4602280d5018d0f9e21683e687a3104c1e8443582661e421fac43507e91ce603f82670e720e723c3c06b0f0d1e4e3c481ee8f2301ac0bb816e8f1f0e3c1cc4169838e05a21ebc44b07ad1e360e881ea87370ffc1f4839a8f1702640bc818a8f1310ec1f64787827205c23c2c3630f070ddc21c844b08911e0619f8362887710f421d43a5874a01fa200c44b08011dfe0c8819c8efb0bfc30943cd8322066a0d7c11b035e033a1cfc07f073e0f3202bc09500ad0f1621a83c48eaf0eec1c7c435071d030e02380c2870f011c1c344458eae0d8a1ebc3d703350e5e22283968e670cbc1bb873308611dee1d0807e8ef3013400180c0806b00d402b47778eee01fa1d6c43507591dde1d183af01810e1e03f83a1070e0eb406443a988860ea23bac047004e023c06a8767809a1d8e03f876307150ed621683b487871d9c1e14773820203023b8c44307850e7e222839e8edf01fc1d08387075a030a3b6c0a9019d1dae060804d0ed30ea43b3c44307150e9e1dc8445074d0e261c483c882a70f2403f83890749053e0a7801102a5039e03480e68ecb04bc0ab40e7815e039a3b1c44307391d86098815e8ebf04c40b0475d807201623adc013003a0532223c44706ed0f8e03480e687ab0f541f14759827604f419e474f8e9e0f8a3abc4390eab112c1eb437f868e0dfa3a9c12303d90f8622b83e0858f0b1c200844b08291d461b7837e87ab115c1ea473f833a0f661bb873f07b1100e21e84028817115c205474f88ae10da3a6c09f03151d2e21e83d88e9306240434747801e006c10e4745813a015a126c06d040609321b6c34f06d91d0e1ab8228875f10b41d7474186ee107439fc43d089904de09a813706791cf61a783688e77026c02b440f8886103a39cc44307f5092e036824a8e6f0ddc0f5844908960faa39ac34305460d92399c457088d1cc61b182e50872106e225841a85630dcc12482b08e5f10dc22ac45708a91cb61a183648e570dd40c981cf0395) (ReplayFast.packedGroup 6 0x75e08181d6855f0c3c157447d861e11f2156c37305591dde0238776905308bc014804e8307060c04347478e8e02fa3d8c7b106c5209e0ee80868ea31d440f6430d856a0c32412c0cb036d19062f586408c5718ac17744178872105c2cb463985b2052417545cd8b9a18e23d4c11101e908161ad820482f705c40bd417582ce05d2300c37507b10d5e18c83130c0107961ab87a8825704440f2812a904702040c5476b838a06d20e5c1670395016e01c805a805b00b43b545e78bce0c742388043079d1e9600c87a48d43010c17446178c3219522f3c7ef063912ce14a84b280e700ec03945cd8c2e073c2f345c5863214920f6c1d103d9130e2e285c7052a17320e9c1d3098517ce2f98551053e17ba0f2c08303c91a060b3851e80e70264039464186b61ea231ac5df0f5517ae0ca8197003d12fe26084bf05461902260c29d052a13022e1c33f0d4109d6190827489c30b6417544c38bd607542e142a189c2130c15086808c57087416b82ea8b5b0c442d6461f86b609b40cb833c8be70a6414a85f28b7b0d6c19d81b489ab135430f862b052618d226ac4d505320a5430e40bf808202fa0e9c1d303a216f2056c0ab015a0cf2410c7350f01207e107874083cf020c0f3481d838a06da157c2d1055d1a1e1b783710d0d206e0df836a8647051427442e58422083c31d42b186e20ac216dc32305c908561ab833d05b6085240cc29d09310efe1ff83be8b6f0c5c18785b6902f0bfc2b545af868616ba2d3c317061e169a3c9c18f0f25204614b80bb0fdb10c439f84031021068605d81a08e830dc43a047e58ea61d463a8819c84af092412b45a18246129a2cec59d0b411cc605d827a8d430d94397837c85430a8432346958416097c14982c7858e1fd233ac0bb0fca1fb2338c46f05d116260a185888cdb0dbc1b886a08cc70a7423b45d585660e122d6c26904920a4c105825f04ea095c1fc84048b13082417745878b0e0c6418885888b0f175418985868b2f165c18c83110b4d165e33183130b2d105e20b85ac82b709240ad441386e2104a2d6c67106220c4c2cc459b8b5a0c44189859a8b5b19b418c85ac8cab1554181853689c313842614619852a0a6414e84c08bcb0d0c1a085d889c30a5c14d865489ab189c14f861889871384261829309a9177e19f8343068217922dcc081010a04ac3f0440b86e60dc42ef42b1888e102c15845a38b720c4418985a28b7316e418c86748ce316a418c866888270dbc1b9869487af0dcc338432b8e6210e419583d686470c8c2094815828a13b216ec35905ba0cf23f8c14509e9148e18285228f6f0514275466186220c3c330445d862e0fca210c45d084103b6076817a8e831d0423e4277817609da3d6c31504221f5a338c2690fad16be0c784330f6d11de05d847684f71f9413d434985221fca197c18f06920cba226c35b0f590f761a083dc86ef0a543d5419b831e066a0d0c1a106ed109622684250b5d1676187859c8b5f0b4c15745a18b5e0c5c18a85a08b5f16bc18c86708b3b0c4c188859c88ef11dc3f843dd85fe0d8a13cc3dd07be101c1bb832504f1106e18a841a86170c4418547bb8f7609ea409c37105a20c3c24147d98fb20d921f7c353067907be1f781ee8f2702ec0ce47738f260d921a3c34703a60df21eac3d50ee510363a7877282b70cfc14a840d02b51fc61b284390eaa10043f84811865a09da407c2910fcd1ed63da836690130dbc404480d8f7609e2185c2d306151f663ec843882b709a40ad47a984da0cf21f6c7a907d9202e086808690130fcc21c878086170dc4185447386de0fcc21c8472900f10e41b0480586e20c3c40247f18fe209da402c2d10615200e1b7833f0f5520063c1836688530d1c214416b820605aa20dc2ff0835042e024810a8f47023c3d141d782fe075a216c10508591dae046876a8f1f02343c7416982fe05a220ec0930839112e08f844a82a3006400781508fff03543f447fd8ed2013a3fdc11f07060af23fcc211041e14d210ac2dd003d00c6018822d05c208523fbc09f02550b8e18a82e288370d04167841b06c51fd61348274882f09a4200827487df105c1f740a38146030a0d0c3df03411dbe0ac876f0716000c02647f386960da2093c0d701f6049a23cc44508f11216242877e8fe30cb40ce47ef85aa0baa3f4c1810f391f663aa81a08f870ea4037437b867e0dea3dac3d708711c461a881bd06d5122e05d827a8827104c0cd43c7878e0322244c7e30efd02561a5836a806700cc04a4245807209120fec1fd049510b615580e2820304042164487820e031a04ac09500b1120e2268425055d12060b08017010d106e21c841b05c511f616882e288ef0c8419187e688eb04443e04473867e0d82238c2d505d1056e15a815a88df085c10c801e88bf0614036443f8e96066a036c46500da11b43f7834f869e0daa165c7c3059101b63f782cb087e01b403584810912122c0b382490e2111762038274887f0b2c22e837508be0a5421f445f88be0c4c243443f86ea1cb421c83f30632120a165c7ef08de11cc1a18477059609a423a42cb852a01b40338365087210fc200841708fa09d409082cb08e2095412786e2890b0f7c220836488fb019c03480f501721fac23a400d80ce0034035801708f705440bd441388260f6a23cc18f033911761ba847d08f6)) (q (ReplayFast.packedGroup 6 0x600b86a300de0ebc1c883b1071202bc03a8000802f01bc1d983ff0456005c12082430d8a1b5436886d7058a093408040af8456054c028800502ad01be00c86c100de042407d86d90d8a005c351807f80321b04050827f0f960312037c0190d820284063400180321b040a980a1002a00c404388330112027c36a86a30d8a035407d806f0eee0ebc0008391027901260d381568033006405980b105ea0c7200cc0150062021c04480190d9e07a43648049015e1b0c030815300360de41c186d9020a092c369825d055601fc20882b8803302cc05882f500360a1400d8203050202bc361806102a6040c0f486c9009202c405982b7074a0f4409d83e7076a028400c8171063a1b2c1bc8381025e071c0eb8169067a05ac07181a9034a0b3418982ac840702bc361801b02760ed405080190db2092c369842d038e080a15bc28d0db20974142c24b0da504ee14080af0d86040c0f486c9009201840a9813b00fd0a0608586d4840705c436541e98eba05f20f3c2f705fa0cf20bec01902bd054e0a98155803220aa0a9c6c902fa1b2c00c817080ab1a8c11b82bf0216015412d810b0f35001e083838f008e042c3df86cb0716001c0ac81810f0e1b22093c10701aa047c093810b027b01dc027411f804e1b1c17d875e8203042c36986ed04b2098207bc08f01be013a053c03108b620ca018c0a70d4600c411583c6814f00c436a807784721b6a018c6d50062096412686d280631b5407b81010d8a054c35180310d9e046c08b811f0d82029c36c807701860ecc1ff841c80ef035c36b824308cd00c636a810b006201dc08086c50b9a1b2402480f7030204f4360811d0e721b6209ec5cd0d921b540858181027901de36a810b0b9a1b2403080770d86045408b86c1027a1b3a0a9c1010d8a1b5408585cd0d92054c0308001000e1b0c08a81170d821b3c06a87fd05f1054e36a810b0062173436480f7050a054a080c6d5021600c42e686c901ee040408681110d461b0c36780610302054a085c09101260ada018c2f10daa042c35180170d8a055412082430db61b4436b82c50736093436a85cd0d92012407b86d30dda07e413083fd07f60fd40ac803102fa0a043634155810608a4009805882170bc436a85cd0d92012407b8155021608a410181fb0da601943e7839c82ab1734364818102aa1b3c1d183c303cd042e17882c10dae07a436d810b00020e7a160c0f7047e1b4401482c107370184361811707350f1e041805c850b060436783a3050a0f0e3b480548747044408d86c501aa1b02195c17d0501042e2e686c906561b6411d805507160e3c1d4810b050a1b3a1cfc1e90b9a1b2402480f70ece01843618115022e0e7a195c5cd0d9203dc08e811f02261b0419586ce873f133c367432b8ffe1b1215bc6c5002e1a8a142c0f70236045c14286c083cf044408d81170d8a079c3604285814e030a140c4350d9507a636b87cb01be043c36241e7887a1b0a031c32b00c61b2a060c2fb018106e619586ca8367027c1cf417388b6021a00bc101002e20aa080c6c908b6026c0f3810103ee07d41cf81b28203079c0d1845b01361d340b981010fa620cc1cf86cb0d9e0434360812f0371079e22d83a30d821ef43a6817302021f4c41986cb0d9e043409781a7037306e43614101813601ac23a86cf010e0e7c0c0810d0d821b0c0d3810107620e240f3812d02ad079e01b86c6827b041c02381a700121dec1c383c500160322004c00700120f1a09dc6d504b61862060c09d0d46027c36286d501120f0c36480c108560582093c7690f210306044809d0d461b5404f86c507861b240b08089013a1a8c36a809f0d8a0f0c364813b027a007406a80fb008a08a4140822b050a1b5c22b86d9058a0e2c1c8838f0752103c1de87bf01820adc09386cf03460de40f481e68857096c14286d88787018c06a80fb02fa0f0c21587e90346096c36686cf0db2112e0f8844a906b035406786c08e73096c39c47978f2e1b32419c09d010d1efe031817f0ef507fe0ff87be802f005c04e85cd010d20c608887f68f7b07dc366479d812201423aec1b10d991d3e0d686cc8e5709043ae467d8f7a1b0a30cc28d0db1133e36087cb0f390a961b8874e85430a8425f8619054a0a7c26745cd8e560bec2e681df063918a614e82a30cf918262ad81d10a250a2e31481d10c110a06140827d06790a16142828b0eb1173617d816483a7074c2e641b9837205a23a7c37306ea183a376c74f0dda094c36a474f84aa093c369472b85f60e6e2ea831c84c70e6c131446b82c206ea0f7c12303de0b22233c09d00b90ac618882b088cb1cb43a7872a87b30f64232445b88d611a422d846508ce20a60c88674902b008c183808b07d20e52375c0d30dd51d460c88750888b007400d819883370d0c222819a8f0720542b443dd8f060f7216dc31705b51f7616787dc8f6302444144741861e1d0233fc3430f61134633f82a309a1137614a829d09b920be1128554905b0d640dd41eb839e07aa16dc14505b5201e19488068c83190400f45d586a60aec1c2437b856a0dea045c08b00a1115e013804e8743024c22b432b8272057a16dc32b063e0b6a195c32b06c50b0602283a082c71d640b14031849e00c2051c109014509ce16080ff0f45084e1398212839b07342ea413f827e05c2415c2fb02c1) (ReplayFast.packedGroup 6 0x6b400582ff102e146c24e852f0af6048c187837505960734100404d809a15a419f85190a5a154c3c6829507d9013617f88170a361274026852e836b0bfc18a8546835b06b42bc41a988b606a40d8c1570e9106a606a8185014f002c05385790f7210e421b875508aa06a41bd855e814f06b41b782ff035a06c42aa851b093a02ec05341b185fe0c5c27841ad85fe15fa0d4c783102e0f34308400b80160bfc314849a834b069428741a788b61d2206ac0d5030a167418d822502fe067c40140d5844a03520d2c3050a31035618d817f06de067c06a417f834a14fa06ac105067e170c0e8817f01aa0ddc28b41a5860a15e20cfc4bf032b0c1414c855282ff0a2c18285ee82df09ac10a40a788e610c43dd874b05c2029a059c4bf016605bc3dc843708aa143c0ea853b061a14e2059c0b300aa05dc2e785c909861ee421c845d030a16120b7c0550a7d02ce0bf816f0166065426a861d08520ad430d41958a6e130409c40b382fe05bc2fa80b310060c542f6416f80aa17ec3248343098a0a740b7417f80aa173c2dd85bf0b8e0134255415582aa05fc128824f0dc105fe38a82550dc50556372871904a61c5a083c3f3021502d610880b5063e0c8421082e280ff09a405d807f04ed02ce2f985f880ab14d429b8055016614e4108831502fd02ce18d864d0cae19641698249062205dc24140558a6a05dc059864d0c7e19441728315086210ec201864b052a0152059c19f034a0c540598647034e041a059c31b02aa02cc0ca865e81670c540bb818101650556108831502aa05dc3ee865c82ab09240aa41a782ee0f720d2c19f02ee190c32d82690cb20c4412482b10636195c1a082d303920c2a0cfc5f50be217dc0cac24910250606168824904d208443eb8741056220141af81c882ff0d241eb417d8e4a1c8415586f682ef0dd41b885f682eb07d4418416f817612120b5c3110f0902d618a80b482d30d041a1850682cb09e40ce8327065a20320afc2d902620baa0abc1df0ba9055623e8223055d054e34b81670c21051e034880a827b0814320413b8dd61ac209cc72d0e5e0d1a060c0c101e904be14a84fe8207040c31c846e825b16dc2d883130d39049e15a869481c70da414880e2823f02ec071411583f608a2088c1110ba9042e20a83eb02461d4c0e682c8820f0c6c322410382060ba2082c5230a59040e3d9814b05dd040631c867081cf0eec1d6845081c712243f5406f867201ba06ac519061e1472064c18102fe1c02063c1c500dd01fe3f1819e809b048c03f402980520132062c31302e9022e011808a8183045407340bd832a0b7205ac211052a201a059c2ff0cb901fe0f6878900fd029e0c8819e80df01bc0db40a18df61bbc06a86ac813f0d0c3c2409786ea064c219407f85461ee203ec7350f7101ee07d812480f30ce40cb81950ce101de187881e80c7209c030c5d5010d015613a836480a307841c2404d84620126139875701ed00c606d83a1074e02f2013c29502dd006618a830f0cd1005e00b833f0acd005e18d83410d15002e26e84d08013131c26482950999001e19c83310369001608b87a8800300040d180170d92015436080190ec21b1c06081b88003005c36480550d82006400386cf00021b2c06086c702620012000c0170d92015436080a70d46002c36280d500320224000803102720f8c36184490042009c36381770299001e00c86d5002e1b2402a86c1014e1a8c00586c501aa002403e80790112047c026838b000e1f0a00bc0550d82029c351800b0d8a035400c8089002e1b1c3bc839507fe00240c086cf0daa1b6c11c841d0ff61b6200bc32b0011002e04f80188013005c004807b00aa1b0400c8089014e1a8c04f86d50d8a096c00580d50db21b24366844b0fd21b3a00bc0090346002c36486d504b61b6403d80550d82006404480a70d460f2413f87ca8017029c35182fb002d002602486c90012015436080a70d46002c06a86cd0d8a06b40f9400b80160004018806100fd012600c80550d82029c351804901aa027c36240498012015436080190112029c351809f0d8a03ec1e486cd034607c400580610cf9002e02a86c10032027c36280fb0112029c35180450edd002600c8089014e1a8c02280550d821b3c08380630ef60f141d680090d92069c024800b090d002600480a70d46014401387610d8d014600480550d821b3c08380a70d46011400c808900c605641c5800100621d9c41a86c500a2025a031c00900aa1b0436780630d92069c231406380c6002605080090d91014605386a30032022403b80508013002436a40af826207fa004c019014e1a8c04f80088143006402a86c10d9e0224000803106fe01fe1f186c280ab006405386a3013e1b1402a80df00fd015636a82830dae0a3436c80a700a901fe14186d6801300243624075825a009c3ce814707820e4a037c75902c1006622d8031010d005e018848102ca027c36286d500131b340d181b1035a1b0409386ce800b1d3c0af4001800a1b2400c86c10002069c36781a300621e5a002c001034605f2000c6d50036000411482f10032054c08580090db209fc36b80a70d4601fc3e5823707620ebc0aa838907221b24027800501910026085801b000208a4178826d00321b040a980a10212096c1c3806100121b0c36480b503cd000600081550d91))) (q (q (ReplayFast.packedGroup 6 0x32a097c44f080e068414b85890915047e17482eb008604f2088c1450341041624982110929032e0cb882481830dd41b884b6815f027c00440a7827604bc303409f85be0614039c14f00a101b61b881ac80a306140038051001601b418d816d049a01cc0d882a50b3a11840a283d880e70a94003859d00e620043c282a3022101b60c2805100da0732039c7830b5619ac344869702a61bf2038c18f032213e2037c54d0ab6029c2b84051830a002c00380af09ee0b6c2bc40078fde01c403987df02060bac003805106ba0cc4037407385de01440398071000e0d74175821910460d5403787b280e70824005809f00e501c606084e102f601c431540c180160bbc1ae82a1041201ce1b3841700e501be06581c500dd02ce1ba83710c15027e04f81df020a1e12003c7ef000d025e0ae81ba800f06140598051000e07c40fa87e103120bbc2708097028211bc05480c0800f01441ad82eb03120bbc270800702c20ce40a081f70376030406580be80df0cdc037400785d613840b080068167061402885e706aa076c3f784e10312058405982ef05d607dc0a08747067203040dd40b383b6058400382ea812f075c175405180120614028840b0fde002c2c380b280a300240c287ef054a0d0c0058363016611e421c859700a2077c200811f041209c404b411f823e165c3fa8599062216a20b1c6090a4d02be19f836f0f021e1421c816308ba0c542734051815e0d5c028416389de0c642a2411b86aa16f408d81ba82770a8c25940b3900202cc3c2412f853a12d208fc59706320c4c3fa8668823709b414381af070904461a084e281670d041a180b2820b0dbc0d240e5851206da06cc13b0de1035e15586ba81ab07940b7801e818f1c2c06c86ee8173010410f409f86820cfc0cf4097812e0b34176407580661ab2028c3110b15002603a800900a212c414e85da80a3002403a80b909a60a5426f40098012014403a4009801601d405c837106ba0024188809e8173002c05c8075018e0a8c14e8606818f0d0c1b1843707c2064c0e781ab01ae19fa05cc075017212ec14a84bc817301d414e82a30c4d01d603a85090172002c1a1836108820fc403a81eb0a3902e6298807580ea123403a80b90622198c2e840b9801602e203ac00b01ca031c1ae81c300ea0d740e1800b01a901d63f7800b05d60cdc198816300ea0c4c03940e58286066a03ac2df04561c7417786ff0e1e091435980750e350356154871c818f031c005834306c210e43aa83710f9a0c4433087930995031e1a1830f06e21eaa05cc371100102d602a8648815f0d5c2c840a7852a02d203cc371061101ce00582a51001014609780c6801701e4028845b0016040c0ca804d030a01cc0c080e50252029c0a1878b022203d405c81690fb1029e072863905d605ec07980a680e7065418e400b80a206540c281a7009a06d4082800b00e5029e19b8339066202dc08e811b070901ce06a81c902ee15141b283110882047c1f881ea80a3079c0538195009a062c041812906a6014415982a5009a02bc1a087ab00e6166c0f784930622127a057c0af0f9a0fcc2f085c1021612ba0c5c1e7031507a611f828e83cf029c0ecc45b039b062403141c986420d0c1a085e50392174a082c37506e21df40824177809a1eac1908343068217940bb81c98f5a178a053c0a70b46104c0ca804d027218d2053c129014d031e256829d0bad029e053804d032a177c063880306ca050c2cb843905de11dc200820903731fd424b41b58a320bfc28d40a7832a029a0d3c52d05fe14ba0d2c3710d0e0a5434d419f8d0a0a5434c40b38bc20a542ec40af816602ba09cc1390ae10656112807882ff0c4c34f4177809a13f20b3c5a70b4a0c4c3414139852a156a08fc04d0a1104161ba83710c2902ce18c83110b6902be33985d30b3e188c05785fe80f3041403c865500f2013408f861702ee02cc29e853905a609a42d7411f82ee172c32e86530c7a0a5418887cc820b01e432a8079060607242bd85470b5a1582059c04d09f501e603c831b0bcd02be0b3846480f30c6c0bf819f00f202bc0c281050272013428240af86ba013418280b280f305fc1ae804d00f206540594079809a0d740598305034a01e42ba84ef03aa059c20687b880f3013427d83050a0901ce2e284e706221652026c11f034e01cc1aa804d06ba116c0ab8079010e062404e80af043206d40e281cc836b116c06587b305120fba057c2e905de091c19b82d7050602ba0d3c11f022a013408f815f85d20b5c114411f863601ca00dc539023e143a009c01d0036004c22d846f0f660ba2063c0c71006165c03e80bb06ae1292063c33f0fb101ce039831c815f116c03c80af018d04a6094855105461252094c295103102be22d8079037207c40e64073809a06d423887ef08b601e41ae80af08e208643f7845b00f2069c0ec8129030a01cc0a687a50f8e057c060882c83bf166c14a85968373116c0ef82e9008617ac0dc81ba83bf0ce40ef41d78672075a0efc2d908d5075e19881cd837206da0e4c3030ad506e60af8160836b179c02640af85aa0d6422d844d0c3e02bc144881c835b0c44124842483530c541f9418188b61e6206ac2a505fe06d42bd85550a36151c0c08560809b06a406a800b009a06b41aa81b9093615a4296857302460d043b941b9809a) (ReplayFast.packedGroup 6 0x97c24a832907ee08f2017c031054e12640018495005e00cc251402f805a126c1538003060200ba019c493024e125a018c4a1005a126c24983151006128c082841b005f0c6c24e402d805a00bc23882a702bd00be01682a7041200bc16b82d5045100be0188291092a06e4175814308120f7c01740318e7a00b62508007028604a424a8499005a128c18d849d06820d9421c8755005f0f34247402d8942124c24f815b092d00ae19d811a80370c4412b4003892214dc001801a804305141e683db07a6031200fc6a105d5004e18c8430800714ec14b8536800300ac011800f054e08ac0d180cb0006116c019802d009a004c01a80310dbe1a943b2802f0ee2007c1c58021007e014c00080bb0ab100d601580cb0046116c0098149026500c6015800f005a013400181a305be08ac01886af0eca0f2c1f48306806300b402682df04562052017c35b026a00c2016c0330056000c0d1800f04561acc017802d0dcd00ce015802308b6032c1ad803b0f6604043ad814d0bd600c60728136805f10d4011402d8e26114c045402b844a1d7c01140298312117c0314023854e001c2ac80230b0100962a583110d0201e2011c56f0a960c441b8812f0941003e3a2824105dd000e384870f00061ba401686ad004a0934383800f04b2024411c804f072a0ffc01186ef051a0a0c133870d057e1c2a011c00f005a1ab4387823900061ba40128091009e0e2c1d480290df6008c22881470de500a638480290e0a00ac017824d0e0e07ec01c402b80621c241618093049a1c1c12e80ff001e09941df8124805300bc01586dd00621c24161824d0e0e003c0148074805f00c438482c301260934383825d00061ba4007822b00661c1401781f9049e00a413086ad07fa090c1fa82130e1500ce11580310e120b0c07f80030dd208fc120870b0d5a00940404031849a1c1c01882590e1100c604d870b00620604356802b007a1b72018c0410e0603f404d870b0e1a0934383806500061ba401180310d5a009404780f7008a0e4406483bd0f8200d416287088063000c374870d004601043818049008e012c06487c102321bcc05280fd01361c2c384802b006200cc36e40478e1a011c0c9404b80821c0c04d870b01fa0934383806502b20edc0078056808b01143b180f680671c1412080328093024c38440418e1a00ac36e802300ce1dd201ec22b006500b604c802b805a1c2c38480030dd200ac126870704a209640cb805e805b1c24020824304fe1c3401e83ab072e00b402d870480831c2400786ad0f1e1c1404681fd04fe1c1c38687c907320eb401ec0030dd2003c14180a30ddd00e6128821d007a1b7201ac00f023a044c377807b0df500a63d887950279000e384802900821c2c16280030df500a6020870f06da002c2b7400380061c34089802302e5000e00186ef015200a405f870480071c24020870b00ba08ac007810900721ab401a83a90096030c37d8003009100e60148038806b08ac01a404b801e012a01ac09104b60afc3d0402980821c2c01180590e1a01a437d803500521ab2034c0690e11016603586fb088601ac37d828d0dde1c2400786ad00b21ec2025c3a9009501ae0c980fb0e120104385800f07420ee41cb802d0dba03ac07386f280831c24011806b0082003c04487050f620e441de86fb01261e3c36e80eb0de603e409282c3013709fc3864089847e0172035c70900ba01a411f870480d301a422186ac80d3003c077806880bb0d3c02e40698f1e1b7202ec2a90e160db4150405981d20e2c39986f280af0e84384404b88a203a43794041806a1ab2007c709001e015c007804b0df6010407786e880830224356400f80ba1c1400786ef00821ab406380d30dd207ec11f80b90e8608a416a80ad017d010602e80398e0a008c395400f80961bec087805d0e0a008c01c80cf0eda003c37482830e160374356824100b100e602586fb02ea116c02e870500821ba40fd828302de1c2c01c80dd0d59010602e870500961bec22d81fb008205d40b7405f811a098c02f405d804601a4115822f00ba1ab2034c6dd04aa012c37d806b02ea01a2035c04b0df6026c12a808d04c600b2034c70300d201ac3798701038e11fa04dc25b0fa21c32025c02300961ab404e86ef01a2026a04ec28300961ab4011870b01b6026e01a86e88133015c36e404b8242012c050408981a603740ce86ee810303dc1c883bd0f45008e04c80810136008c3e886fa80470274356802301be1c2c0ca870901ee0e341cb819b0e0a0224128818a8337027435680df0e16008c0ca80f7071a0e5c016870883270a3437740898112017a0c5c1fd0e0d037e13f809b8e12020c386825b01be0b0c37d809b0f4e1ab436e818b032a1c2404487c50115062e06f80830e121c3416186fb0f4e062c36e40df81321c340c9870904b606540cd83fd071e022a04cc0990db9028606f80a1033b0a0c385419b832a1c240448266831709440c54197846a1c3a0cac7090e1e08e40c9c09d0d59062e1268706830308ec387417f809a0b6a0bbc1dd0ba905be2f5842e82db0dd439b41698fe215da0aec17f0b65052e1ea877e821702ec14b810b0eaa10040ce832d04ed025e19d8333012d05260a58149003d010e021803d02f5053e00583628283020c0f0413d84b2093c213413b8b2616842d540cb86b6)) (q (ReplayFast.packedGroup 6 0x8600981bf003d003e00a800f0af200b401085710ab6104c4084021861e160a009c015005a003c00985450a8202ec013803f030a139a009c185002a004c01680bb004e003c39e82910041004e00a801f001e00042ad836f037a13fc0c781850046004c2744027802a0c9c192880f0e7900960078014804316743f6401f869e0052008c2a70029000e001801f0042009400880330d51009638f82ab0de900860128021004d007e00f802500421ada00fc6bd00221c8a001c02f02fa000c01a4015803e00c40008051002a00aa018c0bb0059005600b8031002a012a018c031002a013a018c031002a0132014c029080900f6021800b0fe900d637c872905561c9a019c6b905561af200ac311002900be35f80d70d5500a61fc801a800708bc00140258472000a010c22d000500461198002801b0a6c001400b8526000a003c00f000d0006000803d002e00041aa800d00161c441b482910022154c01680bb0042038c28b40218cea042c0c885e8803b184c27288290d2d00461b9801109e600b42b68531062e041a008c30f06e600b40088191004213a433a84ec8023145c083850c80170034000800b00a60152006c001030e00340194007803a0044110400180020d2c014881a8003011c00380010049001e003831500b2014c0c28049005e00d40e7816c80b3001c18a805480af097c00140558c020122018c1910061001e00385768057001c0154053800e05a2028c0070cd9013e0038664809b001c337404b800e180a024c0070a3d011e003854a806b001c299402f800e142a00fc0070ab100661808002802b001c2c0400b800e00f409640098c260c4c2c74007800e011c00f85790a3200242a9829500fa050c3dc8051009214b2003c129000e050c00f841300160d9c21c8755079a1444290833f0f0a0c4428e4009808e15a4004801908721d540038143006900260048015009613b428185170ae201c40ea802f07ca072c2b6404b830a0022023c0af003e0134023880900dd011e18783150a91010e1058002804f1a9c15586b480470c8c2a94017808614a42a1804b0006009c016804f001e005c33b80470416063c0114017804e150c0168017062a159c1b781850a9e0444275404f804e1c4429480438aba00b409180430a9e02ec3a885148087009c2b380170085012e15380268087009c007855e804f1594013801f0acd009e01385650012158c2b28043009e159400c84390eaa0f340a180070095013e02785630aca006421c830f0fb5013e2b2801908720dbc0d485fc804f159400a85670016009c410814300a1009e2b280150ace002c0c2833f06de183c28b858d0626009c302404b8aca002c34987810872199c18887da809311041f8878c808f003c2ee40438016202418885fc807f0c5c08840318cea00b200fc01f003210e4018803d0802010c1ba80a7007d010e1f981670cc6011c021830f0951011e253831309c900fe19280b304ee0302018c0150b72061c019401f801200560c2802502ee01cc0068182801f003c174801f054e0f3a007c2d505ae0a9c1144001830a00040078031001211b40f183530282021c08b879f002a081c114824b020609b405b81e901e600fa018c7af0639005631c833b066a0ce4222819905d202c40f48228801f0c6c02340018c7200040078015010a0c7416a801f01a9005615e800f830a00f415d8009037e025423687988003000400782bb0f31003e0008639002a00f40cc40018002021415e4001830a00c40e285e70206000400780ab016200240f181d301b200b2018c339003e0cd40c2836b037e17ac113831c804b00f418d81d900120d4c0df836b0afa160427a82d30049006600c8030808f08942f34031809a0d9c3c08138803301341b38031068200f400c855105320154112856a803300f4026836700620d043c08295053e20bc05a401780320c6c3db8561003213ac18b8379002e011c20c842307be0f3428a40478602158200cc37905be0034023808302ae018c00c404785be011600687988033153c00b8019041e1cf4148848b08120f7c3c985008033159c1a580190ace005c03b830106361362011c29b0e61005e2b3801703b2008c328861b0c960d2c31f810b0059008e1a982a70c5e00b4347810b0cf50066346862d0cf2042c26d4017802e11a40e64017802e01542f8863b000e050c30083110c9d005e00b85fd044a18341a0800b054a05ac307401780320dd400b8143000e199c005869306221e141a082250d21005e1e683df0882008c00b814e804700640c8800b00121ed4151802309ad006600c85fd0636183420d82110c090066005837500321e144008017052a153a009c43f0025010e04f817f001101060088042807f07040aa854a807b0c6c011811502bd008e22d802280571cfc0c8851e80470a9c01181db038a0002011c02306720b6416a82a706aa01840b081890ed5008e1748023054e00ac175402385ce008a015c219042e17ac1ad82e7023e0cf40988001038a076c015403b82a21f1a01cc0bb02c900d61e685168067055c0434031809a0d8a017c3430876053a016c02f005a04a4250402d805a126c082849509260c540b2802d0936124c18a802f05221fcc251836f088e1254137873b06d212741a882cf065e1232017c031005e00b424d8493062a0a9c0018499041a) (q (ReplayFast.packedGroup 4 0x9fc13e8003027e03b2002c03b028600340268021002a005c134800f0522001c02280cd02f20bec07a8005105a038400e818d056201fc265400f802a1fe4006804d0522005c3fa840304d20a94000800f00561eb41878548802b00042a9800b0aae0c3c289804f02d9003600a8555005a00643fc800d0176006c0c8827a8037005428d4019802a15ca005c0110016009c02b80328017011c02187f9002a002c024803f009a0a44017801700521fd2005c04700861fe40058043006a0c3c01c80308017011c00080430ff2005c021800b007a10141fc801b003e008a00ac01500320d1401b8025005a02ec020837d08b21d543bf85188083009402381d10a31006600c80378a82005c0368556803300b4000800f00220d1416780190ff200342458405083e0bca015c36f0861007e15a82c680271fb419283270fcd001e00f87d501e2007c012802b0002004c003845b0366005c01b817b012e02f201bc24d00a204343e880370022000a003c007008205c4078847a802b00040074007800e0052009c0130255014e009813a80a3004c3fb404f8026058a026c73b0029012e1a680148093004c3184047802614b2021c0130a4d00fe0098620806b004c312403380261492018c013097100be00986328057004c0df4027802614aa011c0130c6d) (ReplayFast.packedGroup 1 0x880250016003400a8001009a0a440078003005a02ec009815d001206440e8875102961f940a980528007086c00b800d009a012c233824d000a)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok12479 : (runProg 6 (evenMask 217) (s12479,get4 s12479 0) p12479).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1.H4 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z4 := (m.upC 0 0 [1, 4] (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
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
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z559 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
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
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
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
  have Z864 := (m.sepC 17 (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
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
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
  have Z2944 := (m.upC 56 0 [60, 24] (by decide))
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
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3980 := (m.poolC true [11, 19] [4] 0 1 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4152 := (m.poolC true [19, 41] [4] 0 1 (by decide))
  have Z4160 := (m.poolC true [19, 44] [4] 0 1 (by decide))
  have Z4164 := (m.poolC true [19, 47] [4] 0 1 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4753 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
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
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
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
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  intro h20 h26 h28 h30 h64 h76 h78 h84 h90 h93 h99 h104 h107 h110 h116 h117 h118 h120
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := posOk (f:=f) (i:=99) ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mpr h99)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u14 := (R u78 Z652 78)
  have u35 := (R u99 Z1765 99)
  have u43 := (R u107 Z2189 107)
  have u46 := (R u110 Z2348 110)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u125 := (R u126 (R u110 Z3198 110) 126)
  have u128 := (R u126 (R u110 Z3202 110) 126)
  have u122 := (R u126 (R u110 Z3205 110) 126)
  have u94 := (R u126 (R u110 Z3209 110) 126)
  have u67 := (R u99 (R u71 (R u65 Z127 65) 71) 99)
  have u109 := (R u126 (R u110 (R u78 Z2384 78) 110) 126)
  have u112 := (R u126 (R u110 (R u78 Z2390 78) 110) 126)
  have u106 := (R u126 (R u110 (R u78 Z2393 78) 110) 126)
  have u102 := (R u126 (R u110 (R u78 Z2394 78) 110) 126)
  have u119 := (R (R u120 (R (R (R Z2925 u104 104) u116 116) u118 118) 120) u128 128)
  have u88 := (R (R u120 (R (R (R Z2930 u104 104) u116 116) u118 118) 120) u128 128)
  have u58 := (R u62 (R u57 (R u26 Z2972 26) 57) 62)
  have u87 := (R u119 (R u88 (R u71 Z1165 71) 88) 119)
  have u24 := (R u88 Z1182 88)
  have u103 := (R u119 (R u99 (R u71 Z2022 71) 99) 119)
  have u55 := (R u119 Z2825 119)
  have good : Claims4 f s12479 := ⟨⟨⟨⟨⟨(R u1 Z4 1),(R u65 Z1695 65),Z3708,(R (R (R Z5538 u93 93) u102 102) u117 117)⟩,⟨(R u71 Z318 71),(R u107 (R u99 Z2223 99) 107),(R (R Z4528 u102 102) u112 112),(R (R Z5772 u106 106) u112 112)⟩,⟨(R u7 Z716 7),Z2669,(R (R (R Z5094 u20 20) u84 84) u109 109),(R Z7568 u28 28)⟩,⟨(R u7 Z1146 7),(R u119 Z3254 119),(R (R (R Z5188 u20 20) u84 84) u117 117),(R u7 Z1146 7)⟩⟩,⟨⟨Z35,(R (R Z1763 u102 102) u106 106),Z3782,(R (R Z5601 u102 102) u112 112)⟩,⟨Z387,Z2260,(R (R (R Z4766 u20 20) u76 76) u84 84),(R Z5871 u117 117)⟩,⟨Z758,(R u57 Z2940 57),(R (R (R Z5114 u20 20) u84 84) u93 93),(R Z7806 u116 116)⟩,⟨(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58),Z3385,(R (R Z5264 u102 102) u117 117),(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58)⟩⟩,⟨⟨(R u65 Z70 65),(R u99 Z1848 99),Z3864,(R (R Z5665 u106 106) u112 112)⟩,⟨Z514,Z2461,(R (R Z4842 u76 76) u112 112),Z6884⟩,⟨(R u65 Z856 65),(R u57 Z3020 57),(R (R (R (R Z5138 u20 20) u84 84) u102 102) u106 106),(R u65 Z856 65)⟩,⟨(R (R Z1442 u84 84) u90 90),Z3495,Z5438,(R (R Z1442 u84 84) u90 90)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z2052,(R (R Z4124 u20 20) u84 84),(R (R Z5711 u102 102) u106 106)⟩,⟨Z599,Z2576,(R (R Z4887 u76 76) u112 112),(R Z6993 u28 28)⟩,⟨(R (R (R Z966 u67 67) u84 84) u87 87),(R (R Z3092 u58 58) u64 64),(R (R (R Z5167 u20 20) u84 84) u109 109),(R (R (R Z966 u67 67) u84 84) u87 87)⟩,⟨(R (R Z1600 u87 87) u93 93),Z3572,(R Z5489 u112 112),(R (R Z1600 u87 87) u93 93)⟩⟩⟩,⟨⟨⟨(R u1 Z13 1),Z1712,Z3715,(R (R Z5545 u93 93) u106 106)⟩,⟨Z334,(R u107 (R u99 Z2230 99) 107),(R (R Z4624 u109 109) u112 112),(R (R Z5817 u109 109) u112 112)⟩,⟨(R u7 Z723 7),(R Z2740 u55 55),(R (R (R Z5098 u20 20) u84 84) u117 117),(R (R Z7592 u28 28) u104 104)⟩,⟨(R u120 (R u88 Z1228 88) 120),Z3326,(R Z5218 u117 117),(R u120 (R u88 Z1228 88) 120)⟩⟩,⟨⟨(R u1 Z39 1),(R (R u99 (R Z1814 u67 67) 99) u103 103),Z3805,(R Z5611 u106 106)⟩,⟨(R u65 Z415 65),(R (R (R Z2294 u76 76) u106 106) u112 112),(R (R Z4780 u76 76) u117 117),(R Z6774 u104 104)⟩,⟨(R u78 Z787 78),(R u57 Z2945 57),(R (R (R Z5119 u20 20) u84 84) u109 109),(R (R Z7846 u104 104) u116 116)⟩,⟨Z1359,Z3422,(R (R Z5288 u109 109) u117 117),Z1359⟩⟩,⟨⟨(R u7 (R u1 Z100 1) 7),Z1879,Z3874,(R Z5671 u106 106)⟩,⟨(R Z519 u43 43),(R (R Z2477 u46 46) u64 64),(R (R (R Z4852 u76 76) u102 102) u112 112),Z6888⟩,⟨Z897,(R u57 Z3033 57),(R (R (R (R Z5144 u20 20) u84 84) u102 102) u117 117),Z897⟩,⟨Z1464,Z3505,Z5448,Z1464⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R u57 Z2089 57),(R (R (R Z4160 u20 20) u84 84) u109 109),(R (R (R Z5728 u102 102) u109 109) u117 117)⟩,⟨(R u78 Z679 78),(R (R (R Z2607 u116 116) u118 118) u122 122),(R (R (R Z5063 u20 20) u84 84) u106 106),(R Z7097 u28 28)⟩,⟨Z1044,(R (R (R Z3118 u116 116) u122 122) u128 128),(R (R (R Z5172 u20 20) u84 84) u112 112),Z1044⟩,⟨Z1606,Z3613,(R Z5515 u93 93),Z1606⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),Z1729,Z3754,(R (R Z5566 u93 93) u112 112)⟩,⟨(R u7 Z341 7),Z2242,(R (R (R Z4756 u20 20) u76 76) u84 84),(R Z5823 u109 109)⟩,⟨(R u71 Z739 71),(R u62 Z2780 62),(R (R (R (R Z5104 u20 20) u84 84) u93 93) u102 102),(R Z7646 u28 28)⟩,⟨(R u57 (R u26 Z1242 26) 57),Z3355,(R (R Z5231 u93 93) u117 117),(R u57 (R u26 Z1242 26) 57)⟩⟩,⟨⟨(R u1 Z45 1),Z1833,Z3833,(R Z5633 u112 112)⟩,⟨(R u65 Z427 65),(R Z2320 u46 46),(R (R Z4809 u76 76) u117 117),(R Z6839 u28 28)⟩,⟨(R u65 Z840 65),(R u121 Z2955 121),(R (R (R Z5123 u20 20) u84 84) u117 117),(R u65 Z840 65)⟩,⟨Z1375,Z3428,Z5301,Z1375⟩⟩,⟨⟨(R Z164 u20 20),Z1928,Z3878,(R Z5685 u109 109)⟩,⟨Z547,(R u57 Z2512 57),(R (R Z4863 u76 76) u106 106),Z6893⟩,⟨(R (R Z914 u84 84) u90 90),(R u121 Z3048 121),(R (R (R (R Z5150 u20 20) u84 84) u106 106) u112 112),(R (R Z914 u84 84) u90 90)⟩,⟨Z1557,Z3524,(R (R Z5454 u102 102) u106 106),Z1557⟩⟩,⟨⟨(R u78 Z290 78),Z2145,(R Z4212 u102 102),(R (R Z5739 u102 102) u117 117)⟩,⟨(R u110 (R u78 Z693 78) 110),Z2613,(R (R Z5068 u20 20) u84 84),(R Z7248 u28 28)⟩,⟨(R (R (R Z1075 u87 87) u93 93) u117 117),(R u62 (R u57 Z3129 57) 62),(R (R (R Z5177 u20 20) u84 84) u112 112),(R (R (R Z1075 u87 87) u93 93) u117 117)⟩,⟨(R u88 Z1637 88),Z3619,(R (R Z5524 u93 93) u109 109),(R u88 Z1637 88)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1754,Z3763,(R Z5588 u106 106)⟩,⟨(R u88 (R u71 Z363 71) 88),Z2256,(R (R (R (R Z4761 u20 20) u76 76) u84 84) u112 112),(R Z5846 u112 112)⟩,⟨(R u71 Z746 71),(R u62 Z2792 62),(R (R (R Z5109 u20 20) u84 84) u93 93),(R (R Z7754 u28 28) u104 104)⟩,⟨(R (R Z1282 u90 90) u93 93),Z3375,(R (R Z5260 u102 102) u109 109),(R (R Z1282 u90 90) u93 93)⟩⟩,⟨⟨(R u65 Z65 65),Z1837,Z3859,Z5652⟩,⟨Z440,(R Z2427 u43 43),(R (R Z4827 u76 76) u102 102),(R Z6869 u104 104)⟩,⟨(R u65 Z849 65),(R u121 Z2962 121),(R (R (R Z5130 u20 20) u84 84) u109 109),(R u65 Z849 65)⟩,⟨Z1392,Z3470,(R Z5309 u117 117),Z1392⟩⟩,⟨⟨(R (R Z190 u67 67) u84 84),(R u7 Z1981 7),Z3882,(R Z5694 u117 117)⟩,⟨Z555,(R u121 Z2542 121),(R (R Z4878 u76 76) u109 109),Z6898⟩,⟨(R Z940 u20 20),(R u121 Z3059 121),(R (R (R Z5155 u20 20) u84 84) u106 106),(R Z940 u20 20)⟩,⟨Z1585,Z3566,(R Z5468 u106 106),Z1585⟩⟩,⟨⟨(R u7 Z314 7),(R (R Z2161 u46 46) u58 58),(R Z4332 u106 106),(R (R (R Z5764 u106 106) u109 109) u117 117)⟩,⟨(R u7 Z707 7),(R u119 (R u99 Z2656 99) 119),(R (R (R Z5088 u20 20) u84 84) u93 93),(R (R Z7390 u104 104) u116 116)⟩,⟨(R u88 Z1114 88),Z3211,(R (R Z5182 u20 20) u84 84),(R u88 Z1114 88)⟩,⟨(R u1 Z1666 1),Z3675,(R Z5530 u93 93),(R u1 Z1666 1)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z5 1),(R u99 (R u65 Z1698 65) 99),Z3710,(R (R Z5540 u93 93) u102 102)⟩,⟨(R u71 Z320 71),(R u107 (R u99 Z2224 99) 107),(R (R Z4540 u102 102) u117 117),(R (R Z5775 u106 106) u117 117)⟩,⟨(R u7 Z719 7),Z2674,(R (R (R Z5095 u20 20) u84 84) u112 112),(R Z7588 u28 28)⟩,⟨(R u88 Z1222 88),(R u119 Z3257 119),(R (R (R Z5189 u20 20) u84 84) u117 117),(R u88 Z1222 88)⟩⟩,⟨⟨(R u1 Z36 1),(R (R Z1764 u102 102) u106 106),Z3783,(R Z5603 u102 102)⟩,⟨(R u1 Z389 1),Z2261,(R (R (R Z4767 u20 20) u76 76) u84 84),Z6713⟩,⟨Z777,(R u57 Z2941 57),(R (R Z5115 u20 20) u84 84),(R Z7809 u104 104)⟩,⟨Z1341,Z3386,(R Z5267 u102 102),Z1341⟩⟩,⟨⟨(R u65 Z71 65),(R u99 Z1853 99),Z3866,(R Z5666 u106 106)⟩,⟨(R Z515 u43 43),Z2463,(R Z4847 u76 76),Z6885⟩,⟨Z864,(R u57 Z3022 57),(R (R (R (R Z5140 u20 20) u84 84) u102 102) u109 109),Z864⟩,⟨(R (R Z1445 u76 76) u84 84),Z3498,Z5441,(R (R Z1445 u76 76) u84 84)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R Z2053 u56 56),(R (R Z4131 u20 20) u84 84),(R (R (R Z5713 u102 102) u106 106) u117 117)⟩,⟨Z625,(R Z2581 u58 58),(R Z4889 u76 76),(R Z6995 u28 28)⟩,⟨(R (R Z967 u67 67) u84 84),(R (R (R Z3093 u28 28) u58 58) u64 64),(R (R (R (R Z5168 u20 20) u84 84) u109 109) u117 117),(R (R Z967 u67 67) u84 84)⟩,⟨(R (R Z1601 u87 87) u93 93),Z3589,Z5494,(R (R Z1601 u87 87) u93 93)⟩⟩⟩,⟨⟨⟨(R u1 Z15 1),Z1723,Z3733,(R (R (R Z5547 u93 93) u106 106) u117 117)⟩,⟨(R u7 Z335 7),(R u107 (R u99 Z2232 99) 107),(R (R Z4660 u112 112) u117 117),(R (R Z5818 u109 109) u112 112)⟩,⟨(R u7 Z725 7),(R Z2741 u55 55),(R (R Z5100 u20 20) u84 84),(R Z7593 u28 28)⟩,⟨(R u88 (R (R Z1229 u84 84) u87 87) 88),Z3351,(R (R Z5224 u93 93) u102 102),(R u88 (R (R Z1229 u84 84) u87 87) 88)⟩⟩,⟨⟨(R u1 Z40 1),Z1818,Z3806,(R Z5615 u106 106)⟩,⟨(R u65 Z421 65),Z2310,(R Z4801 u76 76),(R Z6777 u116 116)⟩,⟨(R (R Z809 u76 76) u112 112),(R u57 Z2946 57),(R (R (R Z5120 u20 20) u84 84) u112 112),(R (R Z809 u76 76) u112 112)⟩,⟨(R Z1364 u28 28),Z3424,(R Z5292 u112 112),(R Z1364 u28 28)⟩⟩,⟨⟨Z141,(R (R (R Z1919 u102 102) u103 103) u109 109),Z3875,(R (R Z5680 u109 109) u112 112)⟩,⟨(R u107 Z535 107),(R (R Z2480 u46 46) u64 64),(R (R Z4853 u76 76) u102 102),Z6889⟩,⟨Z909,(R u121 Z3045 121),(R (R (R Z5146 u20 20) u84 84) u102 102),Z909⟩,⟨(R Z1469 u30 30),Z3506,Z5449,(R Z1469 u30 30)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R u121 (R u107 Z2123 107) 121),(R (R (R Z4164 u20 20) u84 84) u112 112),(R (R Z5732 u102 102) u112 112)⟩,⟨(R u78 Z683 78),(R (R (R Z2608 u116 116) u118 118) u122 122),(R (R (R Z5065 u20 20) u84 84) u109 109),(R Z7128 u28 28)⟩,⟨Z1049,(R (R (R Z3119 u116 116) u122 122) u128 128),(R (R (R Z5173 u20 20) u84 84) u112 112),Z1049⟩,⟨(R (R (R (R Z1628 u24 24) u28 28) u30 30) u64 64),Z3615,(R Z5519 u93 93),(R (R (R (R Z1628 u24 24) u28 28) u30 30) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z1734,Z3756,(R (R Z5573 u93 93) u117 117)⟩,⟨(R u7 Z343 7),Z2253,(R (R (R (R Z4757 u20 20) u76 76) u84 84) u102 102),(R (R Z5824 u109 109) u117 117)⟩,⟨(R u71 Z740 71),(R u62 Z2781 62),(R (R (R (R Z5105 u20 20) u84 84) u93 93) u106 106),(R (R Z7650 u28 28) u116 116)⟩,⟨(R u57 Z1248 57),Z3357,Z5241,(R u57 Z1248 57)⟩⟩,⟨⟨(R u65 Z62 65),Z1834,Z3835,(R (R Z5634 u112 112) u117 117)⟩,⟨(R u65 Z428 65),Z2401,(R (R (R Z4816 u76 76) u93 93) u106 106),(R (R Z6846 u28 28) u116 116)⟩,⟨(R u65 Z843 65),(R u121 Z2956 121),(R (R Z5125 u20 20) u84 84),(R u65 Z843 65)⟩,⟨Z1388,Z3430,Z5302,Z1388⟩⟩,⟨⟨(R Z165 u20 20),Z1931,Z3879,(R Z5688 u112 112)⟩,⟨Z548,(R u57 Z2518 57),(R (R (R Z4864 u76 76) u106 106) u117 117),Z6895⟩,⟨(R (R Z916 u84 84) u90 90),(R u121 (R u107 Z3056 107) 121),(R (R (R Z5151 u20 20) u84 84) u106 106),(R (R Z916 u84 84) u90 90)⟩,⟨Z1560,Z3531,(R Z5459 u102 102),Z1560⟩⟩,⟨⟨(R Z296 u102 102),Z2151,(R Z4216 u106 106),(R (R Z5743 u102 102) u117 117)⟩,⟨(R u110 (R u78 Z696 78) 110),(R (R Z2634 u35 35) u55 55),(R (R (R Z5069 u20 20) u84 84) u117 117),(R Z7322 u28 28)⟩,⟨Z1076,(R u62 (R u57 Z3130 57) 62),(R (R Z5178 u20 20) u84 84),Z1076⟩,⟨Z1638,Z3620,(R (R Z5525 u93 93) u112 112),Z1638⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z1759 u102 102) u106 106),Z3776,(R Z5590 u109 109)⟩,⟨(R u71 Z365 71),Z2257,(R (R (R Z4762 u20 20) u76 76) u84 84),(R (R Z5849 u112 112) u117 117)⟩,⟨(R u71 Z748 71),(R u120 (R u119 Z2856 119) 120),(R (R (R Z5110 u20 20) u84 84) u93 93),(R (R (R Z7761 u28 28) u104 104) u116 116)⟩,⟨(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58),Z3380,(R (R Z5261 u102 102) u112 112),(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58)⟩⟩,⟨⟨(R u65 Z67 65),Z1838,Z3860,(R (R Z5655 u102 102) u109 109)⟩,⟨(R u26 Z456 26),(R u107 Z2446 107),(R (R Z4828 u76 76) u106 106),(R Z6872 u116 116)⟩,⟨(R u65 Z851 65),(R u121 Z2963 121),(R (R (R Z5131 u20 20) u84 84) u112 112),(R u65 Z851 65)⟩,⟨Z1393,Z3471,(R Z5419 u93 93),Z1393⟩⟩,⟨⟨(R (R (R Z191 u67 67) u76 76) u84 84),(R u7 Z1986 7),(R (R (R Z3980 u20 20) u76 76) u84 84),Z5696⟩,⟨Z559,(R u121 Z2547 121),(R (R (R Z4879 u76 76) u109 109) u117 117),(R Z6899 u116 116)⟩,⟨Z943,(R u121 (R u107 Z3060 107) 121),(R (R (R Z5156 u20 20) u84 84) u106 106),Z943⟩,⟨Z1586,Z3568,(R (R Z5469 u106 106) u117 117),Z1586⟩⟩,⟨⟨(R u7 Z315 7),(R (R Z2162 u46 46) u58 58),(R Z4344 u112 112),(R (R Z5766 u106 106) u109 109)⟩,⟨(R u7 Z710 7),(R u119 (R u99 Z2658 99) 119),(R (R Z5090 u20 20) u84 84),(R Z7413 u28 28)⟩,⟨(R (R Z1127 u94 94) u118 118),(R (R Z3232 u55 55) u64 64),(R (R (R Z5183 u20 20) u84 84) u117 117),(R (R Z1127 u94 94) u118 118)⟩,⟨(R u99 (R u65 Z1689 65) 99),Z3689,(R Z5531 u93 93),(R u99 (R u65 Z1689 65) 99)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z6 1),(R u99 (R u65 Z1700 65) 99),Z3712,(R (R (R Z5543 u93 93) u106 106) u109 109)⟩,⟨(R u71 Z324 71),(R u107 (R u99 Z2226 99) 107),(R (R Z4564 u106 106) u112 112),(R Z5782 u106 106)⟩,⟨(R u7 Z720 7),Z2680,(R (R Z5096 u20 20) u84 84),(R Z7589 u28 28)⟩,⟨(R u120 (R u88 Z1223 88) 120),(R (R Z3260 u125 125) u128 128),Z5210,(R u120 (R u88 Z1223 88) 120)⟩⟩,⟨⟨(R u1 Z37 1),(R u107 (R u99 Z1799 99) 107),Z3789,(R (R Z5604 u102 102) u117 117)⟩,⟨(R u1 Z392 1),Z2262,(R (R Z4770 u76 76) u93 93),(R Z6721 u28 28)⟩,⟨(R Z780 u14 14),(R u57 Z2943 57),(R (R (R Z5116 u20 20) u84 84) u102 102),(R Z7815 u116 116)⟩,⟨Z1352,Z3388,(R Z5271 u106 106),Z1352⟩⟩,⟨⟨(R u7 (R u1 Z89 1) 7),Z1859,Z3868,(R Z5667 u106 106)⟩,⟨(R Z517 u43 43),Z2472,(R Z4848 u76 76),Z6886⟩,⟨(R u26 Z882 26),(R u57 Z3029 57),(R (R (R Z5142 u20 20) u84 84) u102 102),(R u26 Z882 26)⟩,⟨(R (R (R Z1446 u76 76) u84 84) u90 90),Z3501,(R Z5444 u106 106),(R (R (R Z1446 u76 76) u84 84) u90 90)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R Z2054 u56 56),(R (R (R Z4136 u20 20) u84 84) u93 93),(R (R Z5715 u102 102) u106 106)⟩,⟨(R u78 Z626 78),(R Z2582 u58 58),(R (R Z4890 u76 76) u117 117),(R (R Z6996 u28 28) u104 104)⟩,⟨(R (R (R Z968 u67 67) u84 84) u87 87),(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z5170 u20 20) u84 84) u109 109),(R (R (R Z968 u67 67) u84 84) u87 87)⟩,⟨(R (R Z1603 u87 87) u93 93),Z3593,Z5502,(R (R Z1603 u87 87) u93 93)⟩⟩⟩,⟨⟨⟨(R u65 Z20 65),Z1724,Z3737,(R (R Z5561 u93 93) u109 109)⟩,⟨(R u7 Z338 7),(R u107 (R u99 Z2233 99) 107),(R (R (R Z4753 u20 20) u76 76) u84 84),(R (R (R Z5819 u109 109) u112 112) u117 117)⟩,⟨(R u71 Z733 71),Z2744,(R (R (R Z5102 u20 20) u84 84) u93 93),(R Z7594 u28 28)⟩,⟨Z1235,Z3352,(R (R Z5227 u93 93) u109 109),Z1235⟩⟩,⟨⟨(R u1 Z42 1),Z1830,Z3823,(R (R Z5628 u109 109) u117 117)⟩,⟨(R u65 Z422 65),Z2313,(R (R Z4806 u76 76) u112 112),(R Z6808 u28 28)⟩,⟨(R u1 Z814 1),(R u57 Z2947 57),(R (R Z5121 u20 20) u84 84),(R u1 Z814 1)⟩,⟨Z1372,Z3425,(R (R Z5294 u112 112) u117 117),Z1372⟩⟩,⟨⟨(R Z162 u20 20),(R (R (R Z1923 u103 103) u109 109) u117 117),Z3876,(R Z5681 u109 109)⟩,⟨(R u107 Z538 107),Z2507,(R (R Z4857 u76 76) u102 102),(R Z6891 u28 28)⟩,⟨(R (R Z911 u84 84) u90 90),(R u121 Z3046 121),(R (R (R Z5147 u20 20) u84 84) u102 102),(R (R Z911 u84 84) u90 90)⟩,⟨Z1553,Z3519,Z5452,Z1553⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R u121 (R u107 Z2125 107) 121),(R (R Z4184 u20 20) u84 84),(R (R (R Z5734 u102 102) u112 112) u117 117)⟩,⟨(R u110 (R u78 Z687 78) 110),(R (R Z2611 u118 118) u122 122),(R (R (R Z5066 u20 20) u84 84) u112 112),(R Z7158 u104 104)⟩,⟨(R (R (R Z1073 u87 87) u93 93) u117 117),(R (R Z3121 u116 116) u122 122),(R (R (R (R Z5174 u20 20) u84 84) u112 112) u117 117),(R (R (R Z1073 u87 87) u93 93) u117 117)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),Z3616,(R (R Z5521 u93 93) u102 102),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z1735,Z3759,(R (R Z5577 u93 93) u117 117)⟩,⟨(R u71 Z361 71),Z2254,(R (R (R (R Z4758 u20 20) u76 76) u84 84) u106 106),(R (R Z5834 u109 109) u117 117)⟩,⟨(R u71 Z742 71),(R u62 Z2789 62),(R (R (R (R Z5107 u20 20) u84 84) u93 93) u109 109),(R Z7742 u28 28)⟩,⟨(R u121 Z1276 121),Z3359,(R Z5243 u117 117),(R u121 Z1276 121)⟩⟩,⟨⟨(R u65 Z63 65),Z1835,Z3854,(R Z5636 u112 112)⟩,⟨(R u65 Z430 65),Z2404,(R (R (R Z4819 u76 76) u93 93) u112 112),Z6857⟩,⟨(R u65 Z845 65),(R u121 Z2957 121),(R (R (R Z5127 u20 20) u84 84) u102 102),(R u65 Z845 65)⟩,⟨Z1389,Z3446,(R Z5303 u117 117),Z1389⟩⟩,⟨⟨(R Z166 u20 20),Z1937,Z3880,(R Z5691 u112 112)⟩,⟨Z551,(R u121 Z2535 121),(R (R Z4866 u76 76) u106 106),(R Z6896 u104 104)⟩,⟨Z935,(R u121 Z3057 121),(R (R (R Z5152 u20 20) u84 84) u106 106),Z935⟩,⟨Z1566,Z3563,(R (R Z5460 u102 102) u117 117),Z1566⟩⟩,⟨⟨(R u7 Z306 7),(R (R Z2157 u46 46) u58 58),(R Z4224 u109 109),(R (R Z5749 u102 102) u117 117)⟩,⟨(R (R u78 Z699 78) u94 94),(R u119 (R u99 Z2651 99) 119),(R (R Z5071 u20 20) u84 84),(R Z7372 u104 104)⟩,⟨(R (R Z1098 u24 24) u30 30),(R u62 (R u57 Z3131 57) 62),(R (R (R Z5179 u20 20) u84 84) u117 117),(R (R Z1098 u24 24) u30 30)⟩,⟨(R u88 Z1640 88),Z3635,(R Z5526 u93 93),(R u88 Z1640 88)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z1760 u102 102) u106 106),Z3778,(R Z5591 u112 112)⟩,⟨(R u88 (R u71 Z366 71) 88),Z2258,(R (R (R Z4763 u20 20) u76 76) u84 84),(R Z5858 u117 117)⟩,⟨(R u71 Z749 71),(R u119 (R (R (R Z2877 u87 87) u103 103) u117 117) 119),(R (R (R (R Z5111 u20 20) u84 84) u93 93) u117 117),(R (R Z7764 u28 28) u116 116)⟩,⟨(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58),Z3382,(R Z5262 u102 102),(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58)⟩⟩,⟨⟨(R u65 Z68 65),(R Z1839 u35 35),Z3861,(R Z5658 u102 102)⟩,⟨(R Z462 u14 14),(R (R (R Z2451 u103 103) u109 109) u112 112),(R (R Z4831 u76 76) u112 112),(R Z6875 u104 104)⟩,⟨(R u65 Z853 65),(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R (R Z5134 u20 20) u84 84) u117 117),(R u65 Z853 65)⟩,⟨Z1427,Z3472,(R Z5429 u93 93),Z1427⟩⟩,⟨⟨(R (R (R Z192 u67 67) u76 76) u84 84),(R u7 Z1992 7),(R Z3992 u76 76),(R Z5698 u117 117)⟩,⟨Z561,(R u121 Z2548 121),(R (R Z4884 u76 76) u112 112),(R Z6961 u28 28)⟩,⟨Z958,Z3071,(R (R (R (R Z5165 u20 20) u84 84) u109 109) u112 112),Z958⟩,⟨Z1589,Z3569,(R Z5482 u109 109),Z1589⟩⟩,⟨⟨(R u7 Z316 7),(R u107 (R u99 Z2217 99) 107),(R Z4356 u117 117),(R (R Z5768 u106 106) u112 112)⟩,⟨(R u7 Z713 7),(R u99 Z2659 99),(R (R (R Z5091 u20 20) u84 84) u102 102),Z7506⟩,⟨(R u7 Z1141 7),(R (R Z3233 u55 55) u64 64),(R (R Z5185 u20 20) u84 84),(R u7 Z1141 7)⟩,⟨(R u65 Z1692 65),Z3691,(R (R (R Z5534 u93 93) u102 102) u109 109),(R u65 Z1692 65)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R u99 (R u65 Z1701 65) 99),Z3713,(R (R (R Z5544 u93 93) u106 106) u112 112)⟩,⟨(R (R (R u71 (R Z333 u67 67) 71) u87 87) u103 103),(R u107 Z2228 107),(R (R Z4576 u106 106) u117 117),(R (R Z5785 u106 106) u117 117)⟩,⟨(R u7 Z722 7),(R (R Z2692 u20 20) u56 56),(R (R Z5097 u20 20) u84 84),(R Z7591 u28 28)⟩,⟨(R u120 (R u88 Z1224 88) 120),Z3322,(R Z5211 u102 102),(R u120 (R u88 Z1224 88) 120)⟩⟩,⟨⟨(R u1 Z38 1),(R u107 (R u99 Z1805 99) 107),Z3800,(R (R Z5610 u106 106) u112 112)⟩,⟨(R u1 Z398 1),(R u107 Z2276 107),(R Z4778 u76 76),Z6771⟩,⟨Z783,(R u57 Z2944 57),(R (R (R Z5117 u20 20) u84 84) u106 106),(R (R Z7835 u104 104) u116 116)⟩,⟨Z1358,Z3413,(R (R Z5273 u106 106) u117 117),Z1358⟩⟩,⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z1870 u104 104) u116 116),Z3873,(R Z5670 u106 106)⟩,⟨(R Z518 u43 43),(R (R Z2475 u46 46) u64 64),(R (R (R Z4849 u76 76) u102 102) u106 106),Z6887⟩,⟨(R Z887 u20 20),(R u57 Z3031 57),(R (R (R Z5143 u20 20) u84 84) u102 102),(R Z887 u20 20)⟩,⟨Z1461,Z3503,(R Z5447 u112 112),Z1461⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R Z2055 u56 56),(R (R (R Z4152 u20 20) u84 84) u106 106),(R (R Z5726 u102 102) u109 109)⟩,⟨(R (R Z651 u93 93) u109 109),Z2596,(R (R (R Z5062 u20 20) u84 84) u102 102),(R (R Z6999 u28 28) u116 116)⟩,⟨Z1032,(R (R (R Z3097 u28 28) u58 58) u64 64),(R (R (R Z5171 u20 20) u84 84) u109 109),Z1032⟩,⟨(R Z1604 u87 87),Z3610,Z5508,(R Z1604 u87 87)⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),Z1726,Z3750,(R (R (R Z5562 u93 93) u109 109) u117 117)⟩,⟨(R u7 Z339 7),(R u107 Z2238 107),(R (R (R (R Z4754 u20 20) u76 76) u84 84) u93 93),(R (R Z5821 u109 109) u112 112)⟩,⟨(R u71 Z736 71),(R u62 Z2777 62),(R (R (R Z5103 u20 20) u84 84) u93 93),(R (R Z7595 u28 28) u116 116)⟩,⟨(R u57 (R u26 Z1239 26) 57),Z3353,(R Z5229 u93 93),(R u57 (R u26 Z1239 26) 57)⟩⟩,⟨⟨(R u1 Z44 1),Z1831,Z3830,(R Z5630 u109 109)⟩,⟨(R u65 Z424 65),(R Z2316 u46 46),(R Z4808 u76 76),(R Z6819 u28 28)⟩,⟨(R u1 Z823 1),(R (R u57 Z2948 57) u58 58),(R (R Z5122 u20 20) u84 84),(R u1 Z823 1)⟩,⟨Z1373,Z3427,(R Z5299 u117 117),Z1373⟩⟩,⟨⟨Z163,Z1925,Z3877,(R (R Z5683 u109 109) u117 117)⟩,⟨(R (R Z540 u67 67) u76 76),(R u57 Z2509 57),(R (R (R Z4861 u76 76) u106 106) u112 112),Z6892⟩,⟨(R (R Z912 u84 84) u90 90),(R u121 (R u107 Z3047 107) 121),(R (R (R (R Z5149 u20 20) u84 84) u106 106) u109 109),(R (R Z912 u84 84) u90 90)⟩,⟨Z1554,Z3521,Z5453,Z1554⟩⟩,⟨⟨(R Z269 u14 14),Z2140,Z4196,(R (R Z5736 u102 102) u112 112)⟩,⟨(R u78 Z689 78),(R (R (R Z2612 u116 116) u118 118) u122 122),(R (R Z5067 u20 20) u84 84),(R Z7217 u28 28)⟩,⟨(R (R Z1074 u93 93) u117 117),(R u62 (R u57 Z3125 57) 62),(R (R (R Z5176 u20 20) u84 84) u112 112),(R (R Z1074 u93 93) u117 117)⟩,⟨(R (R (R (R Z1632 u24 24) u28 28) u30 30) u64 64),Z3618,(R (R Z5522 u93 93) u106 106),(R (R (R (R Z1632 u24 24) u28 28) u30 30) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z1741,Z3762,(R Z5586 u93 93)⟩,⟨(R u71 Z362 71),Z2255,(R (R (R (R Z4760 u20 20) u76 76) u84 84) u109 109),(R (R Z5839 u112 112) u117 117)⟩,⟨(R u71 Z745 71),(R u62 Z2790 62),(R (R (R (R Z5108 u20 20) u84 84) u93 93) u112 112),(R (R Z7743 u28 28) u104 104)⟩,⟨(R u121 Z1277 121),Z3373,(R (R Z5258 u102 102) u106 106),(R u121 Z1277 121)⟩⟩,⟨⟨(R u65 Z64 65),Z1836,Z3858,(R Z5649 u117 117)⟩,⟨Z436,(R Z2426 u43 43),(R (R (R Z4822 u76 76) u93 93) u117 117),Z6860⟩,⟨(R u65 Z847 65),(R u121 Z2961 121),(R (R (R Z5128 u20 20) u84 84) u106 106),(R u65 Z847 65)⟩,⟨Z1391,Z3469,(R Z5308 u117 117),Z1391⟩⟩,⟨⟨(R (R (R Z188 u67 67) u76 76) u84 84),(R Z1945 u46 46),Z3881,Z5693⟩,⟨Z553,(R u121 Z2541 121),(R (R Z4877 u76 76) u109 109),Z6897⟩,⟨(R Z938 u20 20),(R u121 (R u107 Z3058 107) 121),(R (R (R (R Z5153 u20 20) u84 84) u106 106) u117 117),(R Z938 u20 20)⟩,⟨Z1579,Z3564,(R (R Z5466 u106 106) u112 112),Z1579⟩⟩,⟨⟨(R u7 Z309 7),(R (R Z2159 u46 46) u58 58),(R Z4228 u112 112),(R (R Z5762 u106 106) u109 109)⟩,⟨Z705,(R u99 Z2655 99),(R (R Z5072 u20 20) u84 84),(R Z7375 u116 116)⟩,⟨(R u88 Z1103 88),(R (R u62 (R (R (R Z3194 u30 30) u46 46) u58 58) 62) u64 64),(R (R Z5181 u20 20) u84 84),(R u88 Z1103 88)⟩,⟨(R u88 Z1649 88),Z3653,(R (R Z5528 u93 93) u117 117),(R u88 Z1649 88)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u67 67),(R Z1762 u106 106),Z3780,Z5596⟩,⟨(R u88 (R u71 Z368 71) 88),Z2259,(R (R (R (R Z4764 u20 20) u76 76) u84 84) u117 117),(R Z5859 u117 117)⟩,⟨(R u71 Z751 71),(R u57 Z2939 57),(R (R (R Z5113 u20 20) u84 84) u93 93),(R Z7803 u104 104)⟩,⟨(R (R (R u26 Z1312 26) u28 28) u58 58),Z3384,(R Z5263 u102 102),(R (R (R u26 Z1312 26) u28 28) u58 58)⟩⟩,⟨⟨(R u65 Z69 65),(R u99 Z1846 99),Z3863,(R (R Z5664 u106 106) u109 109)⟩,⟨(R (R (R Z490 u76 76) u90 90) u106 106),Z2459,(R (R Z4839 u76 76) u106 106),(R Z6881 u116 116)⟩,⟨(R u65 Z854 65),(R u57 Z3019 57),(R (R Z5137 u20 20) u84 84),(R u65 Z854 65)⟩,⟨(R (R (R Z1441 u76 76) u84 84) u90 90),Z3475,Z5431,(R (R (R Z1441 u76 76) u84 84) u90 90)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z2041,(R (R Z4012 u76 76) u106 106),(R Z5703 u117 117)⟩,⟨Z564,Z2560,(R (R (R Z4885 u76 76) u112 112) u117 117),(R Z6972 u28 28)⟩,⟨(R (R (R Z964 u67 67) u84 84) u87 87),Z3079,(R (R (R Z5166 u20 20) u84 84) u109 109),(R (R (R Z964 u67 67) u84 84) u87 87)⟩,⟨Z1598,Z3570,(R (R Z5484 u109 109) u117 117),Z1598⟩⟩,⟨⟨(R u7 Z317 7),(R u107 (R u99 Z2220 99) 107),(R (R Z4380 u93 93) u102 102),(R (R Z5769 u106 106) u112 112)⟩,⟨(R u7 Z714 7),Z2668,(R (R (R Z5092 u20 20) u84 84) u106 106),(R (R Z7529 u28 28) u116 116)⟩,⟨(R u7 Z1143 7),(R Z3234 u64 64),(R (R Z5186 u20 20) u84 84),(R u7 Z1143 7)⟩,⟨(R u65 Z1694 65),Z3696,(R (R Z5537 u93 93) u102 102),(R u65 Z1694 65)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p12479 ok12479)
