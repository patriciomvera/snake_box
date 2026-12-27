import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H4_R1_H1_R1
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
private def s25403 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 109961632350236) (lf 90117) (lf 90117)) (node (lf 91882494649641645491191824) (lf 94565114265644) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 6510338081) (lf 16845283422) (lf 6510338081) (lf 6510338081)) (node (lf 3244369) (lf 855780693606121520) (lf 3244369) (lf 3244369))) (node (node (lf 385055) (lf 900805694897848348) (lf 385055) (lf 385055)) (node (lf 1441187619047702576) (lf 9150611981338590085174) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 128108541542600) (lf 137999044952090) (lf 128108541542600) (lf 128108541542600)) (lf 7113736203)) (node (node (lf 10470252690) (lf 12214681654) (lf 10470252690) (lf 10470252690)) (node (lf 7047028805) (lf 8486511185782886891584) (lf 7047028805) (lf 7047028805)) (node (lf 974951) (lf 5903624711100845686792) (lf 974951) (lf 974951)) (lf 125351842578443)) (node (node (lf 11611185315) (lf 16643981402) (lf 11611185315) (lf 11611185315)) (node (lf 990909030104334484) (lf 8265105231896812109908) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 3162383) (lf 6493974572352735019030) (lf 3162383) (lf 3162383)) (lf 7114014744))) (node (node (node (lf 1597603) (lf 7895981168451274506268) (lf 1597603) (lf 1597603)) (node (lf 34638307581975) (lf 1008906378532044854) (lf 34638307581975) (lf 34638307581975)) (node (lf 15369789603) (lf 137997836992520) (lf 15369789603) (lf 15369789603)) (node (lf 3391845) (lf 882809987951788094) (lf 3391845) (lf 3391845))) (node (node (lf 10403094675) (lf 9150539909450900865052) (lf 10403094675) (lf 10403094675)) (node (lf 5033730115) (lf 109958679560250) (lf 5033730115) (lf 5033730115)) (node (lf 7584194637) (lf 1130496976098770982) (lf 7584194637) (lf 7584194637)) (lf 15435874315)) (node (node (lf 121506840682645) (lf 112163071557696) (lf 121506840682645) (lf 121506840682645)) (node (lf 12175328511995280900106) (lf 963880277460566088) (lf 12175328511995280900106) (lf 12175328511995280900106)) (node (lf 141303956299961) (lf 747672310303211528) (lf 141303956299961) (lf 141303956299961)) (lf 85769423388696)) (node (node (lf 126456052375714) (lf 819749694074175532) (lf 126456052375714) (lf 126456052375714)) (node (lf 8120885273) (lf 1035944469642133588) (lf 8120885273) (lf 8120885273)) (node (lf 3375389) (lf 7010483408616565243930) (lf 3375389) (lf 3375389)) (lf 1026930672914726936))) (node (node (node (lf 13221666949) (lf 819740901605031964) (lf 13221666949) (lf 13221666949)) (node (lf 34638710399027) (lf 900819987072614454) (lf 34638710399027) (lf 34638710399027)) (node (lf 1062977070778040484) (lf 1130485979774369812) (lf 1062977070778040484) (lf 1062977070778040484)) (lf 3408241)) (node (node (lf 14295408773) (lf 9150593952646429409308) (lf 14295408773) (lf 14295408773)) (node (lf 117111478853827) (lf 123152819290170) (lf 117111478853827) (lf 117111478853827)) (node (lf 62129856913457) (lf 138001058758704) (lf 62129856913457) (lf 62129856913457)) (lf 100063074762763)) (node (node (lf 1318945) (lf 126457259802696) (lf 1318945) (lf 1318945)) (node (lf 130305886822541) (lf 109958679838792) (lf 130305886822541) (lf 130305886822541)) (node (lf 2105581) (lf 7010429357724455305228) (lf 2105581) (lf 2105581)) (lf 16643981336)) (node (node (lf 24741897609229) (lf 8265006130714777223212) (lf 24741897609229) (lf 24741897609229)) (node (lf 12765570287955625001034) (lf 1026938370301657174) (lf 12765570287955625001034) (lf 12765570287955625001034)) (node (lf 3309867) (lf 855771895097180192) (lf 3309867) (lf 3309867)) (lf 1026937269984591896))) (node (node (node (lf 221195) (lf 7822284264148849655836) (lf 221195) (lf 221195)) (node (lf 4362575901) (lf 9150539923744552026166) (lf 4362575901) (lf 4362575901)) (node (lf 1908841) (lf 138001058545686) (lf 1908841) (lf 1908841)) (lf 3441021)) (node (node (lf 2214797335) (lf 11543461932) (lf 2214797335) (lf 2214797335)) (node (lf 8412634141899923931268) (lf 8412634137495366893632) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 13651122103079349665842) (lf 138001460625470) (lf 13651122103079349665842) (lf 13651122103079349665842)) (lf 1008918473160097803)) (node (node (lf 15033958561) (lf 125358553464916) (lf 15033958561) (lf 15033958561)) (node (lf 14430150867) (lf 112157702963276) (lf 14430150867) (lf 14430150867)) (node (lf 3252619) (lf 5903633724897170210836) (lf 3252619) (lf 3252619)) (lf 864791188308672536)) (node (node (lf 3288719403) (lf 7896161321232462676012) (lf 3288719403) (lf 3288719403)) (node (lf 15101305045) (lf 1035951066711900256) (lf 15101305045) (lf 15101305045)) (node (lf 3375425) (lf 101166210433062) (lf 3375425) (lf 3375425)) (lf 136347495645208)))) (node (node (node (node (lf 286727) (lf 123155772080156) (lf 286727) (lf 286727)) (node (lf 12886352044) (lf 9150593961442522431532) (lf 12886352044) (lf 12886352044)) (node (lf 17181712604) (lf 1130488177992351752) (lf 17181712604) (lf 17181712604)) (node (lf 3424597) (lf 104465953325118) (lf 3424597) (lf 3424597))) (node (node (lf 5435957261) (lf 918820091930968092) (lf 5435957261) (lf 5435957261)) (node (lf 106115691389105) (lf 963875879145439290) (lf 106115691389105) (lf 106115691389105)) (node (lf 61030076604459) (lf 1130500274231050272) (lf 61030076604459) (lf 61030076604459)) (lf 954848888546885643)) (node (node (lf 18143888236557) (lf 13422362682) (lf 18143888236557) (lf 18143888236557)) (node (lf 5436416009) (lf 1035933474525855808) (lf 5436416009) (lf 5436416009)) (node (lf 7986798647) (lf 6493929528659879837704) (lf 7986798647) (lf 7986798647)) (lf 819740897712504856)) (node (node (lf 15369347237) (lf 15033303136) (lf 15369347237) (lf 15369347237)) (node (lf 14430134423) (lf 1008922871206723668) (lf 14430134423) (lf 14430134423)) (node (lf 3293455) (lf 828753600967917590) (lf 3293455) (lf 3293455)) (lf 963875879145439256))) (node (node (node (lf 2483101701) (lf 8486276978811053899804) (lf 2483101701) (lf 2483101701)) (node (lf 105015777091735) (lf 7527136373262611120182) (lf 105015777091735) (lf 105015777091735)) (node (lf 1876069) (lf 1130491476795719692) (lf 1876069) (lf 1876069)) (node (lf 3359079) (lf 1044939574537420862) (lf 3359079) (lf 3359079))) (node (node (lf 945840594210685075) (lf 963856089278496796) (lf 945840594210685075) (lf 945840594210685075)) (node (lf 14161584323) (lf 112157300195386) (lf 14161584323) (lf 14161584323)) (node (lf 7315497005) (lf 137999849963558) (lf 7315497005) (lf 7315497005)) (lf 819749693805658123)) (node (node (lf 990878240020267148) (lf 123158187999296) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 44535388921925) (lf 9150548940839411433544) (lf 44535388921925) (lf 44535388921925)) (node (lf 1153058410315186360) (lf 792708306576998408) (lf 1153058410315186360) (lf 1153058410315186360)) (lf 475160)) (node (node (lf 90067113590792198824411146) (lf 918828887084318764) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 8120868937) (lf 1008923970718351446) (lf 8120868937) (lf 8120868937)) (node (lf 3522845) (lf 101165405126682) (lf 3522845) (lf 3522845)) (lf 954875276826345496))) (node (node (node (lf 319495) (lf 918820090991296540) (lf 319495) (lf 319495)) (node (lf 34638576115755) (lf 900819988549009462) (lf 34638576115755) (lf 34638576115755)) (node (lf 1892455) (lf 1130496974890811412) (lf 1892455) (lf 1892455)) (lf 3252619)) (node (node (lf 84022336846697872777953286) (lf 1035913683316555804) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 125908377182403) (lf 126451354222650) (lf 125908377182403) (lf 125908377182403)) (node (lf 13577312605488510992432) (lf 138000521101360) (lf 13577312605488510992432) (lf 13577312605488510992432)) (lf 7114014727)) (node (node (lf 53328528777241) (lf 116561923440716) (lf 53328528777241) (lf 53328528777241)) (node (lf 1062970472097415308) (lf 8265096220299510841420) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 7986864223) (lf 828750301761896460) (lf 7986864223) (lf 7986864223)) (lf 900814488306286616)) (node (node (lf 90673421238059478307651596) (lf 7527172396562072010796) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 12765570287405265141786) (lf 1026943867054456922) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 3359031) (lf 882793494203629600) (lf 3359031) (lf 3359031)) (lf 117653784674328))) (node (node (node (lf 42334217805837) (lf 8412580074508629049372) (lf 42334217805837) (lf 42334217805837)) (node (lf 4362592315) (lf 8486466144289054965814) (lf 4362592315) (lf 4362592315)) (node (lf 66528037642343) (lf 137998776385558) (lf 66528037642343) (lf 66528037642343)) (lf 3359103)) (node (node (lf 1677893641) (lf 11543593004) (lf 1677893641) (lf 1677893641)) (node (lf 14430052547) (lf 8486457142587358347328) (lf 14430052547) (lf 14430052547)) (node (lf 2056419) (lf 138001863524420) (lf 2056419) (lf 2056419)) (lf 117653784674311)) (node (node (lf 2885984291) (lf 136353669906516) (lf 2885984291) (lf 2885984291)) (node (lf 14430134419) (lf 1008918474234003532) (lf 14430134419) (lf 14430134419)) (node (lf 3547567) (lf 7010483405318030360596) (lf 3547567) (lf 3547567)) (lf 963870381587218456)) (node (node (lf 3154468903) (lf 8486457131592242069548) (lf 3154468903) (lf 3154468903)) (node (lf 14832803997) (lf 1035953266137808996) (lf 14832803997) (lf 14832803997)) (node (lf 3506497) (lf 101166210727974) (lf 3506497) (lf 3506497)) (lf 123152819290136)))) (node (node (node (node (lf 548883) (lf 10469900316) (lf 548883) (lf 548883)) (node (lf 12416491669) (lf 1035922479409578028) (lf 12416491669) (lf 12416491669)) (node (lf 17181712544) (lf 1130496974085505032) (lf 17181712544) (lf 17181712544)) (node (lf 3473755) (lf 107764488208452) (lf 3473755) (lf 3473755))) (node (node (lf 3288604689) (lf 918820093407363100) (lf 3288604689) (lf 3288604689)) (node (lf 106115288670369) (lf 105560230330426) (lf 106115288670369) (lf 106115288670369)) (node (lf 13355929156955920744490) (lf 87968782614560) (lf 13355929156955920744490) (lf 13355929156955920744490)) (lf 1026906483658555403)) (node (node (lf 85837127663781805736280084) (lf 737338) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 13490495625) (lf 918844282260521032) (lf 13490495625) (lf 13490495625)) (node (lf 16712130743) (lf 6493974564656153624584) (lf 16712130743) (lf 16712130743)) (lf 918820090991050776)) (node (node (lf 1368103) (lf 15301738596) (lf 1368103) (lf 1368103)) (node (lf 5839167561) (lf 1117009263874228308) (lf 5839167561) (lf 5839167561)) (node (lf 3162391) (lf 101165136740374) (lf 3162391) (lf 3162391)) (lf 1035933474257109016))) (node (node (node (lf 9463472261) (lf 819740897981153308) (lf 9463472261) (lf 9463472261)) (node (lf 1107989974287310998) (lf 8265006136212335362102) (lf 1107989974287310998) (lf 1107989974287310998)) (node (lf 107598678076771388835266596) (lf 1130500272888872972) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3359083) (lf 127550328914000) (lf 3359083) (lf 3359083))) (node (node (lf 83418980732527781374738436) (lf 1026906483659063324) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 1613893) (lf 116555749425210) (lf 1613893) (lf 1613893)) (node (lf 130307430383788) (lf 1130500274902138922) (lf 130307430383788) (lf 130307430383788)) (lf 94564040146955)) (node (node (lf 4228128799) (lf 12885819456) (lf 4228128799) (lf 4228128799)) (node (lf 42336231399437) (lf 8412724213885960978504) (lf 42336231399437) (lf 42336231399437)) (node (lf 958525) (lf 101164197216264) (lf 958525) (lf 958525)) (lf 14227767320)) (node (node (lf 1409195) (lf 1008900880973905964) (lf 1409195) (lf 1409195)) (node (lf 6510157849) (lf 117655261102166) (lf 6510157849) (lf 6510157849)) (node (lf 3162407) (lf 738678306127511584) (lf 3162407) (lf 3162407)) (lf 1026932871938015256))) (node (node (node (lf 9740205138888510980100) (lf 1008892084880883740) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 11584834534455804051482) (lf 8412634131997808754742) (lf 11584834534455804051482) (lf 11584834534455804051482)) (node (lf 13208400242012188368994) (lf 137998642003988) (lf 13208400242012188368994) (lf 13208400242012188368994)) (lf 3449251)) (node (node (lf 14362534034) (lf 1116978477548830748) (lf 14362534034) (lf 14362534034)) (node (lf 117111478853765) (lf 7896107289032050409536) (lf 117111478853765) (lf 117111478853765)) (node (lf 958547) (lf 138001461477438) (lf 958547) (lf 958547)) (lf 954868679756480523)) (node (node (lf 53330676293657) (lf 125358016593996) (lf 53330676293657) (lf 53330676293657)) (node (lf 62128917192777) (lf 963882476483821644) (lf 62128917192777) (lf 62128917192777)) (node (lf 210014640652350) (lf 765688907433328652) (lf 210014640652350) (lf 210014640652350)) (lf 94564040146968)) (node (node (lf 130304007577771) (lf 900814490588217388) (lf 130304007577771) (lf 130304007577771)) (node (lf 6241869901) (lf 1117015860944044122) (lf 6241869901) (lf 6241869901)) (node (lf 3359035) (lf 828753601907441700) (lf 3359035) (lf 3359035)) (lf 117654858416152))) (node (node (node (lf 112711552835717) (lf 9150449837458353291292) (lf 112711552835717) (lf 112711552835717)) (node (lf 96111964126363120197550110) (lf 1026920777310224438) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 62129454227529) (lf 1130494776270176282) (lf 62129454227529) (lf 62129454227529)) (lf 3473791)) (node (node (lf 50031738724379) (lf 105565330604086) (lf 50031738724379) (lf 50031738724379)) (node (lf 15503909065) (lf 8265105220901695832128) (lf 15503909065) (lf 15503909065)) (node (lf 991349) (lf 16845226058) (lf 991349) (lf 991349)) (lf 123151745499147)) (node (node (lf 11208532131) (lf 126458199326806) (lf 11208532131) (lf 11208532131)) (node (lf 5704818709) (lf 1026932872743518284) (lf 5704818709) (lf 5704818709)) (node (lf 3227913) (lf 855765298027413524) (lf 3227913) (lf 3227913)) (lf 100062672109592)) (node (node (lf 7449468967) (lf 963864884297777196) (lf 7449468967) (lf 7449468967)) (node (lf 6376087639) (lf 1117018059967430756) (lf 6376087639) (lf 6376087639)) (node (lf 3260741) (lf 855777393997496362) (lf 3260741) (lf 3260741)) (lf 126450951569432)))) (node (node (node (node (lf 1335429) (lf 7084324429206577840156) (lf 1335429) (lf 1335429)) (node (lf 1343636) (lf 900819985864540214) (lf 1343636) (lf 1343636)) (node (lf 7181475939) (lf 137997836697608) (lf 7181475939) (lf 7181475939)) (node (lf 3318163) (lf 127555697705054) (lf 3318163) (lf 3318163))) (node (node (lf 1543675923) (lf 8265096193911231774748) (lf 1543675923) (lf 1543675923)) (node (lf 1153027620231119024) (lf 963880277192015930) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 7315742821) (lf 1130496975964553252) (lf 7315742821) (lf 7315742821)) (lf 475143)) (node (node (lf 88521223397525) (lf 868410) (lf 88521223397525) (lf 88521223397525)) (node (lf 50032947060803) (lf 8265096218100487585864) (lf 50032947060803) (lf 50032947060803)) (node (lf 1117028512710705334) (lf 720650713478463496) (lf 1117028512710705334) (lf 1117028512710705334)) (lf 1008892084880637976)) (node (node (lf 88859811120685952352403462) (lf 136354877866086) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 8120967255) (lf 8486529211176512684116) (lf 8120967255) (lf 8120967255)) (node (lf 3293463) (lf 855766397941694486) (lf 3293463) (lf 3293463)) (lf 954873077803057176))) (node (node (node (lf 10000375941) (lf 7896026204447548293148) (lf 10000375941) (lf 10000375941)) (node (lf 16711622839) (lf 9150449851752004452406) (lf 16711622839) (lf 16711622839)) (node (lf 130307766132933) (lf 137998105182220) (lf 130307766132933) (lf 130307766132933)) (lf 3506539)) (node (node (lf 14295408787) (lf 8412724189696705167388) (lf 14295408787) (lf 14295408787)) (node (lf 55531042086981) (lf 125351037190202) (lf 55531042086981) (lf 55531042086981)) (node (lf 7584210991) (lf 138000118448170) (lf 7584210991) (lf 7584210991)) (lf 100059450884107)) (node (node (lf 6375596059) (lf 117661166649416) (lf 6375596059) (lf 6375596059)) (node (lf 100344827939109294114947084) (lf 1026930673720262728) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 1711431637323710524) (lf 855758703373565960) (lf 1711431637323710524) (lf 1711431637323710524)) (lf 15301640216)) (node (node (lf 26941055131685) (lf 1116987273641410604) (lf 26941055131685) (lf 26941055131685)) (node (lf 52233044189211) (lf 1008923971389489238) (lf 52233044189211) (lf 52233044189211)) (node (lf 3309863) (lf 101165807779872) (lf 3309863) (lf 3309863)) (lf 1117004865827602456))) (node (node (node (lf 13422895236) (lf 85769423634460) (lf 13422895236) (lf 13422895236)) (node (lf 4362575931) (lf 8265096208204882935862) (lf 4362575931) (lf 4362575931)) (node (lf 16577798375) (lf 1130493676490096662) (lf 16577798375) (lf 16577798375)) (lf 3219847)) (node (node (lf 18143619768341) (lf 109962706092076) (lf 18143619768341) (lf 18143619768341)) (node (lf 125907840311429) (lf 900825485704495168) (lf 125907840311429) (lf 125907840311429)) (node (lf 974899) (lf 16845832302) (lf 974899) (lf 974899)) (lf 1026926274868150283)) (node (node (lf 123708011454621) (lf 136353133035596) (lf 123708011454621) (lf 123708011454621)) (node (lf 1728595) (lf 9150548943038434689100) (lf 1728595) (lf 1728595)) (node (lf 17248821441) (lf 855760899980902412) (lf 17248821441) (lf 17248821441)) (lf 94565113888792)) (node (node (lf 1062946280693907620) (lf 8412634126500250615852) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 6510321693) (lf 126450951569498) (lf 6510321693) (lf 6510321693)) (node (lf 3506491) (lf 1044925280886259748) (lf 3506491) (lf 3506491)) (lf 125351037190168))) (node (node (node (lf 112161729912964) (lf 900805693421453340) (lf 112161729912964) (lf 112161729912964)) (node (lf 12886466742) (lf 8486511180285328752694) (lf 12886466742) (lf 12886466742)) (node (lf 128108608659657) (lf 1130507970409906202) (lf 128108608659657) (lf 128108608659657)) (lf 94560952975371)) (node (node (lf 85232590957989897477251082) (lf 12214550582) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 1646665) (lf 9150548936441364922432) (lf 1646665) (lf 1646665)) (node (lf 991351) (lf 7852638302) (lf 991351) (lf 991351)) (lf 7516930059)) (node (node (lf 15235080355) (lf 15301640282) (lf 15235080355) (lf 15235080355)) (node (lf 121510330671253) (lf 112157703094348) (lf 121510330671253) (lf 121510330671253)) (node (lf 3178765) (lf 81371243200532) (lf 3178765) (lf 3178765)) (lf 109955995090968)) (node (node (lf 62126769446957) (lf 963864885774172204) (lf 62126769446957) (lf 62126769446957)) (node (lf 6510338141) (lf 136347495825514) (lf 6510338141) (lf 6510338141)) (node (lf 3375437) (lf 1044936280431722544) (lf 3375437) (lf 3375437)) (lf 94568469331996))))) (node (node (node (node (node (lf 155653) (lf 112160655638556) (lf 155653) (lf 155653)) (node (lf 11216124835161333678096) (lf 94565516918828) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 53332689952801) (lf 1130480481410842632) (lf 53332689952801) (lf 53332689952801)) (node (lf 3342673) (lf 882802289357127728) (lf 3342673) (lf 3342673))) (node (node (lf 9961448981879765155846) (lf 9150485866255372320796) (lf 9961448981879765155846) (lf 9961448981879765155846)) (node (lf 1441187619047702560) (lf 1035927976967716918) (lf 1441187619047702560) (lf 1441187619047702560)) (node (lf 1117020816129425608) (lf 1130493677161185312) (lf 1117020816129425608) (lf 1117020816129425608)) (lf 10469212171)) (node (node (lf 1269906) (lf 12214730806) (lf 1269906) (lf 1269906)) (node (lf 4899512329) (lf 1008911876761583680) (lf 4899512329) (lf 4899512329)) (node (lf 974935) (lf 6493920521460625080328) (lf 974935) (lf 974935)) (lf 7517061131)) (node (node (lf 125905692565667) (lf 125359358771296) (lf 125905692565667) (lf 125905692565667)) (node (lf 120960574849172) (lf 8412679184486756958292) (lf 120960574849172) (lf 120960574849172)) (node (lf 3211535) (lf 828750302432985110) (lf 3211535) (lf 3211535)) (lf 7516667928))) (node (node (node (lf 106663500726404) (lf 774704903854850076) (lf 106663500726404) (lf 106663500726404)) (node (lf 11437512784544503578662) (lf 100062672142390) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 15504007363) (lf 1130484879725854732) (lf 15504007363) (lf 15504007363)) (node (lf 3424613) (lf 104459913527358) (lf 3424613) (lf 3424613))) (node (node (lf 14161191059) (lf 963856088204754972) (lf 14161191059) (lf 14161191059)) (node (lf 5570650179) (lf 1117002666804314170) (lf 5570650179) (lf 5570650179)) (node (lf 7584194605) (lf 1130500274633703462) (lf 7584194605) (lf 7584194605)) (lf 868363)) (node (node (lf 720662262378037388) (lf 116561118134336) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 12175328519691929477130) (lf 8265105225299742343240) (lf 12175328519691929477130) (lf 12175328519691929477130)) (node (lf 136905775456441) (lf 828759097586614280) (lf 136905775456441) (lf 136905775456441)) (lf 1116978477548142616)) (node (node (lf 15436529831) (lf 7084369473998944649260) (lf 15436529831) (lf 15436529831)) (node (lf 6510256201) (lf 1035944470044786772) (lf 6510256201) (lf 6510256201)) (node (lf 3391773) (lf 828753601236353050) (lf 3391773) (lf 3391773)) (lf 1035937872303685656))) (node (node (node (lf 13221798021) (lf 9150404801462079504412) (lf 13221798021) (lf 13221798021)) (node (lf 34638710399019) (lf 8265042165009354391606) (lf 34638710399019) (lf 34638710399019)) (node (lf 1044961022799544484) (lf 1130488178797658132) (lf 1044961022799544484) (lf 1044961022799544484)) (lf 3457393)) (node (node (lf 954848892909928580) (lf 1026906484061798428) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 125907571876035) (lf 125351842578490) (lf 125907571876035) (lf 125907571876035)) (node (lf 62129856716849) (lf 855780694075883568) (lf 62129856716849) (lf 62129856716849)) (lf 105557411708939)) (node (node (lf 35736342749213) (lf 13422641224) (lf 35736342749213) (lf 35736342749213)) (node (lf 129757137707204) (lf 1117002666804641864) (lf 129757137707204) (lf 129757137707204)) (node (lf 2105565) (lf 8559964867118130970636) (lf 2105565) (lf 2105565)) (lf 819749693805658136)) (node (node (lf 33538393350181) (lf 8412580083304722071596) (lf 33538393350181) (lf 33538393350181)) (node (lf 12765570287955625000986) (lf 9150611998930776129622) (lf 12765570287955625000986) (lf 12765570287955625000986)) (node (lf 3391789) (lf 855771895499833376) (lf 3391789) (lf 3391789)) (lf 1035944469373550616))) (node (node (node (lf 352267) (lf 7896071240443822080028) (lf 352267) (lf 352267)) (node (lf 4094009373) (lf 963870381855916086) (lf 4094009373) (lf 4094009373)) (node (lf 62129454243941) (lf 1130507970141470742) (lf 62129454243941) (lf 62129454243941)) (lf 3473789)) (node (node (lf 1677910025) (lf 123156845821996) (lf 1677910025) (lf 1677910025)) (node (lf 8412670170696942895236) (lf 918839884214009920) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 2056439) (lf 138001460740158) (lf 2056439) (lf 2056439)) (lf 112157300195339)) (node (node (lf 123158188531868) (lf 126458065109076) (lf 123158188531868) (lf 123158188531868)) (node (lf 14295916739) (lf 1117004865827717196) (lf 14295916739) (lf 14295916739)) (node (lf 3318163) (lf 6493929535256949604372) (lf 3318163) (lf 3318163)) (lf 900819985864507416)) (node (node (lf 3288719399) (lf 954857685043019820) (lf 3288719399) (lf 3288719399)) (node (lf 15101305037) (lf 1035951067114553440) (lf 15101305037) (lf 15101305037)) (node (lf 3408193) (lf 101166210482214) (lf 3408193) (lf 3408193)) (lf 1026943867054456856)))) (node (node (node (node (lf 155659) (lf 125354795368476) (lf 155659) (lf 155659)) (node (lf 1573041) (lf 1026915280154820652) (lf 1573041) (lf 1573041)) (node (lf 15101296800) (lf 1130491476527284232) (lf 15101296800) (lf 15101296800)) (node (lf 3490133) (lf 104465953439806) (lf 3490133) (lf 3490133))) (node (node (lf 2214731785) (lf 8412634117704157593628) (lf 2214731785) (lf 2214731785)) (node (lf 106115691389089) (lf 105559156588602) (lf 106115691389089) (lf 106115691389089)) (node (lf 13355938164705535475786) (lf 138001058627616) (lf 13355938164705535475786) (lf 13355938164705535475786)) (lf 963856087935844363)) (node (node (lf 15944730714125) (lf 13690830906) (lf 15944730714125) (lf 15944730714125)) (node (lf 57729796874249) (lf 7822338331533634011208) (lf 57729796874249) (lf 57729796874249)) (node (lf 7986667575) (lf 828744803935240200) (lf 7986667575) (lf 7986667575)) (lf 85765799510040)) (node (node (lf 125905692565637) (lf 136354475212896) (lf 125905692565637) (lf 125905692565637)) (node (lf 16577650839) (lf 1026937269984641108) (lf 16577650839) (lf 16577650839)) (node (lf 3326223) (lf 7010555464011580047382) (lf 3326223) (lf 3326223)) (lf 105559156588568))) (node (node (node (lf 4630585349) (lf 774704904928591900) (lf 4630585349) (lf 4630585349)) (node (lf 105015642742935) (lf 7822284278442500816950) (lf 105015642742935) (lf 105015642742935)) (node (lf 57731139018789) (lf 1130493675819008012) (lf 57731139018789) (lf 57731139018789)) (node (lf 3408231) (lf 1044942872669454404) (lf 3408231) (lf 3408231))) (node (node (lf 1220629) (lf 963856089681149980) (lf 1220629) (lf 1220629)) (node (lf 15235326147) (lf 112157702848570) (lf 15235326147) (lf 15235326147)) (node (lf 15906676941) (lf 137999850012710) (lf 15906676941) (lf 15906676941)) (lf 94561892663303)) (node (node (lf 990879889489035404) (lf 125357211287616) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 51132727140427) (lf 1008916274136957000) (lf 51132727140427) (lf 51132727140427)) (node (lf 140754200477880) (lf 8560081958509419560968) (lf 140754200477880) (lf 140754200477880)) (lf 12885426200)) (node (node (lf 90068884478223274941366282) (lf 954857684640153644) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 5704851481) (lf 1026938369496268886) (lf 5704851481) (lf 5704851481)) (node (lf 3178785) (lf 855768596562296858) (lf 3178785) (lf 3178785)) (lf 963882476215304216))) (node (node (node (lf 1122313) (lf 954848888547131420) (lf 1122313) (lf 1122313)) (node (lf 34638576050203) (lf 9150485880549023481910) (lf 34638576050203) (lf 34638576050203)) (node (lf 61029942616103) (lf 1130500273425743892) (lf 61029942616103) (lf 61029942616103)) (lf 3375481)) (node (node (lf 84023517438318590189256710) (lf 1035913683719208988) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 117111747322053) (lf 7517061178) (lf 117111747322053) (lf 117111747322053)) (node (lf 13577312604388730732592) (lf 138000521216048) (lf 13577312604388730732592) (lf 13577312604388730732592)) (lf 7114014731)) (node (node (lf 35736342732817) (lf 117661435084876) (lf 35736342732817) (lf 35736342732817)) (node (lf 53331750395977) (lf 8412670172889455689804) (lf 53331750395977) (lf 53331750395977)) (node (lf 7986864191) (lf 7010483400919983849484) (lf 7986864191) (lf 7986864191)) (lf 918828887084204056)) (node (node (lf 90673421238057828838834188) (lf 7822320301741961707564) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 1810525) (lf 1035951066443415642) (lf 1810525) (lf 1810525)) (node (lf 3408183) (lf 8560172043696106668064) (lf 3408183) (lf 3408183)) (lf 1008923970718318616))) (node (node (node (lf 80999653353768227677749252) (lf 8486367050803601473564) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 4362592311) (lf 963870382929657910) (lf 4362592311) (lf 4362592311)) (node (lf 62129454243913) (lf 137998776516630) (lf 62129454243913) (lf 62129454243913)) (lf 3383707)) (node (node (lf 2214797321) (lf 11543642156) (lf 2214797321) (lf 2214797321)) (node (lf 15503794371) (lf 954868681233039424) (lf 15503794371) (lf 15503794371)) (node (lf 2056403) (lf 16844980298) (lf 2056403) (lf 2056403)) (lf 117653784674315)) (node (node (lf 2886000675) (lf 14362034262) (lf 2886000675) (lf 2886000675)) (node (lf 963886882651390098) (lf 9150593979034708475980) (lf 963886882651390098) (lf 963886882651390098)) (node (lf 3383707) (lf 828753600833699860) (lf 3383707) (lf 3383707)) (lf 100061598367768)) (node (node (lf 4228243499) (lf 954857686116761644) (lf 4228243499) (lf 4228243499)) (node (lf 14832738461) (lf 9150621013826612281444) (lf 14832738461) (lf 14832738461)) (node (lf 3522881) (lf 882796791798988838) (lf 3522881) (lf 3522881)) (lf 1117015860944044056)))) (node (node (node (node (lf 548899) (lf 136349911810076) (lf 548899) (lf 548899)) (node (lf 1507492) (lf 1035922479812231212) (lf 1507492) (lf 1507492)) (node (lf 140752589652128) (lf 1130500272620437512) (lf 140752589652128) (lf 140752589652128)) (node (lf 3490139) (lf 1044942878038360132) (lf 3490139) (lf 3490139))) (node (node (lf 5436088337) (lf 9150503880653881835548) (lf 5436088337) (lf 5436088337)) (node (lf 141300197695665) (lf 105560632983610) (lf 141300197695665) (lf 141300197695665)) (node (lf 13355938164155175485482) (lf 137999447359520) (lf 13355938164155175485482) (lf 13355938164155175485482)) (lf 85769020735499)) (node (node (lf 85837127663781805736280076) (lf 15033172026) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 15638012041) (lf 9150503904843137646664) (lf 15638012041) (lf 15638012041)) (node (lf 16577781975) (lf 828750301493461000) (lf 16577781975) (lf 16577781975)) (lf 954848888546885656)) (node (node (lf 10846928735012479320070) (lf 136354743648356) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 8120885333) (lf 8486511196778003169364) (lf 8120885333) (lf 8120885333)) (node (lf 3211543) (lf 101165136855062) (lf 3211543) (lf 3211543)) (lf 105560230330392))) (node (node (node (lf 10000343173) (lf 7379517370382741323804) (lf 10000343173) (lf 10000343173)) (node (lf 1107986675685179542) (lf 8412580088802280210486) (lf 1107986675685179542) (lf 1107986675685179542)) (node (lf 107598678076773038304034852) (lf 138001058463756) (lf 107598678076773038304034852) (lf 107598678076773038304034852)) (lf 3391851)) (node (node (lf 10182981044251920580612) (lf 85769021243420) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 46734412161093) (lf 1008923970718318650) (lf 46734412161093) (lf 46734412161093)) (node (lf 62129856929895) (lf 138001058709546) (lf 62129856929895) (lf 62129856929895)) (lf 1008900880973791243)) (node (node (lf 6375612447) (lf 136352327729216) (lf 6375612447) (lf 6375612447)) (node (lf 59928820162629) (lf 9150593976835685220424) (lf 59928820162629) (lf 59928820162629)) (node (lf 893021) (lf 1044936277747367944) (lf 893021) (lf 893021)) (lf 14362001432)) (node (node (lf 11544125602) (lf 1026915279751823404) (lf 11544125602) (lf 11544125602)) (node (lf 8120967193) (lf 1117010363385856086) (lf 8120967193) (lf 8120967193)) (node (lf 3211559) (lf 828753601639006240) (lf 3211559) (lf 3211559)) (lf 1035940071326973976))) (node (node (node (lf 9740205143287027277830) (lf 1026906483658801180) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 11584834534455803985946) (lf 918834386655871030) (lf 11584834534455803985946) (lf 11584834534455803985946)) (node (lf 108203214782563847118798886) (lf 137998642298900) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3473785)) (node (node (lf 117659959222418) (lf 100067101294636) (lf 117659959222418) (lf 117659959222418)) (node (lf 125907571875973) (lf 900825484630753344) (lf 125907571875973) (lf 125907571875973)) (node (lf 958515) (lf 16845832272) (lf 958515) (lf 958515)) (lf 963875879145439243)) (node (node (lf 87045020344130017658339344) (lf 126457528238156) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 12396644407632368042000) (lf 8265105227498765598796) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 210014640521278) (lf 8560054939110678544396) (lf 210014640521278) (lf 210014640521278)) (lf 1008900880973791256)) (node (node (lf 95119232770189) (lf 900814490990870572) (lf 95119232770189) (lf 95119232770189)) (node (lf 6241869853) (lf 1035953265466703962) (lf 6241869853) (lf 6241869853)) (node (lf 3391803) (lf 8560054952304818077732) (lf 3391803) (lf 3391803)) (lf 117655261069336))) (node (node (node (lf 112711552966797) (lf 7527172387765978988572) (lf 112711552966797) (lf 112711552966797)) (node (lf 12886466742) (lf 100063075057718) (lf 12886466742) (lf 12886466742)) (node (lf 66527500738633) (lf 1130496975293464602) (lf 66527500738633) (lf 66527500738633)) (lf 3506559)) (node (node (lf 50031738740763) (lf 109963377180726) (lf 50031738740763) (lf 50031738740763)) (node (lf 1761475) (lf 8412679173491640680512) (lf 1761475) (lf 1761475)) (node (lf 958565) (lf 16845094992) (lf 958565) (lf 958565)) (lf 125351037190151)) (node (node (lf 11476967587) (lf 14362214486) (lf 11476967587) (lf 11476967587)) (node (lf 102762974726246480931749908) (lf 9150611993433217990732) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 3260681) (lf 855765298430066708) (lf 3260681) (lf 3260681)) (lf 100063074762776)) (node (node (lf 7449600047) (lf 8265105209906579554348) (lf 7449600047) (lf 7449600047)) (node (lf 6376087583) (lf 126451354255462) (lf 6376087583) (lf 6376087583)) (node (lf 3162443) (lf 855785096081817648) (lf 3162443) (lf 3162443)) (lf 126451354222616)))) (node (node (node (node (lf 1597573) (lf 7379472334386467536924) (lf 1597573) (lf 1597573)) (node (lf 12349374612) (lf 954863182198292534) (lf 12349374612) (lf 12349374612)) (node (lf 7181492323) (lf 137997836746760) (lf 7181492323) (lf 7181492323)) (node (lf 3408225) (lf 12348932190) (lf 3408225) (lf 3408225))) (node (node (lf 1812111379) (lf 8412670146501176623132) (lf 1812111379) (lf 1812111379)) (node (lf 1153027620231119008) (lf 1008916274136809530) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 7315742797) (lf 1130507971080994852) (lf 7315742797) (lf 7315742797)) (lf 12885426187)) (node (node (lf 88521223397517) (lf 917562) (lf 88521223397517) (lf 88521223397517)) (node (lf 58829979623499) (lf 8412670170690432434248) (lf 58829979623499) (lf 58829979623499)) (node (lf 2039929) (lf 8560009900915381501960) (lf 2039929) (lf 2039929)) (lf 1026906483658555416)) (node (node (lf 127005875298467) (lf 917610) (lf 127005875298467) (lf 127005875298467)) (node (lf 6510272537) (lf 1026937270387376212) (lf 6510272537) (lf 6510272537)) (node (lf 3195163) (lf 855766398881218582) (lf 3195163) (lf 3195163)) (lf 963880277192015896))) (node (node (node (lf 11074117765) (lf 819740900128636956) (lf 11074117765) (lf 11074117765)) (node (lf 136902151184567) (lf 7527172402059630149686) (lf 136902151184567) (lf 136902151184567)) (node (lf 130307766132901) (lf 76973666451468) (lf 130307766132901) (lf 130307766132901)) (lf 3539307)) (node (node (lf 10537312389) (lf 8486511165991677591580) (lf 10537312389) (lf 10537312389)) (node (lf 97926681115941660810297348) (lf 7114276922) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 7449960551) (lf 138000118562858) (lf 7449960551) (lf 7449960551)) (lf 864791188308672523)) (node (node (lf 4228112407) (lf 13422510152) (lf 4228112407) (lf 4228112407)) (node (lf 100344827939107644646129676) (lf 9150611991234194735176) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 2105595) (lf 882780299124572168) (lf 2105595) (lf 2105595)) (lf 15435874328)) (node (node (lf 33538393350187) (lf 7379562415175108132908) (lf 33538393350187) (lf 33538393350187)) (node (lf 51133398212635) (lf 1008923971792142422) (lf 51133398212635) (lf 51133398212635)) (node (lf 3162411) (lf 101165807829024) (lf 3162411) (lf 3162411)) (lf 963886874261880856))) (node (node (node (lf 13422895236) (lf 1116978477548388380) (lf 13422895236) (lf 13422895236)) (node (lf 4094124077) (lf 8486457137089800208438) (lf 4094124077) (lf 4094124077)) (node (lf 15638257831) (lf 1130494776001740822) (lf 15638257831) (lf 15638257831)) (lf 3375485)) (node (node (lf 13745439023113) (lf 112161729380396) (lf 13745439023113) (lf 13745439023113)) (node (lf 125908377182341) (lf 900825486107148352) (lf 125908377182341) (lf 125908377182341)) (node (lf 811091) (lf 1130511271360757822) (lf 811091) (lf 811091)) (lf 105560230330379)) (node (node (lf 12886220956) (lf 117661971955796) (lf 12886220956) (lf 12886220956)) (node (lf 5839167571) (lf 1008918473160212556) (lf 5839167571) (lf 5839167571)) (node (lf 141303889002688) (lf 855760901323079692) (lf 141303889002688) (lf 141303889002688)) (lf 94565516541976)) (node (node (lf 1062946280693907596) (lf 918828889097732140) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 6241820749) (lf 126451354222682) (lf 6241820749) (lf 6241820749)) (node (lf 3522875) (lf 828755801064947750) (lf 3522875) (lf 3522875)) (lf 126450683035672))) (node (node (node (lf 918828892453707908) (lf 8265042150715703230492) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 1564854) (lf 1008906379203444790) (lf 1564854) (lf 1564854)) (node (lf 136904835915977) (lf 137999044657178) (lf 136904835915977) (lf 136904835915977)) (lf 105557411430411)) (node (node (lf 85232590957989897410068490) (lf 123157516910646) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 5436416069) (lf 1026926274868363328) (lf 5436416069) (lf 5436416069)) (node (lf 8121147495) (lf 16845226078) (lf 8121147495) (lf 8121147495)) (lf 123152416636939)) (node (node (lf 15235113123) (lf 15435874394) (lf 15235113123) (lf 15235113123)) (node (lf 120960574963908) (lf 1117004865827848268) (lf 120960574963908) (lf 120960574963908)) (node (lf 3244301) (lf 1044916484793237524) (lf 3244301) (lf 3244301)) (lf 116553870163992)) (node (node (lf 62126769446929) (lf 9150548925446248644652) (lf 62126769446929) (lf 62126769446929)) (node (lf 53332690051153) (lf 137998105485324) (lf 53332690051153) (lf 53332690051153)) (node (lf 3457357) (lf 855780691190202416) (lf 3457357) (lf 3457357)) (lf 100066027552796))))) (node (node (node (node (node (lf 286725) (lf 116558702215196) (lf 286725) (lf 286725)) (node (lf 12886352044) (lf 8412724198492798189612) (lf 12886352044) (lf 12886352044)) (node (lf 6510223393) (lf 1130484879457419272) (lf 6510223393) (lf 6510223393)) (node (lf 3375445) (lf 1044931877956026416) (lf 3375445) (lf 3375445))) (node (node (lf 1140957193) (lf 7822338307344378200092) (lf 1140957193) (lf 1140957193)) (node (lf 1441187619047604256) (lf 900825483422728250) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 136355080093896) (lf 1130494776672829472) (lf 136355080093896) (lf 136355080093896)) (lf 819740897712504843)) (node (node (lf 1286173) (lf 136351656640566) (lf 1286173) (lf 1286173)) (node (lf 57729259970569) (lf 9150593972437638709312) (lf 57729259970569) (lf 57729259970569)) (node (lf 974903) (lf 7010429355525432049672) (lf 974903) (lf 974903)) (lf 10469212184)) (node (node (lf 15369281699) (lf 126458870415456) (lf 15369281699) (lf 15369281699)) (node (lf 1761367) (lf 963886875604074580) (lf 1761367) (lf 1761367)) (node (lf 3244303) (lf 7010483406417541988374) (lf 3244303) (lf 3244303)) (lf 900825483422728216))) (node (node (node (lf 872488965) (lf 8264916049926136627228) (lf 872488965) (lf 872488965)) (node (lf 11437512784544503578646) (lf 1116992771199549494) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 15504007331) (lf 1130485979237498892) (lf 15504007331) (lf 15504007331)) (node (lf 3457381) (lf 104460987269182) (lf 3457381) (lf 3457381))) (node (node (lf 10403111059) (lf 8265105201110486532124) (lf 10403111059) (lf 10403111059)) (node (lf 6644392003) (lf 112156226453562) (lf 6644392003) (lf 6644392003)) (node (lf 7315693645) (lf 138001058676774) (lf 7315693645) (lf 7315693645)) (lf 16643981319)) (node (node (lf 990879889489084564) (lf 117660629778496) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 12175328519691862294538) (lf 8412679177889687191624) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 141303956185273) (lf 7010555456314998652936) (lf 141303956185273) (lf 141303956185273)) (lf 11543085080)) (node (node (lf 1400875) (lf 7896026213243641315372) (lf 1400875) (lf 1400875)) (node (lf 8120967253) (lf 116555749605460) (lf 8120967253) (lf 8120967253)) (node (lf 3440925) (lf 828759098794573850) (lf 3440925) (lf 3440925)) (lf 109958679560216))) (node (node (node (lf 73735) (lf 864776894657544220) (lf 73735) (lf 73735)) (node (lf 34638710399003) (lf 8412616117599299239990) (lf 34638710399003) (lf 34638710399003)) (node (lf 1062975421309026468) (lf 1130491477332590612) (lf 1062975421309026468) (lf 1062975421309026468)) (lf 3482023)) (node (node (lf 1237015) (lf 1026906484464451612) (lf 1237015) (lf 1237015)) (node (lf 117111747289283) (lf 1117018059967332410) (lf 117111747289283) (lf 117111747289283)) (node (lf 62129454063665) (lf 1130507971886301232) (lf 62129454063665) (lf 62129454063665)) (lf 112155286781963)) (node (node (lf 35736342749209) (lf 13422690376) (lf 35736342749209) (lf 35736342749209)) (node (lf 129757137707148) (lf 7896161338824648720460) (lf 129757137707148) (lf 129757137707148)) (node (lf 1941725) (lf 7010456379322219577356) (lf 1941725) (lf 1941725)) (lf 94561892663320)) (node (node (lf 26941055082509) (lf 864785693971841068) (lf 26941055082509) (lf 26941055082509)) (node (lf 12765570287955624935450) (lf 117655261233238) (lf 12765570287955624935450) (lf 12765570287955624935450)) (node (lf 3457325) (lf 855771896439357472) (lf 3457325) (lf 3457325)) (lf 116555346771992))) (node (node (node (lf 614411) (lf 864776896402423836) (lf 614411) (lf 614411)) (node (lf 1564735) (lf 8265105215404137693238) (lf 1564735) (lf 1564735)) (node (lf 66527500755045) (lf 137998776221718) (lf 66527500755045) (lf 66527500755045)) (lf 3506557)) (node (node (lf 18143619751945) (lf 125355869110316) (lf 18143619751945) (lf 18143619751945)) (node (lf 8412670172895966150788) (lf 7896161332227578953792) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 2023651) (lf 104461457276990) (lf 2023651) (lf 2023651)) (lf 116555346771979)) (node (node (lf 1335331) (lf 14227947604) (lf 1335331) (lf 1335331)) (node (lf 14295916691) (lf 8412724216084984234060) (lf 14295916691) (lf 14295916691)) (node (lf 3449251) (lf 7010438369321756573716) (lf 3449251) (lf 3449251)) (lf 918834384642424856)) (node (node (lf 4228259887) (lf 8265096202707324796972) (lf 4228259887) (lf 4228259887)) (node (lf 15101304989) (lf 123152819372128) (lf 15101304989) (lf 15101304989)) (node (lf 3440961) (lf 101166210596902) (lf 3440961) (lf 3440961)) (lf 1035951066443415576)))) (node (node (node (node (lf 548875) (lf 126454307012636) (lf 548875) (lf 548875)) (node (lf 12886352044) (lf 1026915280557473836) (lf 12886352044) (lf 12886352044)) (node (lf 140752589652128) (lf 1130493675550572552) (lf 140752589652128) (lf 140752589652128)) (node (lf 3359067) (lf 1044939579503476798) (lf 3359067) (lf 3359067))) (node (node (lf 3288473609) (lf 8486421093999130017820) (lf 3288473609) (lf 3288473609)) (node (lf 141300197744825) (lf 1008911876090232890) (lf 141300197744825) (lf 141300197744825)) (node (lf 13355938164705535475754) (lf 1130507970812559392) (lf 13355938164705535475754) (lf 13355938164705535475754)) (lf 85767946993675)) (node (node (lf 18143888187405) (lf 14227767354) (lf 18143888187405) (lf 18143888187405)) (node (lf 7047028745) (lf 918844281186779208) (lf 7047028745) (lf 7047028745)) (node (lf 16712130791) (lf 7010438362724686807048) (lf 16712130791) (lf 16712130791)) (lf 864776894657298456)) (node (node (lf 15369281669) (lf 126459138850916) (lf 15369281669) (lf 15369281669)) (node (lf 135254360342678) (lf 116555346821204) (lf 135254360342678) (lf 135254360342678)) (node (lf 3195157) (lf 8560081966206000955414) (lf 3195157) (lf 3195157)) (lf 1008911876090232856))) (node (node (node (lf 2483134469) (lf 774704905331245084) (lf 2483134469) (lf 2483134469)) (node (lf 855785096552431766) (lf 7896071254737473241142) (lf 855785096552431766) (lf 855785096552431766)) (node (lf 107598678076773038304280644) (lf 1130494775330652172) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3424615) (lf 7382745162) (lf 3424615) (lf 3424615))) (node (node (lf 46731190542357) (lf 9150548916650155622428) (lf 46731190542357) (lf 46731190542357)) (node (lf 1728707) (lf 963886874261880890) (lf 1728707) (lf 1728707)) (node (lf 15906676909) (lf 137999850127398) (lf 15906676909) (lf 15906676909)) (lf 94561892663307)) (node (node (lf 2214846491) (lf 126456722931776) (lf 2214846491) (lf 2214846491)) (node (lf 59928820162635) (lf 109958679707720) (lf 59928820162635) (lf 59928820162635)) (node (lf 136905708339384) (lf 855785093397463048) (lf 136905708339384) (lf 136905708339384)) (lf 13422362648)) (node (node (lf 90068884532267570048622602) (lf 963864884029112364) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 8120868889) (lf 1035945568885227606) (lf 8120868889) (lf 8120868889)) (node (lf 3211553) (lf 855768597904474138) (lf 3211553) (lf 3211553)) (lf 112156226453528))) (node (node (node (lf 9739988966106397196292) (lf 963856087936090140) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 32439015923739) (lf 918834385582129206) (lf 32439015923739) (lf 32439015923739)) (node (lf 61029808365607) (lf 138001058529300) (lf 61029808365607) (lf 61029808365607)) (lf 3408249)) (node (node (lf 118209782145171) (lf 85769424027676) (lf 118209782145171) (lf 118209782145171)) (node (lf 125907840344261) (lf 7527172407557188288576) (lf 125907840344261) (lf 125907840344261)) (node (lf 974965) (lf 138000521347120) (lf 974965) (lf 974965)) (lf 7516667915)) (node (node (lf 53330676293661) (lf 13690945612) (lf 53330676293661) (lf 53330676293661)) (node (lf 62127843418185) (lf 954875278302806092) (lf 62127843418185) (lf 62127843418185)) (node (lf 7449862207) (lf 8560027917512914272268) (lf 7449862207) (lf 7449862207)) (lf 954857684640038936)) (node (node (lf 97318390292645) (lf 7896107278036934131756) (lf 97318390292645) (lf 97318390292645)) (node (lf 6510321755) (lf 123152416637018) (lf 6510321755) (lf 6510321755)) (node (lf 3424567) (lf 1044923081460154400) (lf 3424567) (lf 3424567)) (lf 1026938369496236056))) (node (node (node (lf 81000833945388945089052676) (lf 864776897476165660) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 4362592287) (lf 963870383332311094) (lf 4362592287) (lf 4362592287)) (node (lf 66527500755017) (lf 1130491477735243802) (lf 66527500755017) (lf 66527500755017)) (lf 3408255)) (node (node (lf 1269787) (lf 136350985551916) (lf 1269787) (lf 1269787)) (node (lf 1761481) (lf 9150539929242110165056) (lf 1761481) (lf 1761481)) (node (lf 1859795) (lf 16845094986) (lf 1859795) (lf 1859795)) (lf 1008923970718318603)) (node (node (lf 3422904355) (lf 123159664394326) (lf 3422904355) (lf 3422904355)) (node (lf 1744981) (lf 8486529206778466173004) (lf 1744981) (lf 1744981)) (node (lf 3178761) (lf 7010555462912068419604) (lf 3178761) (lf 3178761)) (lf 1008906378532012056)) (node (node (lf 7449468971) (lf 954857686519414828) (lf 7449468971) (lf 7449468971)) (node (lf 6510338139) (lf 125351842627684) (lf 6510338139) (lf 6510338139)) (node (lf 3547567) (lf 8560081977201117233194) (lf 3547567) (lf 3547567)) (lf 125351439925272)))) (node (node (node (node (lf 77978150488493595035746308) (lf 6715389547731715719196) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1507476) (lf 94565517049900) (lf 1507476) (lf 1507476)) (node (lf 1859683) (lf 138001058430984) (lf 1859683) (lf 1859683)) (node (lf 3539291) (lf 107764488454212) (lf 3539291) (lf 3539291))) (node (node (lf 5436219409) (lf 7896161312436369653788) (lf 5436219409) (lf 5436219409)) (node (lf 141300197695649) (lf 1116998268757737530) (lf 141300197695649) (lf 141300197695649)) (node (lf 1941613) (lf 137999447474208) (lf 1941613) (lf 1941613)) (lf 85769423388683)) (node (node (lf 85837127663780156267462668) (lf 15301640250) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 128106595131529) (lf 7896161336625625464904) (lf 128106595131529) (lf 128106595131529)) (node (lf 16577781943) (lf 7010483398720960593928) (lf 16577781943) (lf 16577781943)) (lf 963856087935844376)) (node (node (lf 10847144907794593103878) (lf 15435907174) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 5839167513) (lf 1008922871877861460) (lf 5839167513) (lf 5839167513)) (node (lf 3227927) (lf 1044936278686892054) (lf 3227927) (lf 3227927)) (lf 1116998268757737496))) (node (node (node (lf 11074084997) (lf 7527091322972686172188) (lf 11074084997) (lf 11074084997)) (node (lf 1107989974220062870) (lf 8486367065097252634678) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 128108474425509) (lf 1130507969470382092) (lf 128108474425509) (lf 128108474425509)) (lf 3441003)) (node (node (lf 10537312403) (lf 85769423896604) (lf 10537312403) (lf 10537312403)) (node (lf 55530505183301) (lf 1117010363385823290) (lf 55530505183301) (lf 55530505183301)) (node (lf 7584211051) (lf 1130507971483648042) (lf 7584211051) (lf 7584211051)) (lf 94565113888779)) (node (node (lf 2080595991) (lf 112163608428616) (lf 2080595991) (lf 2080595991)) (node (lf 44535388872717) (lf 8486529204579442917448) (lf 44535388872717) (lf 44535388872717)) (node (lf 892989) (lf 855758701360300040) (lf 892989) (lf 892989)) (lf 737304)) (node (node (lf 1400994) (lf 1035922479140782124) (lf 1400994) (lf 1400994)) (node (lf 8120770585) (lf 8412724221582542372950) (lf 8120770585) (lf 8120770585)) (node (lf 3227943) (lf 855785095008075808) (lf 3227943) (lf 3227943)) (lf 112157300195352))) (node (node (node (lf 1122436) (lf 1035913683047759900) (lf 1122436) (lf 1122436)) (node (lf 11584825526706189451290) (lf 7896161326730020814902) (lf 11584825526706189451290) (lf 11584825526706189451290)) (node (lf 15638257891) (lf 1130488178931875862) (lf 15638257891) (lf 15638257891)) (lf 3539321)) (node (node (lf 14362787991) (lf 11543199788) (lf 14362787991) (lf 14362787991)) (node (lf 125908377247941) (lf 8265042170506912530496) (lf 125908377247941) (lf 125908377247941)) (node (lf 974947) (lf 16845832286) (lf 974947) (lf 974947)) (lf 105559156588555)) (node (node (lf 87046200935750735069642768) (lf 13691076684) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 12396716465226405969936) (lf 8412679180088710447180) (lf 12396716465226405969936) (lf 12396716465226405969936)) (node (lf 17249018081) (lf 8560081960708442816524) (lf 17249018081) (lf 17249018081)) (lf 1026915279751708696)) (node (node (lf 97318390243469) (lf 918828888023990316) (lf 97318390243469) (lf 97318390243469)) (node (lf 6510321749) (lf 125351842578522) (lf 6510321749) (lf 6510321749)) (node (lf 3440955) (lf 8560081973902582349860) (lf 3440955) (lf 3440955)) (lf 1117010363385823256))) (node (node (node (lf 94568470126724) (lf 7822320292945868685340) (lf 94568470126724) (lf 94568470126724)) (node (lf 12886466742) (lf 1116992771199811638) (lf 12886466742) (lf 12886466742)) (node (lf 66528037642313) (lf 1130500273828397082) (lf 66528037642313) (lf 66528037642313)) (lf 3539327)) (node (node (lf 85231410240267290920763402) (lf 116560447045686) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 1892567) (lf 963875880487796800) (lf 1892567) (lf 1892567)) (node (lf 958549) (lf 138004279394384) (lf 958549) (lf 958549)) (lf 125351037190155)) (node (node (lf 15235063971) (lf 136353804124246) (lf 15235063971) (lf 15235063971)) (node (lf 121510330785941) (lf 1035940071998275660) (lf 121510330785941) (lf 121510330785941)) (node (lf 3293449) (lf 855765299369590804) (lf 3293449) (lf 3293449)) (lf 1116992771199516696)) (node (node (lf 1450033) (lf 8412679162496524402732) (lf 1450033) (lf 1450033)) (node (lf 12913153249393756520478) (lf 1117019159479009382) (lf 12913153249393756520478) (lf 12913153249393756520478)) (node (lf 3195211) (lf 882806693846089776) (lf 3195211) (lf 3195211)) (lf 7517061144)))) (node (node (node (node (lf 1335443) (lf 7527046286976412385308) (lf 1335443) (lf 1335443)) (node (lf 1499191) (lf 963870381587251254) (lf 1499191) (lf 1499191)) (node (lf 15504023779) (lf 137997836861448) (lf 15504023779) (lf 15504023779)) (node (lf 3514795) (lf 127555697754216) (lf 3514795) (lf 3514795))) (node (node (lf 1812127763) (lf 954848890023739420) (lf 1812127763) (lf 1812127763)) (node (lf 1153027620231053472) (lf 1026930672914726970) (lf 1153027620231053472) (lf 1153027620231053472)) (node (lf 7315742765) (lf 137999715909668) (lf 7315742765) (lf 7315742765)) (lf 13690830855)) (node (node (lf 86322065875085) (lf 16643981370) (lf 86322065875085) (lf 86322065875085)) (node (lf 58829979607107) (lf 954873079682203720) (lf 58829979607107) (lf 58829979607107)) (node (lf 1693419988264583272) (lf 828753600028393480) (lf 1693419988264583272) (lf 1693419988264583272)) (lf 1035913683047514136)) (node (node (lf 12215181474) (lf 16643981418) (lf 12215181474) (lf 12215181474)) (node (lf 8120885321) (lf 1026937270790029396) (lf 8120885321) (lf 8120885321)) (node (lf 3277083) (lf 855766399954960406) (lf 3277083) (lf 3277083)) (lf 109957203165208))) (node (node (node (lf 13221601413) (lf 8264961085922410414108) (lf 13221601413) (lf 13221601413)) (node (lf 16711688377) (lf 7822320307239519846454) (lf 16711688377) (lf 16711688377)) (node (lf 128108474179749) (lf 137998105296908) (lf 128108474179749) (lf 128108474179749)) (lf 3285391)) (node (node (lf 117108525670533) (lf 1008892085552283676) (lf 117108525670533) (lf 117108525670533)) (node (lf 97926681115943860034904068) (lf 7516930106) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 62129856946281) (lf 138000118693930) (lf 62129856946281) (lf 62129856946281)) (lf 100061598367755)) (node (node (lf 6375596055) (lf 123158724870216) (lf 6375596055) (lf 6375596055)) (node (lf 100344827939109294114897932) (lf 1035937872975020104) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 2056429) (lf 8560172030501967134728) (lf 2056429) (lf 2056429)) (lf 868376)) (node (node (lf 26941055131661) (lf 7822284272944942678060) (lf 26941055131661) (lf 26941055131661)) (node (lf 52232909840411) (lf 9150593984532266614870) (lf 52232909840411) (lf 52232909840411)) (node (lf 3195179) (lf 1044936279357980704) (lf 3195179) (lf 3195179)) (lf 116554273030168))) (node (node (node (lf 1638537) (lf 7379562406379015110684) (lf 1638537) (lf 1638537)) (node (lf 4094124061) (lf 954863183674900534) (lf 4094124061) (lf 4094124061)) (node (lf 15504007335) (lf 1130496975025029142) (lf 15504007335) (lf 15504007335)) (lf 3391869)) (node (node (lf 1677910037) (lf 116559775957036) (lf 1677910037) (lf 1677910037)) (node (lf 8412670172896167502018) (lf 918839883140268096) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 811059) (lf 104461456982078) (lf 811059) (lf 811059)) (lf 105560632983563)) (node (node (lf 15033704604) (lf 14227816532) (lf 15033704604) (lf 15033704604)) (node (lf 6107603027) (lf 1035940071327088716) (lf 6107603027) (lf 6107603027)) (node (lf 3187075) (lf 8560172032700990390284) (lf 3187075) (lf 3187075)) (lf 1116987273641295896)) (node (node (lf 1062944631225090188) (lf 918828889500385324) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 6241820701) (lf 7517061210) (lf 6241820701) (lf 6241820701)) (node (lf 3277119) (lf 828759099599880230) (lf 3277119) (lf 3277119)) (lf 7114276888))) (node (node (node (lf 139275) (lf 8412616103305648078876) (lf 139275) (lf 139275)) (node (lf 1581121) (lf 9150593966940080570422) (lf 1581121) (lf 1581121)) (node (lf 136904835899593) (lf 137999044706330) (lf 136904835899593) (lf 136904835899593)) (lf 123151744958475)) (node (node (lf 10470252690) (lf 125356540198966) (lf 10470252690) (lf 10470252690)) (node (lf 57729796874309) (lf 105560633196608) (lf 57729796874309) (lf 57729796874309)) (node (lf 8121147479) (lf 138004279443560) (lf 8121147479) (lf 8121147479)) (lf 123152819290123)) (node (node (lf 1017906985415508131) (lf 868442) (lf 1017906985415508131) (lf 1017906985415508131)) (node (lf 120960574963860) (lf 1117004865827897420) (lf 120960574963860) (lf 120960574963860)) (node (lf 3260685) (lf 5903651740395191353366) (lf 3260685) (lf 3260685)) (lf 117653516009496)) (node (node (lf 11215908654132681342992) (lf 1008900880974168108) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 53332690051105) (lf 137999716098084) (lf 53332690051105) (lf 53332690051105)) (node (lf 3490125) (lf 855780692532379696) (lf 3490125) (lf 3490125)) (lf 10469457948))))) (node (node (node (node (node (lf 548869) (lf 10469720092) (lf 548869) (lf 548869)) (node (lf 1450156) (lf 1008900881645305900) (lf 1450156) (lf 1450156)) (node (lf 12986944728738600452128) (lf 1130485978969063432) (lf 12986944728738600452128) (lf 12986944728738600452128)) (node (lf 3391829) (lf 104465953275966) (lf 3391829) (lf 3391829))) (node (node (lf 3288473613) (lf 7896125283639350624284) (lf 3288473613) (lf 3288473613)) (node (lf 1441187618913386528) (lf 954868679756480570) (lf 1441187618913386528) (lf 1441187618913386528)) (node (lf 136355080077512) (lf 1130496975696117792) (lf 136355080077512) (lf 136355080077512)) (lf 864776894657298443)) (node (node (lf 18143888236565) (lf 12885426234) (lf 18143888236565) (lf 18143888236565)) (node (lf 7047094345) (lf 1026926275271098432) (lf 7047094345) (lf 7047094345)) (node (lf 7986798679) (lf 5903633718300100444168) (lf 7986798679) (lf 7986798679)) (lf 774704900767711256)) (node (node (lf 11611185285) (lf 15033253984) (lf 11611185285) (lf 11611185285)) (node (lf 6376054807) (lf 9150548947436481200212) (lf 6376054807) (lf 6376054807)) (node (lf 3260687) (lf 8560009908611962896406) (lf 3260687) (lf 3260687)) (lf 954868679756480536))) (node (node (node (lf 1409359877) (lf 8412490002516081475612) (lf 1409359877) (lf 1409359877)) (node (lf 105015777091751) (lf 7379562420672666271798) (lf 105015777091751) (lf 105015777091751)) (node (lf 1035953273856082082) (lf 1130488178260787212) (lf 1035953273856082082) (lf 1035953273856082082)) (node (lf 3506533) (lf 1044939574134685758) (lf 3506533) (lf 3506533))) (node (node (lf 14161207443) (lf 8412679153700431380508) (lf 14161207443) (lf 14161207443)) (node (lf 1614019) (lf 1026932871938015290) (lf 1614019) (lf 1614019)) (node (lf 7315693613) (lf 1130507971215212582) (lf 7315693613) (lf 7315693613)) (lf 16643981323)) (node (node (lf 990879889489084556) (lf 12885639232) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 1679437) (lf 963880278936961096) (lf 1679437) (lf 1679437)) (node (lf 140754200477928) (lf 7231916385199915925512) (lf 140754200477928) (lf 140754200477928)) (lf 12214255640)) (node (node (lf 58827831877675) (lf 864785690750566444) (lf 58827831877675) (lf 58827831877675)) (node (lf 6510256153) (lf 1117009263874408532) (lf 6510256153) (lf 6510256153)) (node (lf 3490077) (lf 855785094605422618) (lf 3490077) (lf 3490077)) (lf 1117002666804314136))) (node (node (node (lf 188423) (lf 900805692213379100) (lf 188423) (lf 188423)) (node (lf 33539064422427) (lf 900819988146356278) (lf 33539064422427) (lf 33539064422427)) (node (lf 1062977070777794724) (lf 1130494775867523092) (lf 1062977070777794724) (lf 1062977070777794724)) (lf 3359091)) (node (node (lf 47832447000599) (lf 9150611967044938924060) (lf 47832447000599) (lf 47832447000599)) (node (lf 125907840311491) (lf 126450951569466) (lf 125907840311491) (lf 125907840311491)) (node (lf 13577312605488510992464) (lf 138000521052208) (lf 13577312605488510992464) (lf 13577312605488510992464)) (lf 6040272907)) (node (node (lf 35736342732825) (lf 136352864600136) (lf 35736342732825) (lf 35736342732825)) (node (lf 1062970472097415308) (lf 954875277229064268) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 140754267504860) (lf 693631313395269644) (lf 140754267504860) (lf 140754267504860)) (lf 864785690750451736)) (node (node (lf 59926672416805) (lf 9150449846254446313516) (lf 59926672416805) (lf 59926672416805)) (node (lf 12765561280206010400794) (lf 1117010363386036310) (lf 12765561280206010400794) (lf 12765561280206010400794)) (node (lf 3178801) (lf 855771897513099296) (lf 3178801) (lf 3178801)) (lf 1117009263874179096))) (node (node (node (lf 1155085) (lf 8265006121918684200988) (lf 1155085) (lf 1155085)) (node (lf 35738356244535) (lf 8412679167994082541622) (lf 35738356244535) (lf 35738356244535)) (node (lf 57731273498697) (lf 137998776270870) (lf 57731273498697) (lf 57731273498697)) (lf 3539325)) (node (node (lf 2214797333) (lf 126455380754476) (lf 2214797333) (lf 2214797333)) (node (lf 8412670172896167501956) (lf 8265096213702441074752) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 2023635) (lf 138001460871230) (lf 2023635) (lf 2023635)) (lf 116555749425163)) (node (node (lf 2617548835) (lf 14227996756) (lf 2617548835) (lf 2617548835)) (node (lf 14430134467) (lf 1008918473831350348) (lf 14430134467) (lf 14430134467)) (node (lf 3482023) (lf 7010456383720266088468) (lf 3482023) (lf 3482023)) (lf 954863182198259736)) (node (node (lf 7449485359) (lf 8412670155297269645356) (lf 7449485359) (lf 7449485359)) (node (lf 14832804045) (lf 1117015860944175200) (lf 14832804045) (lf 14832804045)) (node (lf 3473729) (lf 1044936279760633894) (lf 3473729) (lf 3473729)) (lf 123152416636952)))) (node (node (node (node (lf 286739) (lf 10469851164) (lf 286739) (lf 286739)) (node (lf 3959873587) (lf 9150611975841031946284) (lf 3959873587) (lf 3959873587)) (node (lf 140752589652128) (lf 1130494775062216712) (lf 140752589652128) (lf 140752589652128)) (node (lf 3391835) (lf 104465953570878) (lf 3391835) (lf 3391835))) (node (node (lf 5435957257) (lf 918820093004709916) (lf 5435957257) (lf 5435957257)) (node (lf 106115691323553) (lf 1026926274868150330) (lf 106115691323553) (lf 106115691323553)) (node (lf 13355938164705535279146) (lf 137999447310368) (lf 13355938164705535279146) (lf 13355938164705535279146)) (lf 1008892084880637963)) (node (node (lf 33537050976269) (lf 14362001466) (lf 33537050976269) (lf 33537050976269)) (node (lf 15638012101) (lf 8265060189303468556360) (lf 15638012101) (lf 15638012101)) (node (lf 16712130775) (lf 8559964864919107715080) (lf 16712130775) (lf 16712130775)) (lf 900805692213133336)) (node (node (lf 1026915284114751620) (lf 15301689444) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 6510272597) (lf 116555749474388) (lf 6510272597) (lf 6510272597)) (node (lf 3277077) (lf 855785094336987158) (lf 3277077) (lf 3277077)) (lf 1026926274868150296))) (node (node (node (lf 4630618117) (lf 9150359765465805717532) (lf 4630618117) (lf 4630618117)) (node (lf 1107989974287311014) (lf 864791190053584950) (lf 1107989974287311014) (lf 1107989974287311014)) (node (lf 107598678076773038304280612) (lf 1130496974353940492) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3457383) (lf 127550731649098) (lf 3457383) (lf 3457383))) (node (node (lf 10182728842672787832836) (lf 1008892084881145884) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 1859779) (lf 116555346772026) (lf 1859779) (lf 1859779)) (node (lf 15906480301) (lf 137999850258470) (lf 15906480301) (lf 15906480301)) (lf 864785690750451723)) (node (node (lf 2214846487) (lf 12885770304) (lf 2214846487) (lf 2214846487)) (node (lf 44535388921869) (lf 1117002666804461640) (lf 44535388921869) (lf 44535388921869)) (node (lf 140754200363192) (lf 882806691161735176) (lf 140754200363192) (lf 140754200363192)) (lf 13690830872)) (node (node (lf 90068884532267569981440010) (lf 94564040261676) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 8120967241) (lf 117654858448982) (lf 8120967241) (lf 8120967241)) (node (lf 3244321) (lf 8560172040397571784730) (lf 3244321) (lf 3244321)) (lf 1008918473160097816))) (node (node (node (lf 79791760533807327459983364) (lf 85767947239452) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 11584834534455804051498) (lf 8265060179407863906358) (lf 11584834534455804051498) (lf 11584834534455804051498)) (node (lf 65428391780391) (lf 1130507970007253012) (lf 65428391780391) (lf 65428391780391)) (lf 3424633)) (node (node (lf 12215050386) (lf 1116978477548781596) (lf 12215050386) (lf 12215050386)) (node (lf 125908377215173) (lf 7822320312737077985344) (lf 125908377215173) (lf 125908377215173)) (node (lf 958563) (lf 104465953628222) (lf 958563) (lf 958563)) (lf 918839882200645643)) (node (node (lf 35736342700049) (lf 123158993305676) (lf 35736342700049) (lf 35736342700049)) (node (lf 62128917192781) (lf 954875278705459276) (lf 62128917192781) (lf 62128917192781)) (node (lf 210014640652382) (lf 828753600296828940) (lf 210014640652382) (lf 210014640652382)) (lf 963864884028997656)) (node (node (lf 97318390292621) (lf 8265042159511796252716) (lf 97318390292621) (lf 97318390292621)) (node (lf 6241869909) (lf 123152819290202) (lf 6241869909) (lf 6241869909)) (node (lf 3522871) (lf 1044923081460269088) (lf 3522871) (lf 3522871)) (lf 1035945568885194776))) (node (node (node (lf 81000834017446539126980612) (lf 864776897878818844) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 4228341815) (lf 9150548930943806783542) (lf 4228341815) (lf 4228341815)) (node (lf 66528037642341) (lf 1130493676758532122) (lf 66528037642341) (lf 66528037642341)) (lf 3441023)) (node (node (lf 50029725442067) (lf 12214288438) (lf 50029725442067) (lf 50029725442067)) (node (lf 1892553) (lf 963875879414054976) (lf 1892553) (lf 1892553)) (node (lf 137455464104146) (lf 138004279394378) (lf 137455464104146) (lf 137455464104146)) (lf 123151745499143)) (node (node (lf 6644129827) (lf 125358687682646) (lf 6644129827) (lf 6644129827)) (node (lf 6241820741) (lf 1026932872340865100) (lf 6241820741) (lf 6241820741)) (node (lf 3211529) (lf 8560081965106489327636) (lf 3211529) (lf 3211529)) (lf 1026920777309929496)) (node (node (lf 4228243495) (lf 9150539918246993887276) (lf 4228243495) (lf 4228243495)) (node (lf 6510338135) (lf 1117018059967381604) (lf 6510338135) (lf 6510338135)) (node (lf 3227973) (lf 1044936280029069354) (lf 3227973) (lf 3227973)) (lf 125351842578456)))) (node (node (node (node (lf 1204357) (lf 774704901707366428) (lf 1204357) (lf 1204357)) (node (lf 12349374612) (lf 1116987273641803820) (lf 12349374612) (lf 12349374612)) (node (lf 6913040483) (lf 1130507969201946632) (lf 6913040483) (lf 6913040483)) (node (lf 3277151) (lf 127555697705040) (lf 3277151) (lf 3277151))) (node (node (lf 1204243) (lf 954848888949997596) (lf 1204243) (lf 1204243)) (node (lf 141300197630113) (lf 954873077803057210) (lf 141300197630113) (lf 141300197630113)) (node (lf 7584194667) (lf 137999447605280) (lf 7584194667) (lf 7584194667)) (lf 12214255627)) (node (node (lf 85837127663781805736230924) (lf 15435874362) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 127556839309448) (lf 954873078205808712) (lf 127556839309448) (lf 127556839309448)) (node (lf 16577650871) (lf 720650712538939400) (lf 16577650871) (lf 16577650871)) (lf 85767946993688)) (node (node (lf 10847144912193109417990) (lf 15435956326) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 6510272585) (lf 9150593983432754987092) (lf 6510272585) (lf 6510272585)) (node (lf 3277079) (lf 101165136986134) (lf 3277079) (lf 3277079)) (lf 918844280247222296))) (node (node (node (lf 13221568645) (lf 7822239228152575868956) (lf 13221568645) (lf 13221568645)) (node (lf 12953526455) (lf 864791191127326774) (lf 12953526455) (lf 12953526455)) (node (lf 125909316706469) (lf 137998105133068) (lf 125909316706469) (lf 125909316706469)) (lf 3457387)) (node (node (lf 117108525670547) (lf 1116978477548650524) (lf 117108525670547) (lf 117108525670547)) (node (lf 55531042054213) (lf 123151745499194) (lf 55531042054213) (lf 55531042054213)) (node (lf 7584211047) (lf 138000118399018) (lf 7584211047) (lf 7584211047)) (lf 94565516541963)) (node (node (lf 4228112411) (lf 116561655005256) (lf 4228112411) (lf 4228112411)) (node (lf 100344827939109294114947140) (lf 1026930673317609544) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 761917) (lf 855758702299824136) (lf 761917) (lf 761917)) (lf 15033171992)) (node (node (lf 1417261) (lf 94565114003500) (lf 1417261) (lf 1417261)) (node (lf 52233044189259) (lf 8486511197877514797142) (lf 52233044189259) (lf 52233044189259)) (node (lf 3260711) (lf 882806692772347936) (lf 3260711) (lf 3260711)) (lf 112157702848536))) (node (node (node (lf 13422895236) (lf 85769020981276) (lf 13422895236) (lf 13422895236)) (node (lf 11584834533905444192282) (lf 954863182601158710) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 128108608643239) (lf 1130491477466808342) (lf 128108608643239) (lf 128108608643239)) (lf 3187075)) (node (node (lf 117659959222418) (lf 105564659515436) (lf 117659959222418) (lf 117659959222418)) (node (lf 117111747289221) (lf 8412616123096857378880) (lf 117111747289221) (lf 117111747289221)) (node (lf 974931) (lf 138004280049768) (lf 974931) (lf 974931)) (lf 1008911876090232843)) (node (node (lf 87046201075363972919787536) (lf 13691125836) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 12396716473473078722576) (lf 963882477557563468) (lf 12396716473473078722576) (lf 12396716473473078722576)) (node (lf 17249018049) (lf 101164465602572) (lf 17249018049) (lf 17249018049)) (lf 1035922479140667416)) (node (node (lf 792728653582860428) (lf 8265060173910305767468) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 6510321741) (lf 1117018059967332442) (lf 6510321741) (lf 6510321741)) (node (lf 3473723) (lf 855774095462613028) (lf 3473723) (lf 3473723)) (lf 123151745499160))) (node (node (node (lf 112160656171140) (lf 7896107269240841109532) (lf 112160656171140) (lf 112160656171140)) (node (lf 1573055) (lf 8412724203990356328502) (lf 1573055) (lf 1573055)) (node (lf 136904835916005) (lf 138001058578458) (lf 136904835916005) (lf 136904835916005)) (lf 196619)) (node (node (lf 85232590831888008332066826) (lf 117659958689846) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 126458200129730) (lf 963875880890449984) (lf 126458200129730) (lf 126458200129730)) (node (lf 2023543) (lf 16845226064) (lf 2023543) (lf 2023543)) (lf 7114276875)) (node (node (lf 11476983971) (lf 15033172058) (lf 11476983971) (lf 11476983971)) (node (lf 117112149942421) (lf 9150621000632472748108) (lf 117112149942421) (lf 117112149942421)) (node (lf 3326217) (lf 855765300443332628) (lf 3326217) (lf 3326217)) (lf 105557411708952)) (node (node (lf 62126769446959) (lf 963864885371519020) (lf 62126769446959) (lf 62126769446959)) (node (lf 1843297) (lf 1117019159479058534) (lf 1843297) (lf 1843297)) (node (lf 3342667) (lf 101166881570864) (lf 3342667) (lf 3342667)) (lf 136347495825432)))) (node (node (node (node (lf 1597587) (lf 7822194192156302082076) (lf 1597587) (lf 1597587)) (node (lf 34638307680295) (lf 100061598400566) (lf 34638307680295) (lf 34638307680295)) (node (lf 15369789635) (lf 1130531058946473992) (lf 15369789635) (lf 15369789635)) (node (lf 3375461) (lf 882809986878046270) (lf 3375461) (lf 3375461))) (node (node (lf 10134659219) (lf 954848890426392604) (lf 10134659219) (lf 10134659219)) (node (lf 1153027619828400288) (lf 109958276907066) (lf 1153027619828400288) (lf 1153027619828400288)) (node (lf 7584194661) (lf 137999716040740) (lf 7584194661) (lf 7584194661)) (lf 737291)) (node (node (lf 88521223348365) (lf 109964048269376) (lf 88521223348365) (lf 88521223348365)) (node (lf 12175256454401242972170) (lf 9150539933640156676168) (lf 12175256454401242972170) (lf 12175256454401242972170)) (node (lf 141303956300009) (lf 7231871349203642138632) (lf 141303956300009) (lf 141303956300009)) (lf 85769020735512)) (node (node (lf 15436406946) (lf 16643981424) (lf 15436406946) (lf 15436406946)) (node (lf 5839069209) (lf 9150611997831264501844) (lf 5839069209) (lf 5839069209)) (node (lf 3293467) (lf 1044917584304865302) (lf 3293467) (lf 3293467)) (lf 1008916274136809496))) (node (node (node (lf 11074183301) (lf 8412535038512355262492) (lf 11074183301) (lf 11074183301)) (node (lf 136352328261814) (lf 7896107283534492270646) (lf 136352328261814) (lf 136352328261814)) (node (lf 1062977070778040516) (lf 137998105427980) (lf 1062977070778040516) (lf 1062977070778040516)) (lf 3375473)) (node (node (lf 14295474325) (lf 1008892085954936860) (lf 14295474325) (lf 14295474325)) (node (lf 112713432342723) (lf 123152416636986) (lf 112713432342723) (lf 112713432342723)) (node (lf 62129856946225) (lf 101166881873968) (lf 62129856946225) (lf 62129856946225)) (lf 1008906378532012043)) (node (node (lf 6375858207) (lf 125357748158536) (lf 6375858207) (lf 6375858207)) (node (lf 121509793800333) (lf 9150620998433449492552) (lf 121509793800333) (lf 121509793800333)) (node (lf 2056413) (lf 1044909887320621064) (lf 2056413) (lf 2056413)) (lf 917528)) (node (node (lf 33538124898341) (lf 7896071249239915102252) (lf 33538124898341) (lf 33538124898341)) (node (lf 50033349713947) (lf 1026938369899003990) (lf 50033349713947) (lf 50033349713947)) (node (lf 3260715) (lf 101165808074784) (lf 3260715) (lf 3260715)) (lf 1008922871206674456))) (node (node (node (lf 106507) (lf 7527136358968959959068) (lf 106507) (lf 106507)) (node (lf 4362575917) (lf 954863184077553718) (lf 4362575917) (lf 4362575917)) (node (lf 1108013067185963174) (lf 1130500273559961622) (lf 1108013067185963174) (lf 1108013067185963174)) (lf 3416479)) (node (node (lf 18143619768329) (lf 117659287601196) (lf 18143619768329) (lf 18143619768329)) (node (lf 7822338331541218279556) (lf 8265060184905422045248) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 679987) (lf 138001460576318) (lf 679987) (lf 679987)) (lf 112156226453515)) (node (node (lf 123158188531868) (lf 123159530176596) (lf 123158188531868) (lf 123158188531868)) (node (lf 6107619411) (lf 112157300310092) (lf 6107619411) (lf 6107619411)) (node (lf 3195139) (lf 76973196689420) (lf 3195139) (lf 3195139)) (lf 100059450884120)) (node (node (lf 1062946280693858444) (lf 9150503889449974857772) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 6241755165) (lf 136347495776346) (lf 6241755165) (lf 6241755165)) (node (lf 3350935) (lf 882806693175001126) (lf 3350935) (lf 3350935)) (lf 7516930072))) (node (node (node (lf 253969) (lf 900805694495195164) (lf 253969) (lf 253969)) (node (lf 35738356260913) (lf 1026920777712959542) (lf 35738356260913) (lf 35738356260913)) (node (lf 136355080093924) (lf 137999044821018) (lf 136355080093924) (lf 136355080093924)) (lf 7113736199)) (node (node (lf 1278107) (lf 126456051843126) (lf 1278107) (lf 1278107)) (node (lf 44535120437257) (lf 8412724209487914467392) (lf 44535120437257) (lf 44535120437257)) (node (lf 8121147447) (lf 5534689829625983565832) (lf 8121147447) (lf 8121147447)) (lf 125351439925259)) (node (node (lf 1351717) (lf 917594) (lf 1351717) (lf 1351717)) (node (lf 117112082825364) (lf 963886874530332756) (lf 117112082825364) (lf 117112082825364)) (node (lf 3293453) (lf 7010456384819777716246) (lf 3293453) (lf 3293453)) (lf 123151745237016)) (node (node (lf 11216124826914795126800) (lf 1026915279752085548) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 6510338129) (lf 138001460928574) (lf 6510338129) (lf 6510338129)) (node (lf 3178833) (lf 8560145030894435418160) (lf 3178833) (lf 3178833)) (lf 105563585773596))))))
set_option maxRecDepth 524288 in
private def p25403 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1fe2786c5af0ae319242b84f0180923c02642cc851e1708a413d4f07891232a2642c00918b6011c75081e71e0e32840d881b51dfe06dc00e8c85020602440978c7100c23c3475a4f078012316c78380471d42079c0318edb190a024409780830b0215742e38f0b043a09d413e82031e1b130c6554f0b808e018c09780830b0a15842ca80c901be03646078ecd188d3c1e04b809d1e0d3c2633585d08983130c2608cf49e0f040c6384f05812202346054f03825e04d46364c2b837230aa02bc03300ad3c06013804c9dff138c76d823304f53ad675a81fe9c9b138429c8e4d0c8d3bf62a986698a7239343344efb90de187a767c42f09c23b3c30f4ef9807601d277bc063009205ac75381ab0b6716cc32c85bc9dcf3b9c2da4e7799523064753808d1ced2b262c086570af1232e5ed8ac901e2232a778c53f006200cc0944ea782d60652644c11f02b530ce081801d03691fce76a8c8884031fcc25d87f48013002477081b11d4e32cc753853b04020a7c13b42019de23a840048ea704ee09ec115820118653bd64cd81a712353bce0268003019108066308ef3026a011c04381bd04fa07b403180830b0215742e382010986334a779cc7701fe046410a4ef19d4e3302766c03300a93a9e113827a80133a9c0b88ecd00113bbe32485949ddb12d439f4ee98b2a3b9e324858480133a9c01d81771d4214ec13b827b04fa0a7c1158ed51dce06dc0048ee918fe04f462a4ee9826a04e4634400999823bac00480551dd116ee244897c8013079c0fe8eb70b8e0024023855d18ba16ec0d5848918c93bae030806318e53ba604a808d18353b9e10a8ee5823e3ac22c8c6570b213b36113819c8b3b18f42ce4ea784f6089c1094ea18a7a3a9c7508ebf1d9a07640bbc17703693b8e1448ec9844e09d275fcea1193e32bc0b380491d4e06dc764807f01023afc64b828f199a09ec13b8ed7843a09f473a4ec99d42327c657816700923b8c7538ed7199a073c65e806303d23b2413d821d0ac6064a764cee31dae33341478c9701163b2276bcea1193e32bc0b38ea7036e14f40fa81d9036a00740818c8100c23b440488c971db63362768c1e30092020c75b858504fa158413a85b51d8708740c94ea19dc63a9c0ea8ccd03a632f40f08063036e3b4408280ff19023a8413d8277045609f46358ee5008e04d4610808d1d6d3a86768810519b23a8464b828b02b53a867718ea703aa33347728c2103a632f4657804903c2018c0db8ebf1d4209d413e8ec29da309dc76b8ed09dab046c07f4ea19dc63a9c0ea8ccd03a632f40b581e1043a3b547504ee59dc600ec02a4e7583fa39d40c94ed782823b8c75381d5199a074c65e803b0a7609dc14f8ed700aa3082766cecd04ed3b8e13b8ea71d9a3b8629e81db1dbf077c0b981b4851f0a3c13b4ea79d4e336276ec5ab02a93b6e14582769daf0784031827b04ee08a4113827d18d632bc06f8ed69db3027c0674ed781223afc02481531d6616aa76ac049032616c42ae856d011a3afc76a80df0006013276ac04901be03240c985970b6f18f42db4ed3819201342c886570ad93a9e753823704ed3a9e75381b1197a14fc13a827d05160a2464b8ccd1d7e02440dc81bd193e30fc108803b00ea314c02a8105024a308408180e5004e025c0a980af0b5b16b432c858c9da3325c1458cd89d9f19ac3234ecd85123362765c3bd19e13b266108ec780620152762c65f0c653b0e75c8cf69d8308a406745638b72020c2b185889d7f04b40978c811d7631aa75ec16b03253a867508c6a9d7702940814eb9812a3ade0fe8eb58b8e3ace2ae858101053ac601c80749d4f3a9c13d4eaf82e20672756c171033d190e26485678ace190a755c03700b13a9e7508ea69d5314fc27582cf06f53a9e27584e318d60e3446f838719f52a4e27c8a929d4b13ac271838d05ed3a8e29f853b08113a861148cd89d3f0b2c2e7c3e706f515a62b485ce9d3b05e4277461b88f6149a2f0c5e10505044607881108ad7192c2b5866909f2154a203c539080e186c32e4e9b8a2208e4295423b8a22155c11d852a9d3339a40114e978bc215ac3348e949d230d847484e958a0a154a749c36107d23a4605f837c9d1f17842e4c66b0b91186e32f861a9d1b031c11246098ca21822306c60d0cd61682745c03f031d3a26309861d0bb13a1e335860c8acb15942e6822483f7007400f8426829f07ec0a782869d0b0f9c25582d506853a0e2aa85269d03153c26386690cd618fa73fc43f0a8a0dea73ec017003e0b7a73dc45509dd39e62aa852e9cef07fc73ac5b10cae171a739c63d0b2d39c622a845909dd39be24f8e6d89e610cc735c5390c4619443304e6982ea13ba1b5c0a306d5399e1f183449ccb1394276838c9cc7155c2974e618a1a14b272fc09f018539761f18348862b0c5402c4e5b8522082a72cc53b0a7e104a72bcc19077a307272ace510425394e29c82810cba197c2f14e51831a06140114e4f87d6151a726c66b0cb5392e278851d085e392632686218cbe1882723c4eb1c8b12bc721c3e30a8d39061e8831b078d38fe1e683c2952714742a8864b10df19ac334485990de0964130885890df21bc12e8a929c7b0d8c1b280229c7338e471dc49d133538e60c488ea9c6f128c0fc84ca9c6b083c1338259049d0cde25083d7066d38ce1a6835116d5) (q (ReplayFast.packedGroup 6 0x7bc6514015991e0054045808d192a332c72d8cd4802b323c67d8ced002a338c0778cbb0912087c6568f4f0011087e6478cfb01de32ec03080ed038e332c7828c851231071e7b5827681df01840228177036232b40da827b04ee06dc0f88165043a09f40c985b90b62186432b85890b8e020c0fe812d19960a3c64a4015991e33ec0308045026e07cc04185830cb2166c2de85f5002a05dc65d848904963d4c0d7800f01e900566478cfb00c204dc02281f30106160c32c85bd195a005465d8489049605ac0d74015991e32b467d8061026e01140f9808307760efc00a8ccb01de130c67940ef83e6020c2c286490b6a160432b85c71802080c75a827f036e06cc0b28173032a064c64e844f089a087c0e38e4c802b160c32c855f0b02195c2bc8c8f00c2011479d81b1036a30f40db8165004a3db4035831901de0052673cea119cd3db6012806e991f0ef46788f6d196e07b409c8061008a3dbc041808b011a323c663828f1ee93dbe1de8cf11eda32dc0f68139008a161432485950b6a3dbc66f827b043a3dc46548f7300113db61de8f6d011a02146638f3b186d3dd62a68cde9ee708ac1478f5b1e92323a7b8c0451d793dbe2a68cf09edb0ef4678813900c201140bb81b5195200740b281f10106161432485b503260874067827b1eb6088466f4f6b851233527b2c04502ee06d4656817303de3d9464e4f69811a02146184f67837239627b2c083005216142b880509ec73d746784f6198d6339c04e824b01f539de2a68e769ebf3d2c65a458b8b16020a7aec54d19d93d4e1e9824b09120ef41df831d035a06bc1908c010a96098c7a94f5b98d20ef46324ecb9d9633ea7aaced31ea93d6667183bd19bd3d5e25a8abc9eab32d40f68ce69e973d2c65e4f5382de05b42548e4c9ea30a6c67a8c80864b12241924ed383d63b4a0cec21d03393d3e7718cd4863b07ac1258011002603ec18e81ae9e9b15346654f4b8a9a32ea620c0df18813d2606f8f2e9e8f3d1c0f881f3194d3d1e65781ef19cd158e2448aba832b158c0ca45b78b6e3af27a2c26911dd28761358a1c9e8309ac7a04a8b945e09bc5454f438116014e02280529de732f40e68c9e9cef12246764c2d804a009c6168e77188d3b4e0f98cbc8b33100c1ab4575808a15d430c85b90326003c0028ed28aeb01142ba85991de53b9e77381969e8309a450f45dd8c7a177279fc09f042906a62c481a90b8318642e04f3d9e7a32020e6c17303993cf61258cbc8bdf19242f74f3b839e06c279ccac901053cde32c858301053cd601380450116041c02780af8ade02ba0e6c1cd03653cce7868152989b036c6264f318ae215ea797c09d01913cb612581a89e57018c0d44c4589e23112794c25904d20a02793c53d1df306d40ee4eef8cda174e32f85d298830114045812f02a6032477785ae8b1b03fc29f8103014204ac0338ebb0b1a31040728c568aff170430c857e83ab075477c4f25851e31d2791c64f0bc93c760bf82189e37147429c864d0cbe197276dcedb18ae03ac6034edb81c603846054c4589f21472307c66d0bc3197c30745d19846174433585e085373b6c48c829b125e09a413b8c7885370a6c6228edb18f20a2c63b4edb9db6040c00b80a10e7a015407180dd1809311676d80c51232138c132826f12023114118464f8ca2193a76dcedb1e413c662c480829db70a6c48c8c451db6318e63c8ebb18c53116134826f1e3224ba621c28f1dc10a6e48c853b18860994134826f125e240411b829a9887310c6368ebb1856040c62b8c45002e1cf402a80db1815310e621873c98ab02ac10a4c439e3a3c6c79080e718aa3aec11480cf013e310a62acc5518563102790cc611e3f3aec63b4f1d81c21cf2303c65f0c0d3c6e63c8c8d1d76318c39e80df01b2305c7668c4e9e3308dc4804f178a9a31fa789c28918ed3c460ac829c9e17140c1f785529e0711947254ed19dca0a7a73bc0a1023a0402611c20f04de09422c6c0df01b6311476a8c228adf163432c856e9cb33a8447484b511d5395e615821499eb31cc2448c7a99df395c6044c8581e60fcc63f4c8383c2078c6504c2b8142040a614cc8f025e3192465cf0318aa04b462b4561990e04b40978c731d7631722aec4b51ced112e0fa8ea1190a01240f38c29012215846778065010616042ae85ff089513066418c2b185d112e02a8141190a0024750853f002e00c401981030256396402e84e909c60c4c22f84c118fa33d422588ca9cb3024475084c300ba0be4202835699df15846148ea1190a0024675805d028213a4271831308be33bc72c844b080a26122b0cea1190a3c2c614856101223b4460880631e093b460d881b5036e00740b281031da201846044561812215840da801d02063c54030867701be31522b0c56100c619dc06f8c5c8ac3024402481e7010616042c2855d0ac215b42da8f0518ba037c026873d000a12ec0ca4f058092079c04185850ac216d42c0855d0b8e3c42614cc851d4230a476d8f05191e01240f38065010616042c2855d0ac2171c2da8f13190e3c560d881b5036e05947684f138092079c788cebd1d4e087425b827504fa080a787cc5d1892304464cc0db0191320e0e281bd193130a6614828b02b601547788017020530a602a853f002e00c401a803302063b84614812719063114636810b038a) (ReplayFast.packedGroup 6 0x3aec1df8f470052157475d84e3046a0a940d880650206028404b832d1d76011404185810b0a195c324856d0b2a0c7410f8167185a316c623819781b601320b3c065008a020c2c286490b6a160432b85c70af206dc003829b03fe3adc2598f41032a065c18d800502ce08840378c5903a6309210fc04518be312c10f8ca2854b040c05080971d760a94192455d800e32040038f16849b0934635454b998e32c42448ccc8a93235c13488d4877f32a46328c510442036c2ba432d811602343f98f68835f040c0508ebb189231740d78ca086570c6c49d41af81b63c02014c007053600a467381af0912337a0d7c029035d0c960228c6b197a32bc09d8221063a16dc2cb42a58206028404b8ebb000e0a6c0228065091232846248c5d01b6088406485970c7a161c041808b010a321c76a8c2e8273001c7a84029800e0a6c01482a502ee33dc09c8cb8864331746208c86854b001c01480151e8e31f475d8103003a025c05081b503fa0a92014c007002a0c840bb8ed300523aec081801d0142067c0bb8ed3000e0054047829b008a116c7a580630106160432b856d1cee023c0228c6b18a633f401380db0616013a190c007002a3d1c04780291d76040c00e8097014206d4152c007053601141528063010616143248595063a12246548c65043e314218ec04518d6314c10f8cae854b0114025819319423174032822101063ba47874029811e001c14d8045190233d463d81cd1e7606c40328c6f184e06dc0418029065e2b2403742a3827631ac632824d8912317210fc2211931080e0f78ca083fb001c0458085011e324c61c8ed518f906be0038c79186632d20c9c00718f630cc65b4015827604fc6348ebb18fd001e003808d011e332400a80070116087a00ac015000e0234042808f1992338467b81af04962aec09cc48919d503ee0de89ae81ef3d045454007800e00540c980f71d42002415180fb008a012c488897d0976069c244855c81f703dc0c9813904f6087413b827d008a32e40bb81b1036a32ac0db816503c639d207bc139049a04e40e3819300c201147a380830b02160c2c286570cb219242e3859b0b6a03dc67080151e8e092c55d80fb1e0e32ba07dc1c700c2005412580fb012e011475e8ea7043a07f40678f6081ef04e4670855f0272071c03080451e8e064c00a80f683fb12ec25b8203157503de65c8cf701ee112425b82a481ef020c2c086570b8e03dc0ca821d02ca3d040d981b703f9064e09c8007199104e600380150326002475f8139098625fa09cc0070326002475f82a300c20114651831d010604e4665431d808a161432485b5063a32c40da827b02ca3b0a18eccc7002a16ea101c2690405064e1958015032605dc7aa8321026e0c72190cce7196a130c192431d80c2011404185830cb217d42de859b0b02195c2b681770639064e0e3801506563d1c03080450326339c66f84c317ba3ad424481b7036232d20c9c321036a06c40b281b70abe018402280830b0a19242da80151d6e064c10e8f408643018402280830b0619642fa85bd0b36160432b856d063b005407682470a9a33c465e8f3d063a0c8455e834d063d0cae0038cc5199a001c7a6432599be12245ee4321802a018402280fb00060142152cbdd09762f6a151cf4706423afa07ccc8303d2328a003c00701f204dc1df828f038d03e607c800702ee0a8c147827b043a08ac0308045197233dc0f680830b0a19242ca804519263d2463342a381f2001c126c177002a07c667b81f119c1091e65d8cfb0496158c67640f9800e05dc07c8265051e09ec77183bf043a08ac7508061008a32cc0f680830b0a19242ca8c611e5e037c64540f9838e001c0bb8f55002a018402280830b0619642fa80f917fe32d46738cdf19c612241928abb06460a8c152824d048e1524195832d1c9903e600381771eaa01840228083002a03e40f8c54d1976092c7ab8aba838f04dc09c8ce2802713c454940078026001c13b828919a5004e003828f0026001c75082770512329410f827b043a0a3c29f853b081e07c40e3421f84ee0a241478c8a83e3018402281f1002a100c5e684bb01ef3b9c0414013827204b464a4007800e33840038cf30a9a33da008c6590be9001e00a8061008a087c6718bff0272337c7a38ce7010616042c186570cb215e42cd85bd0bea0c94003801100260a8c15280fb01ee09742a58cb5049a12240d583230a9212a41958e4c8a973cec0d88c35036e0cbc0374325864a0c7c65a832f1e7630d210fc04500c204dc7a380830612152a07cc5830cb216f42cd813700c233c410f831d01f1157e656854d195d152e2c186590bea152c2af80f98b0619642fa859b026e00540308cf1043e0c7c125832706520cbc07c8ce9187e04142c4c03d00ed157e09b801500c215347b28ced064a32ea2a5c5810cae15b4022854a81e703cc48d454b800e01421dfc0ed025a232c646822b04f50eee4cb84bb13350c860f381f1194506be61c8f3b197105be2cd85bd0bea05ba0d6c2ff06a5055e786815682df092c0f5813700c20efc1dd831d09120c840d781ad064e12a4007816902de05b40db854b01ea041413180691c9a2fec5fe844f807601ea226c6330cbe0c66336854e843f161432485b5197a05dc65782651e8e01147798167036a064c00e821d0442033c63540ef83ca))) (q (q (ReplayFast.packedGroup 6 0x17c037419980c606aa035c05f00d5032e0248198808f011c065431f80ca0c7a191c065064501b602f806c866f0d3c19b437389ea0dca28ec4f10a3910ce2798432885b13cc216442f89e610ba2cdc6510c59165e32885cc8b2b1944311432d8cbe0cb22c7c65f0b85163632f85a28b0f195c2f945858bda17aa2c1c5ed0bb516062f685a88af3187430945758c3a182a2b1c61d0bf9158630e85a68abf191431b455d8c8a18ba2a5c6450bf515263228624854b19ac15245398cd618c2270c66b0c5113062ef8602880718f430b43bf8cce14e21aac6650a710cb632e8538864b196c29c43218cc614e218ec6610a710a9632384e0809b022c022804c8547143c295424d806a0162123c007184108ae0038c1a843f001c6094203800e30420ffc007181d07f60038c0c83e3001c60541ed800e301a0e6c0071809071e0038c02835f001c60441a9800e305a0cec007183d065e0758154809b3ccc02641938c8a17120b7c07700ea057407d815a82a71564721413d895e076209cc50f0a4d03ee2ac8e4481ef12bc1a140af8bbe17da018c09700120a2413b40098012040c00e81b50012040c00b80ed00620a6a04bc007182900c602a8007183230442448c20802b00740814009801205dc7a88097001200546628007182e05dc65a8cdf0a7e14f401680551936076401980311de200dc0dc8c4f186a02bc66d4097812e03be016805500660862057c34702160cc440e408182e2063a00ac007182e00b40bb853d040e3b1c0ee4009810231ec032800918f231c4077801518ea001c604853d005a02bc6378c7303b2036e0dc8548802b31e400a8c750092001c604827d005a31bc07d8ec7184d0206004808119be338c1de8007182e00b40578cc5193614f465a81d903722382040c0811ec502be01680af00a90206004808101ee036a07dc1c5010e3ada057c01900623c9c0d9408181ee002405780811ebd02be00380af182503de763809681b714f476f81b0810711ac740408184960024077813700c214f40ed80db010206f404389af0d560ef4656808302d606a206dc00719de03ec60140c98b0e020a057cec70a7e14f40ed8345015e092c04080c9199233cc0de83bd135d020629e81db186230f41de8081135d032619789a9154a06f41de8cca815f14f40ed8cb1185e32ec65c83bd065e2754040c4c1005b00d402a40098012001c0408c08801300240038081182d00260308009036206dc79d81cd026e0204003802d183102060048081036900b60038c0f009200b204bc0071842153460e408180320152016c007181e306c6068c0303de00b419780891e7201ba004c009038e3d42004ceeb000e00247a88f5f0102305c6688097052203240ad40819ec6138c11a808109c608d404b80af048e03dc2a6829119b102be1de8f5b044232b2040c24b143e288c1de848919f501fe1888058801314fc29d8f5f1ea20204004807f08120582004cf5f1ea200240578cdf1eb2339c2448ce3191a14fc29d840f19c2100c5e640af9ea23bac0578f5d049612243648abb077a05bc64a86590b06020c0498cf2815f3b2c67d853f0a7602ba03fc4e300fd03267788054815f103c0578cf6812f025c29d853f081e00240648ce3195a33ec64a8cf3048e01240498f3702dd03261de81f1015e3234673840309122f32057c24b0a9a2adc2018c96812f3d8c66f4081800e305c60c8c21049612246778aba80ff0a44117804b819e00a600b8054801300240f581e9194d00261018cb4800f00a4003827b044e395c014813d000f0204081801d036a020475d804b0052001c14d8ea10a96032476a8ee11cb2002424481bd186d0026081809701fe04146158ebb001201fc62481af18ba009c06d80ae81f318f42c740c98012001c14d8561091230a2040c04b001201fc0408029000e01146388c75027206c40da81b704ee09ec0b28ed6801307f401480f904f608ac0bb80c9001204e4081809701fe0414014827b043a09dc13e828f064207b475040c981f201140a981031856025c064808300c601940c940c9805209ec113821d008a16143248595032e31340644197805209ec11380071e41054e01480f9027b09ec113800718ed03e601484e301f204f475d832d04ee09ec1448232827b02340458029000e3c9463640f98052138c09e827704f609f410e81531d7603fc0818eff0466041400e8097051206d407c832082a700a413b800718e2078c7898c74827b04f40818097003a03fc0828ebb0052011413b827b1dfe06d413e821d0b1a0c8403180830b02161432b86490b5616540a980c918ad04f6025800718ea31c40038c7b00ca00a478a8138809700a400384e304ee09ec1448f1f046500a60258cdf000e012c14d8029194e05dc65a848919cd00a6003804b18c600a409e8ce2805300a40258cc5000e318c63c81030142313c06d832d1e0215b432b858103c60194022808282cf130c1aa404b800e0a6c0b3817702723aec151816702ee04e408180a1012e0074014832d1d763b4c022804b18ca314465b80db00c6020c02285850c9216540ce80c88097059c0bb81390206028404b801d00520cb475d8ed3008a01940418007053605dc1268045009616143248595032e12240ce8f0e832f160432b856d008a314c013819682cf001c00a80291e8e157408180a1065a) (ReplayFast.packedGroup 6 0x19346224ceb893e0efa674c41919c1339e545842e99c7125c5f84ce189f2392a66fc1490f1d336e317848e999313cc6644b3d88e22cf266ac3a3074a0e3c5944cd387460e3c3cd4cd187321eea666c4b51525332e24b84991739332624c84190cbd321e5fc849f17dd000e0f280028a970f7c2a545ed811e17b2270c46309c131c62328c7098d3140464341978116065a0d5c4990355044612e8110889b12d42264b3d893231a2339c4970ce519462328b3c8bd702242f543c986be0f22305c3cd0ca11666044860a81cb024c2cc409b81ca026a631c49718c530862318c20998f09ac74a40a5814a033a63dc06100ca31ea662c555054532f6170837a9977136c1e34cb980c201941ac83c70de12186327851c881f056420741a182e20682065c16b0195212e425825904ba218265bc25904ba218a659c3cf196506ae15c81aa96e32dc465b84a1093e2dba65bcb7117da12945bc4b71892e126c24c8b70996b27ac2518ba499670f741ed88888e271c4c38783a90e4532c61f0837c995f1ef41e98712994f11c46534cad8a2e145417b4beb88e211ac23a8bea9957251c2348940995324fc653c4751325307e15c82b712692cfe231847108de2cfa59acb3b183e2cd2651c0331cbd32860b9818e82230f4c088431f884a008a150c2a106520c7a270c417184212dc2704c9d807a01d264dc39507360e845cb4c9982ba18940ad4c97894a10b2638c4fb082e31c428e4c95894a392a614c3e70701170679585c11851324e2558e4e991f07e412f8286991b069c71a4c87896e1142642c4b704d6309a2b5c56b1889320e7b382029903106424c842e98ff10742204c7d890e121420e844498f30f9c32e4c77886e13ba3f9c36107ce1fca63ac4f90a9d168e25685468b3f342406e8d028b3b0384685457f84d63a542bec2810497161433a40f58312084a035c4ad088d003e276817c800b38f41bf4003849606f400280f50006003c2bf40058b3e16742e0857d0b460014035457f83c215fa065c1e9019531ce2af861098e31934310842c8c1b18340894c6f86c231b628b84ee98d70d8c1704c69856e319620c842c881f0f94207444d892e0fb463284db09ae11342454c6587da125c3398c648a97098c2a54c5d883a31722a5c4a900d20cf6190854b0679319e05c821898cb0f341f683c098c712cc20d848a83b712bc03981da85870b0c169802298c309ac60c4c5f853207d426444899bb637842448de898bb11e421f4c5b869a131a026c12d00993166103829e98af21bc2a84c5381560dca628c3eb0689313e1df8583184531361f0865c952713c41378a92989710642174c498636122a285c50b1d19311e2cb8c41818a089261fc3210ace131a61ec55f0bad190e321832098730c842a4842c986f157c24646458c8a1232617c6690aa1043612d8c2e821304340848d690216352a2b2c5650cdd04360868da08bbb03c42ee8250821b359c0868d448213041c0848d40986b0c14215893e986325844a482b5126d30be24e81a7064a3c241274c2d82f613ba614c06303c23c62613c5010aa1309600f8c091c7a030a59ec47308de2cf2610c49f1801307e234846d08ca2ce260ec46f0866306e724851c9833097c1414c1787ca3a420d5c4190355305602185f49827097c0fc8e52982313242b38652981f00b410c4c0d8c1e0f0a2bfc1bd00d615fc795456f86060dc4027856f0161302e02180229813108c603c51509dd301622284ab095a01ea06bc0a501ad19ce2bc86730c22157c25a848b09aa153a601c3eb00e604aa425c84b04c22a1a600c417085d138622984e10c3d14c629a8531082e3b3a5ffc3e106f52ff605080fc97f712d42a84ac985960e0a55bc37b09da10fa4d4c25913512a2e2ca863485cf196419d42dd85ba006c1734a238642159c2654a1f8a4e139422049af8aaa151a314c4990c510f261f883c8891f125c24749a984d2094a465c18904311fce16a83808d93145c118466b859e199e1b0837e8ccb0b3c1c146638ab21022330c26b0449197e190855f092119761b0837c8cb70b54222448f896a123a32cc5390bf1195e1678e7e8ca30fb41e24649869e0ce625083388c8f108420f80228c5b0f6431646458a720c92311c3cf0c4518f679182828c6f05fc319c0bf043107260fc81c88c633c242d0462980ca018c314462f8c9e18d2316c06100be09840a681128c53106424846258ab2151a12bc20f04de095a311c35d078d18761f2812a8823029407e440b895e0d1a18ac4110a86102a01bc03706291866050811901f901be044802f066a01ba30bc42709dd0abe1f48546855b0abc15684ee8c270d841bd460b804a0bfc19a8603809e01b6798806c8bfb0f9c2a345fb86c23a7a2fbc09f01ad17d615482e2809b0094084804c8be70f6c1df45ed861210140298f0d02a917ae19a806c8bbf0f9c1be45dd9e120c922edc2a705bd173601082e08b8f39a40c745c59d663b722e1c585077d16fe24f832c8b7b17fc1a945bb9cd606aa2dcc57100a516de15382e08b6b0a9c17145b1877e16ae2c2828285530aac15484ee8b53169c068416f8072047c0b745a78a2e08ba138c5bf0bba09c20cac0490329168e0318f2c835b023c0d6409b81363cd2218c1e91ded001e0038cee80a30114028404f808a013a0d5c4f3086103d603080f480df)) (q (ReplayFast.packedGroup 6 0x2e9c3fb8395178d2be657c83950f293ff62aa8e9a8e933ff41d483ad0e913ff64e583b50e991eee1d483b50f7527864f08393075a1d3a4f0c9e107421d327fdcb8507421f127fcc86f0cbd3fde1ae83cf1ef93fd6289845e9fe72e1c3e3839f163d3fc63d383910fa927ee4f789fb072a1d727f7c3e505963fb42a083429fdb0f942044feb854e0bda7f4c41909153f9e2338bf69fcb11cc23789449fc702fc7da4fe186b625aa7efc2b118e112c62ac84b09caf188472b440f8ab2103a7eec50504d63f72258c4b10a8d3df67be83249fbb12d40fc857c9fb7140c2828a6e9fb3092c2a84fd78a6e09ac2d5865e8c3714342aa861a9fab1554209466984d619a46784bb588c612cc0dd4b319faa2ed42fd8b309fab0e843f14e4187d20df2639cc731c813f4e20d848c9fa30f445b34fcf89da117a7e6c51309de0c7e211831e9f973cd40114fc987e227ca7a6c2b11e993f1e02182e11f8b00840c74fc388de33cc7a945c1896a17027e0c3d512b93efe1cc83b30e653ef61cc83b30f913eee02185c69f730ecc3984ecf86ce108c78b4c4b874e1d722e0c46f037506fe0bf84ce8377129c27981bb065a0c9476786410a7213240dc8fa2837706ec32086211d8a312c0df8fa283c307842e04eb5812a130c0f38eb49f6f0eb41c987ca9f6b08fc10a44cf847e084a0d5c4cf0355315e62b863e9def08e4673440384d60a021fac26b096a3bda064c0c908060fd27d9c2391f6311ec7304c0d8a060d7c1f88c0d0aa53ebe1f88cc69f5b16546104f7b9ef6257a7d5c557047a0a8a7d4cb5507361ec2673c0bf0429170e12f85c318c128360bf82128377106426481bb0386339c7d14a0b9416125c24e849914193e9e1f683ef17613e961f683ef0f9133ee67d8fa3883212327d0ce6b18c93e7e11c8212986f031c6c643218642106461b4ac987d602fc5644f9d98e6122a775c2a905c13ba67748eea9f3713cc7674f99899e10ca7bccf79162a0e6c3cc4f7b9ef62c8c1ca879e9f2f0ec458f4f958ace179a7c9c3671ca13e4605380d29f1f07e44914f8d875a1cda7c5c3a512c93e260fc89269f0f143c7c2c2390a593d261b384ee996b3d2465a4f83896a3d2a7a4c3a5075e24da65accb512bd21867a488609f030ac41a1464383f2190a7bfc23904293df674383c29ef70e441d587ca9ef30e5c1d887ba9eef02ec0c682189eeb155c11e852e807b00f40944f73896a197a7b8c1f909913dbe16984429edb238c0fc892886330cb418c4f6b896a07e47a54f67883a110a5adcb5b1ecd3da600c802105bd3d9e7b383d7079a2d1a7b3cb4907a22e22503c41d180d275e503849b093a275a503cb670952281a6a5cd4b19a932d61d483ad0f3d27b665a8497093a27b27b2c5050aa1352e1d383ab166533563f587a707461f1a58ccb1919aa352c7b24b1996323da47b34b1997022e5c1ce8b189ed30e4c1d48b229ecf2ccc1c88bbc9ecb2e1c1cb8b1e9ec7106c259848c9ec302fc7afc3e907053d763ae839b13f53d6e3f0839b17653d661d98399075e1e6a7abcf5707420ed45914f578f3e0e743e54dc39b86388c2028dc49b8710041ff8dc29eab10840be412582c204922d6c4fd09fe2992058c0b10b5a05527a9c4b518e93d4618d844c9e733ce424d849d092e2772500ca0117ba12745014a01892e128c5004a17942e126c24e89de942f285c2548b7a9e9f11dc296457d8afa15427a6c35906f53d2e6088c449e9311b46228cef0c9621bc1db854e9e8f066c22f4e7f895639fa7a0c32d0bc60a1a79ec3d5079a2e3279ccf3916f212a450a4f3b87b20f5c4474f398942128c4ed4a0b9e72128c24f8a0a9e732fb42538a149e6f0f5c1e68b5e91670f641e688b29d230fb47484f358a2a10942774f3387e20fb45de4f2f9e5e2f441e988c09e5f0f341ec88b69e5b0f344034f2787e22ed2792c2b107013c861588c1a9e3f0104170486188da21847784f19960a0f644384f178a2613ba5b5cb6b11260f5c4604b6b87be0f645b54e979d2e0a0a789cf1307ae0f644454f1587be2022789cb6507be22e2787c26b1ca5306e24c8c1b18c93c1e253832c9e0b0f3c1ea8bcc8a9f12ec280854e96b70f3c1ed83d516b53c0e1f7854e9e030f6c1904eff882e13ec7814ef78afa197a779c51504653ba624c8ee89de3106c25d848a9dd73bac25384a513b53bae50584a916dd3ba624e849b13b13b9e01d80769dc705342d84edf84d60a0a76ec1f503b13b5e24d849916c93b5624d849911153b4e2528c708b5716ac33a4a5784d6295a767c41909323b2e735842e9d870a4475fc055012d3af60a681470fc53ade28183f11df93a9e23784731101337e66f886896632cc41da87e29d43053438f4e9187de2eaa746ce8904a932ee1b380228cbf14141358550899f15d431344918cbe133c268849118e60f1a32fc3250cbe3a1c65d4cf399e619ba73fc2cd18b9104620882309cef11bc264486189f2218431a4e75882e118c24f8c389cb73b1472bc641098d393628084b70a9d39265d284b71741376e25a84bb17c535a625a84bb1745359e1f683ef16fd334e1d38cd29a970e641d78b149a8b0da42774bb787e22eda6a0c49915fd124e20d84bb0925342e4378cf09a070b342224cfb8abe19c42a84cf785b233d60c5844499e7193c6224cf1896e309a677c32d19db) (ReplayFast.packedGroup 6 0x326c1d38b86975b2eb41f78bca8f8f3e9c5e747bf8f7e1fac3e3838f0fa91efe6688fb70f7d33461d28cd08f731ea43d783a50f7119ce20f82ad054e14f422243c5863619cc1e24d138b3a344a84cc361200d3d8e24b8f62a12f0b2c82b501b895a11127fbc4e509ce195a74ec1a7041e09bc12d824e9bdb0864158901a9bab097c7834dd3830e030410c4c5189ea3fda59fc4af18a11d7e09f8eb2838b1d7c135826f0eed07060e28ded038237520e2c1c5037a374a59ac543025519460498eb286af2cd43288b3f16850146184805081173a740cf405180a215dc2608356809f022c075804e98170aa4605509586223aaa1abc3ff06ad32d6189805c946f32d451b5093842608546c1c03f0185320e134890c9347320c4d1826f134d344e68980e31b053586518826f1519282607180e901d635823a6c74d1411424602182e48ebf1d7c3b0508f82122092844d08b21112886134826b144142361ea83d91009422e845815102921ffa845c929028e2022844c7370e5605343825087833e08d2842d085112a0eac43b5085873e0e5443a4f5984d63d62423c26104b2211a841cf291211206e12f826110353c5e1b08f16a1030b3c309507f87c219927cec31b09363e741e04e4f895e393a609c4a3182536d66da80df1b1d3f46255843e9e6f126c1ef832c979b3cdc7e88bcc99eb12b416d8cf4a0fb01dc0ee48b3916622f41e98bcc9fb309a47ec85a8a0f7098c1ec832c9cef0ae46324c1d893e39da1e1c49f1839091612283c2a043105c61c4fa1811e40825c9c4991f4118f627f863c8f872e4c1d987c2a0f30e941d687e4a0ef0eb43e64ff59fea0bc42434efb97f63bec6404edd84b2099c71a8281034a3b7283ac2591ca515260fa8548a0e7010410c45cd80321732838c03900f541be12f8280a0db12b40c48c7ea0d712b4220500787ce0b541bd4d17a00e008a046c08d1a2d41a629e81d903f9345e04880951a2d31d61f68c748163026409780b0a0cf0fa481d41d183a20832832cc4d07c2418e020837aa0c312d4246505f8956111a82ec3e907013a0623184b70a023a0282dc4e7045d41660428050a0af0f9c1c15055856a325a829c4f507ba0cb2828cd091326267c23189989a1334244c8846913193426232846f132d1676075859c813b03ac0708d08808f02740234d7f826235fa827c0ff035d4136012804e90d7005c435504b841e0942435c01f05c11c7645d871d02a221aa824c87b07da21e2823c41d08ee1102822c081208708dc01f82148543131c1508fe89dbf155409c4c4b8a1e14b24f2c2611dbd1d364f28753074a1d32504c9ef189628224f2c3b3075a27924fdc9e113f5410625b84691525395e25a8e571901409e25b8c01206e188462fc2650c82317a7a5c013204e3d2a81fd02717f540f625a8c1b1fd20ca4263502784ca409a81dce3d06f540e61328191045d40de6788efb184140a611b82149e570974196427189e209741ef8cee849308dc109416d849205b41388f2a8a9310642a4855f205210ba807c4b5201e0a740fa8f4a9cb7396c24550359d120f0a190c4f30641180e4a08943096625122b7c4af0419059e04a816686630c0c1988602832f10040998196804f009c2b745658a0615947855033849616a2818c3d7065940be7358c96a05b1394119502b841e099c11150299f4605fc0d281d8a04f07d414c4c5d859e3172812c3e30811138628084e099e701cc6794fd587c63f527f4c4991fd13e8e24c8fa299ef12bc67b4c658932319232dc4ab0cb52f462568bd0a047027c0684c2580423092810c2ff0056013a783c4f31e0d407e1e8831c9cfb010473e80c2a03b010416f501b82fe10ca31ec63d0a392dee80d8bf909422dea80dc49709362df280cc3ed1d29405e134857ca02b03341c64087883e0b2421f4003810e000a30ec1590c391d7e134875e97a310840c18440972f3ccc5cb8bd09e93145c7a45013834e26a25a4c3b316913d767ae8a089cb3087c72c81c6a0230b241b183809a8b144c6a24c8384d609a44d041fd843e002464181fca01f0994009500d84be15f272cc1b11cb206f410145eb805e17aa0b9c1730365402e743860aa013049c615812a990706c46414f9781a208ca7c9cc6d200e3e4a2d4c25904d20a0a116c5a9045928e67cb8e50944b289451c4f97816a08527acc26914313d165e38f4511e13d5e7ac8f569ddf08cc6b3c0a709dd352e220841f0842086466ac0b500452f1e135826f120d17b607585ec94732a541378a38972f0fbc5d94b899ace2e2251bcd4b19aa3e5c5cb455384d209642a98eef04a528d651b84bb14692bb65e38aeca00f145c6a24fa587d238f401180b706f93de60c481de98a301cc6284a1d84d228725c4cb8107e22e223e5cfa50fae0fc43e54cd399a63de2802c3ef07da25aa801ca8704de28aa512c26b04d22892800c3e5135d3f6e05184ee9d6f13e47ed4cf387d6102a655ccab12892be61348cf094470d345114ae587a23ada511c4a114452b466798c748f132b9456883ab07221e22572cae5159e0e7c3c34aed95f22bb25e3cbc707262f1c1d687888f7b1ef41c983ad0f912b463c2839515a13ffe1f88fc29ff713e460d4ff389f213cc60d836f19dd3fc67fd8393075a1f425e3cae507421e1a3dec7bd07422dfa5d3cff31fe20eac1ca8b288fef)))) (q (q (ReplayFast.packedGroup 6 0xc6c1af80f11d1a0f1a889c3d91e3544460218e3c8c1b18341e34a3f94960e8451f510f86c23f32886ce3d06f9442e441870f076621ea586c3d307be2c32439c3d110e544265a187a51f6e2922520c83307a62902883c847153a2cec56b887d0f423edc52251058702086487bc36506c6061c0c08022908f211c87b8a8482530fa41be83650207040c094403d87d20df41c1836506c6040c01e4c6b817e18cc7af8cb1008631aa881cb3b0f420e84592403d807a0b82880c19b090e117a092c0a5024943ce8798aa2a1ff08346fc4d679ace08d287ed09d043143ee1308147050d0cae1958942a1f3126424f8b409037206c42e8263137543de12c825d10b943d61ee83db10e5326e1e78c9aa1e72a742378aa0a1e312bc03981dc8a93159c24f8549099143be524846f149543b627f8f1a95170c6c54550eb84b63c6a874c17f21cf02ac10c4f95890a1102507c1f911b11e9e6478f9517d5173e3d38a0e858b0b142e74cd5817633526b3cd6701a1409e2319026a1cb12ac0a950e3894a407a624c49b18910f0619483c0a1c30a342a3462789f20f7c78d41178c4e01a42b081169b0334440718d80a1bf3a0c2738cb0855f12b415750dd9a0e037468050db80e612bc0ef50d9895a4002817c4a5082e40ba86bc50d0a55423e1f084089fcb0f4c7954f49882e118c216403d808200f273ac4f31ce9268612d825d105d20c64d0826310613c561668fd0956f11f416785270a82150c55b4e5d8a4e139422143338666131a62dc4a118b532a67ed83771d312a2e6328a8b1fd122be45783f11149329e6538fe519522642653c99f194e251a718cdcf080a38c26d0c9a31b86423a6a3c05f00ca351a606c0f118192e7e27984f5173d35fe1f083829afb38f41c04d179e92345a5c0c3a512cd1efe5c087be982312bc72e47d3910a224c1c9888683d309ac13085b08373267c47681f91265066628e864d1d8a30440dc848c82d70f5c78a413b876a0e743e9413782d607a40cc4135826e04d4097813b1b4104de6be812d026e36126becd7f1af9435623e8c4aa187430c44883d916d13c6e2788f1a9b9b0e1c023433386660ca4245440188020ffc6e650d3983e384a6a1c3df07b621d252ac0691a851dd652a8b290eea0e4c3b44b29872a0eb45374a558ece29541d08a608f4f0e147ab8b3307361e9a2d5c5ab19e1283e7ab87d516520ec45de4343868a32741a149df93be2dcc2548a0e93bf129c25289dea1a3129c867c4a511b5196e80384ed0cb538fe279849f1e55094e0d28252972713cc5c942518ba6178412884df1c7d3a26744860a9e47127c5fc45d184ce1742265c34f09952cae1e98b2a9acb09a47914d059a0a038c6b24cff81c233fa791c2831e463112866c4b5092e30fa865c0cd015140d681a904a9d2f09ac74b50c986c22ffa206c15b0819431e0a0840c9dc70f6477150c584ce16c2861c3d707be22fa860c14d13c92d261d68b488fc71f8c24c87e695d32ba425d8aea9a83350458150bf888a0c3c2205061a0c21fbc24c87f4a0c3127c24b87ec9ee31ec424f87b69d433a8458188bd028e1f9a785c26f1e153a561378e9497d7128c7b8419788d62faa015c02b032d3c0e2818f029dc3125c8304e81893e3a02001c137000539667708e58a09b02148265059804a4162812c5552049419608f80769fe70d848324fbd89323fca430c4f110c133ee24c8cfa9eb73ef47ad4ba78f762e9a85ec3e3082519261eb864896432c841f78b2aa1770ffc7044e99807e3a62023c135008d42e61f08555081102de05e80b7063d42de1f190b589560b341a14ea19d4205240a8886c9d433a843c950b384ce142a858c3ef04953bf61f7826f1df915960638564a15f0fa43094f7b896e3dea2b2c26f041e1592125c14d0495142e107850a9efb0f4c0788f7c9823304428e5055828e16a2677c4f119dd39ae13184a30639177610785dc97f3098418e4bf789e6119c20b84a51cd64152125ccc7049627925facbf517ee12ec5fc4bf5896a12dc5fa4db59b6a34b2856c4f309ea2c6a855c4a920f53dee62b84c68f772c541ce87ba962b3dec1d083ad16293dee3cc83930f35334e6698f7a878b0f441e2408b811608ca6f9c2751be5342e21c84808c6308f4109411181e209740a38267022218c4825437589d60dd42a3461f9a16187a639c31b18e6122a854c417192d429e1b0865d06f6429602085b69fa712ec7e950a384d23c2a850c3db1df92116108823290330b3482f4817908a206412c8816908b097c12d8844a13f098c13089c09863098c12e89b8983f307c6188950a13b006400e80c2986330c460f82b3127d426e02085f4983f307c6184f0d896a3e8a0cbc303032e3c340274fcb834e3d8a65dc0a3197530f62468c3d049d30266048fcaa0f3191c0c4901a80ef00e403b4fe7855a0bda6fbca1d145937d66fa846308d624fa6fac94108e226325f5c46713210d5e1ab8beb1bea11cc2368be89beb2fac5f8842917d63f9a691cd231bee0bfc6fa506f803a005c0c7432189320c82821c97d083225e27dbc267028e18f264bc2b9192d3dbe20e84791edd0d262a183489aab410c1244d53830e02ec10c4d4d84261b240c380cd004533460fc906e99370f7443c4b81993633441d683b317011f0e83c87c2838307046aa8d4d0372354a668cc9b177a) (q (ReplayFast.packedGroup 6 0x44861ee83db1115360e1098d8304291dfe55983a10efd360e8378d82a23720d41eb883ca11b3cec45e50639966418a808c95507be203a784d11b211a257a2a5c54b08d929a640683df12a5274627e84ff14d1152e113851b08c2152c4e8906d00792c760c28e3c93a32744891854b044e146c01e8b1187d202fc808863306fa0d9472849d188c2448c2a582270a3600f458e88730a962c444e889d309e20c94784854b11b2250c74e890896232364131880093a3152c89049c99622272424d89d0962312742548b10a25324e41d0872c8a97152c230906d225144ae25785fc96c32d8444883d111692d861ef83d316c1152e8959123044e146c7f1854aa25744ac207854b88ea0c1c1808473224613c4230912d12ae23ac2a58810a25b264458ec41d163944ae23a83b5075e1fa2894c47508e62642893ce59053944961ef83d31499270e13189c2a247448c49b912308ea259a891c3a9075a1cb288fc81104c623aa5a0c26b17f5274e88f8b41093a274a890c22711e5447e24b84a313a144761ee83db1121446e1ee83d510113a361078e8ca233261c48c880f04a225f288bc25d04b61fe283bd0770e593f462568f478312111a77ac2c71fa138ee03b81dc96573f6c061412b807600fc0954a1384be096446a475b8eb6284a58ec2d51fa1284625686248eb7125c2518a1088131fd424e875a844f2c742308b2b0812089c236907f059e2dbe7668316844f2c7420482270a7a281c1b183651ca23d1a113cb1d083a14542308c5d087e2dbc22f819b044e4122204c4091c762c561d690f488132c5459585410a8a102258acb1505e2431a58acb1d08c231fc20e906d16de3bd47c9910908ea2c52884c967072625ca77ac17304063bd423a88d91286069c4844ef59dea23aa883c4b5077543d64b1846912cd43ce5fd83bb0aa1431e86390ef92b60e8439850c787260eb43995077875a0ed449b506392920f7c402504b84220dfa595cb2b08da2c7482582cf1ebe063402a90629ef312b47bc504b9656412a831cb2b08da2c74230904b059e0c5a825cb8108d21f0a5c0cb8113113d7e230844304322a9e20f8aa69c771cec234873e97e738ec4754a1397e61274509446d88da146c655446d88ea11b44cb4b2b85de118458e906d16563d5a7a3c41d0a2a11842208f670a7a0b6c7a38c0696572c7420e851b08c228dc78b853d0a7e10fc5b78b2b010e0b547af820d001201e472c5049883a0b6c6034b839616232a595c01705b62e0c2308087087e13b427484e516553e361d28f8ca02b145c80a4fb78e3a051c0a687e49ebf092481480b91ca13cfe28b836119352e0e230844708820b6c3234b6f849a3aac2234b6d813e3942553c421161527667748b6d13b22dbc25d841b091a069c55347c18f8241dc5c14f2784be09844134f1185823e9259cc4a52061205e40b8b3904ba098c4d340218042006c0c74b4b87be2d2a753cf2717913a6660682329a870f4444b4c9b89de14fc1be484d84c221321c0c0330701301e71e8c06989f098479b4c2580363092606c2291e7e034259dc4ed08462c2c1be42278012089c04b4b0b81822c2a05bc3e909da02dc1be4b3984c2205a59bcf37203e225a596d06306f92cae74c8380963b146c8288b1d0a360bc46534b25875a1cfa591c98907661cfa58ecb1d08de2c864b983a10e7d2c7e11b8ce6963b146c828851b194e2c6e1788aa0962f0eb44b04b0d97820e843f74b0b8172008a56dc3d318191f061d083930f812b4e73588e495470f741e788b0954325bc1d08738953f2fec4c74a9d93060ecc39c4a99813e08ca54bc83307be28ea525c26120a50d9e1b38fcc90f338f41624873961a21cc43c4a49a1ea350c5854a198ab2104a058c0d90161094612e826f20320fb407882510cd9220e86385b091030ac4864487d84c63c1a389c25b1e0d177659083ed07e22c8a1e1c07307d6049a01ec947194e1c4c01e890907861774441826f143221f44408c450c9a174c82580f1165921f624f887d148315648474a3f81e20f4c6274a1996722a4c25a8b3691071c4c01e89090786441c441888122122b6a441d115093e31142b58cef0c9a174c82583b910f22b4c7db879c90fb15ac67783f916564122389c03d0786292452290ef093e29046774129834e3c3201ec5dd017e0fa4389837d1ebe00f432e812909d60d0431285ce8e273f8c2ee43c387861c4c441825d110221f47538c9b1525220e2ee871309fe2a74879877907660e8454d8a9921920ac460d8a9e90eb156478843c38bba1c4c27f80bf10ea242412d86331ebe00f4094817f056201cc1e189d290eb02fc1f487a10742197459247138bba28641f480bf0ec6197451f4549896a15222eecb3b0e26292c551888304de09742ee4713994e2a5c59d8b1f215a2a8451e8b1b0e262c7458b8875093e03c46274713875a1e941378b1f093e0c94784904b0f3a03c43894b1b96360eb43d04aa1953a2a8424f8cee952f2cec54b825d10ea0eb43894a97952e0eb43bc4c9b896a21fa50cca1904ba20ca51eca3d075a1d8a59dd119165f103c51b4b1f9936445c43a45dda15a2c7c59d8b4314962a8c59788831936127c2ee5119a22a09d46538487047e38324e5cb1d159e272c0fc8402a22f0f741e98b16a22b3d645138f5904de2a12746c1a71d1930e62798c389d1b) (ReplayFast.packedGroup 6 0x43b413088248f1b27cc2a588a51baa1e1e1e98ba88e330ecc1da83a1037e13fc234851b09e2147432686211d8a1c647f188691d7a43241588c6510aa2b5c79b85fb05e2276238ccad515e217ec7498adf213e3cdc43346578f0e0e943c641bf8a362edc27f84690a3a192c43781bf22b6195a1d4c71907321c520dfc1bf0a362eda0dfc469075213fc28e86550b0a21741d68b4122a611a428d81bf11350ea642e83ad0a360ea45438aec90bb146c5db83b51dea13fc234885d0a3a19542c2915309fe11a428e864d0c4221ec1d08b411102226486485fb05623b546329008913311a428d88a7037f12640df488189fe11a442e851d0c9a1884133887b1682220486482b118ca214a440c53507422d0427f846915d2229a42ec3b5168213fc23484f10a3a193444081890cb645c4566885d108e3cda440c3b51dea11a427f8b41074221ec434851d0c9a188427888991e6e220486485fb056231945704881874213fc57984991101226623488690a3a1934310853504ba220486482b118ca2a3a440c4690a3606fc579486990c62204434487b87660eb45a0887b15ce0eb41d9889904c2051c2348aff84d618f243dc3b3076a0e845a084ff08d213c457f82670a3a193468481890cb645c45878c4f10f5342627f851d0caa1614684915310f5342627f8d09156617ec76b90ed07963c4c79086129a13146c29a81bf1a112bfe1d983b5074213fc2348af115aa45c48b78afea2e306241678b82a2df17ec56f849b15d145b63d5839d0f2d45ae38a839d0e1d2d0628d8bb716822e7627f84690a3a192c43790610cae13fc5744b418a362edc549c4ff152611a41d6851d0c9621bc28d8fe322b62d045ce515b88d213fc24c8ae98832392c0bf915a837f10640df8e4a95271cac28d8fe3075a248a543c469150e2a4c1788ae8a2d3126c677426789fe147432585c904b2083c133822501c218f28b3caf121022b52440c881183525564aa901f12f945964c7849f1335458e0a38c60850b107478b4145828a0a128b0c24d22bf015c10c515d8416436a8adc51b099d1dde1d087768caf195c3f74fa3834e12ec7d147f19192454c3f85155a2aa1ed28acc49717f1402689890ec9f3b12b47ce4ff7856233ca7cecf771a953d2624e907a9d7b26fc4318af310fa0f4c5774cdf8cb63ce25c1cc671ba641e2043c4ad010e2f445c148b991723af466f8afe866302141984ef58a3600f272dc49f1e91395e23e8ff69a8f14fc8044d41883e3bd265bc0611a8d2e7e2788b9e8543127c1504051811e0142639c4971cb50cc60178330959f126c6394651826619420f5c3d11f3905b60f5816c9523127c72b402781d2009a51cca39042526f62fb8124936f3a8424c88b91d7a337c6a048b990d21c6c0a888b890af17dc10a484d909a098c12d88569357097440a484d936e09744154777996e21348ac474584be09643a243a98eee0eb41d487848eef1e1c1da8ace8e8f1d1c4de825b150d1d1e12f825913551c2e3bb826104b21c2a386ca9122b60e8438682630e8d427e84f8866a2b726fc13188628eef1c3412e8776951b219c12e8a8ca2b332dc5444a9184be098438383a110411dee3bd8393075a1df23bdc77b07422ab2436d15915220974436515984c2096442b5157876a0e743e85155911e294c8a9c14713c9454627c851b22121dd47f88b4115d90b9602082e4a29f31142a486529dd7374c775501d89de0aa41bb901ca29b451c5ff4f2582fe0844792843296ff12d467d4895912a0f4c5bf4f3d87a63c6a782cf051e79452e8768a76a29307e47944f3d9e7a2e52846c26f0a1540fe25a86410cda40fc26445ad9e3613f427f85ad07661da279dcf3b211a0f7c5b3514785a20b045858e3d196145162348ceea2870dec1c1914186c62c2a89fc80504c6237288bd1170ffa098c46a50f5875a259a7dcd13d162d2776448826313b926ce45c82631409209e413885304c626ca413c25b04ba209a4f3c9e704c6226a58dcb1b10a609845474f8d8e36098c3aa4d099172098457f4b1b84b209744344b15896a3c0a2a5cfbf130511a658a854b08d211bc58d8d088f1f0e844b746578fda3dcc3c744698cae11a25a2cf8d1f72257a3d4c7a907422d127afc2cf20fe2ffc7af80b913870d8c7284469962a11a42a590c705e2270c87a505d8596441258ec0bf0c6641740c68b1ca27b103c7f1513b8e0618a43804b15a2762c5432bc54b059e3d7c0c2818d1c7a1184167837f0cae107c5854b158e7e2c542a582f1221144ee39f851b20a2152c1789139874225ca89bc3a111553df61af83f11ef92c9659289668ee7297c1d687729f1f3e3c46e4f6f831a3dba3b6c76d074a0ecc3b347d399661f4c1ef913587a62d1a899d13310060f44403513387be44761e9894c9a87350c44e83db111d350e1ee83df16991f4e6598d430fa53c9e88e8f26a263202c1ef8950a25f097451f512d844e240a533ca6707421dba536ca6d07421dca890cd8f01c634b2793cb4f07be227a753c2d1007e0e0a748ce911d4d2ede11f80f4936b44844da49d189f6274252cc26f12211db63b683ad14b12eb65d683ed176d2d2e48a8465122d270e1d6873a936b2d2c44d48559e4e270c434482990aa20a412e89b490ab098c12d8854a247335410a511ba2360f641ef8a4e82d705ac4a783d91005))) (q (q (ReplayFast.packedGroup 6 0x1dc64ac831b13011dbe1ee83cf116d1da61a58b7c8ecf2eec1f887c68ecb084c10a803f1cbd1d8622e823288070b3c23c8f6f18ba3d9c2a2821108050c1670b8d31060a38423a5c80f04ba24623a1c23d0aae14ac28684e71cc60f845ff8d0b0a8d1c2615c83b68e0f0f8476f830f0c251a065c783d3113d19fe3238c6e8ccb2d441e9888684cf14dc13391351109195e1da839d0f9918f65aa83a10f61189e31383df07a2213a313caa507a621220f3c1e715ba0f4c42f4607900e0f3c40245c58c423e04632454f95462e2c1e9889a89f720241e98976897f195c1d983ad15cd10b6892883507a220ea201c1851af90ede3108607085a136c1b942a59fee306a133c49b166d079e1ef83d110c906fe20c842d1e9a0a920a5cd7f228e050e0c08218819312ac63e905e812306fc048877107420ed41d683b314d6291c52e8a7b0bf60f8486482f114a642041588a831da629fa048c1bf08d213fc13387930a3a192c32a886f0b0a03243e280910e3e09841ee865f097e100a048c1bf04ce03243e283a509fe11a43c9851d0caa1614325886f0cfe1a04082826b0cbe331c0a184030c7a02440f381330b89050e13381bf0f2609643c040c9876e0e1427f81bf08d2099c3c9851d0caa1614325886f0cfe1a0428d8fe30e3e098427d83f713ca197c66384030286052c0f380c907a612fe3fa84bf19dd13ee3c9871f09fe11a428e86550b0a3a844f243b789fe06fc23482670f261474325886f0fa23ebc3ee4267837e11a41d68267076e2bac44e814704c22bfa1dbc267076e0ecc1da81bf09fe11a427d851d0caa16142a7862722a621fa313d0c905620f8427f84690a3a19542c285fb05e242048aa87f11da6454c461454f89fe11a428e86550b0a3a844f288bc89f706fc56c8b030bf60bc41f090c915c62c2484082b109f5099e0df8469075a21545758267155d13ee7698b06876f0eb41d081bf09fe11a428d8af5170a147432a85851fc6454c45441bf88d206fc1db84fb0c4e1dbc3b3851b0cca1c1c2a78cee8e0f0f3c3b546658ec2097c5db87428c4f0edc0df84fb0ece1d8423486270e1209847de4627876e06fc27d87670ec211a427c8c1b1f7a0ac415c825f0eca33cc3a144fb837e0edc3b0846909f6199484c87650936215438482610c4d19960df83b70ec211a43b484fd0ed629b424b88550e12098479e44fb837e0edc3b084690ede2154384826109f2126478d83d30ed50ede0df84690a360ed41d6870709f61dd45158a3d0a9e20dc1308cef05e20edc52d44fb8e0e0ecc1da83a1037e11a4332874b0ee6426427d83e1210220cc54b8a3b04c245a227dd099107a290c88d8a4f04c2126c27d4773874220e41308a6307a629b424b8cee8e9728b45138a310e1b0f8484046658e0e0ecc1da83a1037e11a4386874b0cca432415887731ff629123b9d0c9056213c42fd84f90a3a306c326883f189e2942332ca77107a290c332849904c20f2c27dcf1b09f60bc453c474b874220e43a583d314c51d2e1308a670e331264677470d945a289c5188a33219217ec17882b1145228d45458a2e8e0f0eb442a87068a9f125c3b943b7988a192c437864d1d8a12ec778854f00260edc52b4707837e23d2332ca7714ca290c24c82f10c263f7c53c41bf8e0e19940df84ff08d21c6428e864d0c96174c437870d0e961d5e64687288e971d2432f84bb05e21d5a38cc72b0e0f11a40df86650e321c1c27f851d0caa16141d6874b08d213fc28e86550b0a192c437826b18c22fec0a3889e8e970eb48a9881e8e330eb41da8665037e13fc23487070a3a192c32a886f0b0a1c3438c825f13962a4c386851b047e0ba451c47198e92197c25d82f113d11c36332846909fe1474325886f22a11c1e1d689230ccb06fc27f846909e21c34410885d0e32209428e864d0c9e199484c87070f1a43b2383c49d09361d2a332c4ff08d21474326882509e219948b58f371d0a45b2332c4ff08d21474326864f104a13c41678707093a43b41e5837b0cca028c1b1878d1ca2196a383c469104a1c1c3a883d321da125c204485d96222082412c26104be1c1a410c70d17391e363c68f3707a61eb23c6c717203e1c4238cc72b0e1b06fc27f84690a360e841da83b30e321e34133882507c21c3484c908113923f8c40d88731e351c360df83a1076a1e3423484ff0a3a19542c2851b0e1a27347f18877028e323c593470d837e0e841da83b30e321e342348267104a13fc28e86550b0a193c278907f059e2ffc051836310aa1c34410849d1e3621740a383d3191e2ec242ec8a31ca2407c32d8886904327c441089f907a6456242ac51b1fc520962348ab32132275c54d82cf210242bc1e590ed04c2097c41247878f0e22923c6c71907660ed41d081bf09fe11a43c683e110aa42044dd851d0c9a174c74e8a8490ab13fc28d84f1137e2bbc57b851d0c9e3f8c43183d31cd51e3623489c122ce12741e583e9213e3c6a38cc3b5037e13fc234851b09e2147432686211fc61e3438c90c90562319477a88550bf63ba4898832c8e33146c7f184ff08d21c6428e86550b0a0e840df915b13ea229c0a38c8f17811e3628d8fe309fe11a438c851d0caa161432683b3076a0e840df878d10ba273c8b1910a90bb11a42fd8ee910ba2154789914a90bb13fc28e864d18360ac430983cb1baa) (ReplayFast.packedGroup 6 0xeb43d4427b995e0f741e78716840714047bd40df9a6636f406f8d9483db0e841d98b52825f447c413884d176a20a2001d161025e103c00141d58426060489141af95221f12001c1af00061d0c0f68a36835f04bc0018ce6825f000c3a1812f198a06bc1098203000606bc1098215025e15640ea80310615080e0c48172835f04bc2ac80030e8606bc12490291aaa09ec28b8e4503120a64849876506d2080c04542999dd6432213dc12f00061d0c0d785171aaa40a4124827b046605c414c819f083a3c5c5954299835e09243a18517000604bc13d9045046509ee3a182490a2e35543b28361219231bc7348437031d06be097855900061d0c66281af04f639140c48487194e0b6414f427b800604bc103855904f60a6214fc2dd21a505ce2438172825f000c3a181ed025d0a464d08c3110b50a364638bd7158a44bc540412f946e04bc0018213042a1d0c1f380c101720bcc0118181068615043e3420396561d943b0412f80061d0c09781ed8aae0a8a097ca370006085409780c10172000c3a18213040e06041798022839b030405c910e835f000c109412f946e000c3a1815d053e150c1098215017200fc1b082f31ca232f2085c10b06060c24701410b9a520bec69340c9825a04bc0d78ebb03d901d62ac815907d6104a026d077128d000e001823d0e863a4c597400380060a240048003009a0a4c148823d217a01d4103800280eb12bc2fe8a36809b000c03a804d0312081a026c075009a000c11b8743019212b410340c9917a110203ac7430192084403a82dd008616da064c219214a01d6085804d847a1d0c21a821910c608f43a1804d21fa032403a41078ee2267203ac8630e8608f40018293009a39f41488c7d0a8a104c51b404d850a121201ec5131cf5000e11e804d042201d400181cd033a01ec23480ff035e07c408388128007000c0268211047a1d0c146823d04060a5403a8003009a084411b874318f200f40ae8e45038e010c410428d8fe6439451b4203847a0a3414e8559000601341088202851b000c14690bd009a000c108823d04071d0c63c8a3680eb0134431818d03120c1403a807b8516002203ac0750e91000e442828b001201343e68189030a0634001807b0e860844626823d058e110c2ed81c78eba0c3418083071a7505ce653819c821708f411b846c800701344428ee7051608444318189060a03fc0d7821f039a06a40e381730216000c1014305809a218c0c2818d060a1d0a442c31500f50c1616383048f9b08dc026807b04221d0c626823d05ba218c236cca7110901ee11e807b146d0b1e20e846c80f7057411e804d058e06243a1818d00f61d2414287cc9203084433347498a76449a163c04d04221d0c16381870b6f16dc333443590c606340c284350e91218e11e84868e931214236cd4506ce008a221c94708da218a182c23d09090b1e7e38666809b0134163830521ca196c87e81b520d10c1610c82c7060a01342ac82370e863b647328443211e39f2182c219009a0b1c182823d090a107473e84450a8a198a182c743060a4322163c219009a08f42438ca7033a15643a48e45046e290487e89011dca00f40d982c692030f8c50c42c783820b1a3a4c23d194e121c11b874905ba221601e875d8eba0c0c17d8d3e8ebb34f41848e2a8e9301343a182d99fe616dc86442c78e9227bc1d5875c809b08f402688850cb628da064c4ab01920b1c16c80230432027c7328d451f2922f6732889b9db2086244cc499092e264242ec01f05c50d2e42e834b06a2255a42ec989069a253a026c21910ba0574026488786f615142224885847a08dc01e83af90fe1d041d7873690bb08f43a185410a76150c51b836118ce03041bd8fcd090a16dc3238440809b08f451b80770182319c3a18361053a08f411b8e591f9a12140268f790f9b3ce415a887f1956217215ac7cd0e7901361b0827d06ae00f402685b706f501361bc8bfd10fe1ce439782b5009921fe1da83b113151d0e3a1887f047a103c10a80bf19a521fe43f87429103219c16e85cd017e18cc888837c90ff103c2e7487b8432108420f8cd490e70fbc49e4625846e4114312486996862c4c1a78b3290cf0fa41f582dc8ee71dcc3a0486588d2251a431c9d310b9217e4a3872d076624f242ec93511b2251c40083df10ab098c6774305847a0c123cbc7a50f2e0d3c3cf484f8e962552424c81109e225fc7f2891a8fd30f7c43e47b7818240ea3c6c7b70fd20d343d747438f1a29043a147d58faa0fc43f041d583aa3b423a1c5cf0e861e323e6c7370e5e1cfc7a887348b9f1f342e747b786960d443db47cd9eae1f3241ec55721ad20ee0718d88907320e469083031bd520e618482fb1a3d20de3998731071e1cda41ac041165501366e58daf1aba013469e4833a2322402110ce0b1b2608846f247598fea128c3ac48258fa20fc43ee48219f8a0b8a00dc01f0036030a312c515045e145474c4439855a008a185ce5905310c1611b83e1090e10e4312827b00110bf6182882106160bf469748219a660bfc70947f197860fc45eb47cd8f9a0ec41cb87d48f9b1fac1cf8bbc8437015c126821a8e8708f42ab86310a56398c271850d0e8612040c487c782ba31623b3cfa70ecd1ec658582148f1b334c2ac8ba70c6208f4295850d042a00fc061801f05ed1dce48280c712e9)) (q (ReplayFast.packedGroup 6 0x11a40d981e7075a1c9439f873d1ed61caa0f3c96512ce248c7b588dc8347068c06d86330a3611a4048800305e21dd43918ff1199a1dea0d1c0db0346086405a8f77049218cc28d84690c8e11040f383ad0e5e1ca439283db04b607f20f3c9490e8e25741e881fc8347036c319846909f2147432685d31d8a079c1d688f511ba243474e896481b7068c124881701b611a430381fd836633ba0f3c73d0e4a1cec39f8fcb0e5106ce20483ad13d9036e0d1824901b606cc20e8f6708f2111429e85410a8a0a142068f568367068c66f82490cb611a440b84f904923114677864b202221bc0f390f281b7068c1678eab0cb6092406d8515083a06cc0fe40db859e11a4622864b10de193476281a30492205c32d851b041a337c2428cef14d2404420d84bb184e12346ec80db1c09079e0f3862683fb407410c41b3841207f20d1c51b08d2034c32d8091000639fc27c844109d2439428e864d09e2445c784891919de2fcc3ad84a32082234a069c0d30346024488b81b302fa3ba41468465000613c41788b4b101a23fc51f897a851b13c448a88fd101628fc4bc41b3800614cc1e590632262184c15882f118e229a20bec4f9188a3c6c326817d1e0e433a0d1c0d3012206cc0018361059e319c33582f1110e13940d1422384de30ba0bec8e509522542069c0d3032206cc069cc6702fa034c0c8c97512d20e543a040d382fa086406980c3099e000c7b790631dd2445c3fb8cee82fb100c0be829113be24744f78191118e22dc42188ad112613cc1378ae483233adc0c884f3064a17241118a6f1efa29d2111c20f04de28fc3f0822483230a345408bd70fe2134413780f1206905f606982190806133c060831f00061d4c88b8ee909f216b421691310c4e2d84107846f0a3a193432585d30b92093c11181a5032205f43f9816a8ea7445c77485ad085a09bc31345ad89f23c6c2788aa108de246c8968811147e25fa201c0d3099e000c128c403042506ce79c84f908d2418c3a9412f915a2ad41288a6e81a706cc0698ee902d641442d9812f0b5a272a0d9c2190a321fac0d1c0c1099e191c00182cf088a14f427781a31c7a06c400740d3843241c40d980d3139211fc82889cd20a213e44e849c9899e06cc10c80c100aa0f8423f9051033a12c20d9c1b30fd727244e541b3899e000c0d982190fe6068c7aa41b38fd643f40d947eb899e000c0d2821901823d7c1678647088a125488b89cb09e213e478d8b610a3a19343278ec5109e3d8c5344759816a06046058cf28813102424b8758807741bc081803b0fd528f61548616913322648b24a3b895a427451bc1b51c7528b651b84ee906b12ac20e88350889270e80389c30cb511062558a2d088128de0be8e3c8b671d3c7ae42e585520b9209bc5b3026d273e4e78a358e8225d41cd898a80d3204c4ac806911d928ce39f834f0e5d28c61308ee2945f2dcc5eb831b17dd28b668184848c2f39a430b4a2b817e441416882c11453050c0114a27817e28861f48b11143a040c03c803b0c6528768378c6694372e541a78b4c943324341d2891293f70eb43f649f98f020eb455742e585ca424410c49f395820ecc3c149ab96ea12945f448319062096c4d549f1a2e2121404349ef93de22dc1e8889293df0f7c1e98b628eff11e4836477d8efa1dfa4f4cac104ba22fa4f1c4a3093e2392190c1a70641246646a891312323d243fe48a586ba3f820d0c1a104250ea61d483b3114927662528b4e93af0ae481747b1842606043d845d1829a17423bec3b307321df2452c3a1114927463e98ee90ea7445c78d474f8ea60ecc1cc874e8ea71d4c1d089f2939f3efc4b683a10e6d181e30383d307ba25724e6c77312b223b452a881293970a44476898110260f4c4c0899d102625d4482891d1d1a25624e4c7d313a211a44fd8723094643ac3bd49bb97720e843f34871937621c412e8a948c87128c32149c7990e126467147e19766031c3f049c19f5a0c722ddc4f30b7526fe1588bfe8827419420949bb84c2096442d4797804632ec04f838c8f1b1e343cb42679a8632cc326864f04cd26e61648b0a934300e40614879818221e458541e784d2079a40ec4a71039255628d865722051ede05c80c100460aa43db44e1a06e40e427048bd89aa0c02229c41708a51a0634083dd079e22d240fc81f10470f741e989e2903f207c1e788228f2b12941df476f944235822dbc5b70f2a054446045db8bb61dbc4e348a189e640823b7c5db0edd1e563ca85b710e1221682985e290d3096419683bf0bc6160c76e464384be190a431c073057e3042417c82f01d60384686482f9a2a038c6c247f78f8211bc8844723a2121fda186c30d0e451f361be84e71f9d1f163e687c48137177404d48218c26173a3f9c0c10685026e6ba8dc51b5a026c69b47ef879e0f7445147eb80f2040a3e6c25b04be2a523e2c9b904b2271a3b0cd691c91110e221876117e11e466fb826f143a2a223b7c261105d1d8624f84a516f91d763b78b9107a622823a4d00304d209ac50d47439c6621a22edc26304be21c22dbc149028e2c12236c49f0cd1110e250849f16e510d621588b8868738f48a641bd9bfa06f46ad430d8fd605343ca430b8aaa14aa182cf71094212943f7430189e63b2a179cfb70f210b665fa8e1a858f2f841d28ba0853f2da41d28b4e8533) (ReplayFast.packedGroup 6 0x1934201832709e610a450584fb00060be4331872302d223ac25a80af1fca31d44d840af9f8631143298567096a131c27c864b10de2fec09f8f8303ca02543268ec50c52306c279858705420f640578f2b0d56162a0b4cc450c9a18843918c810832198c00184fb0852282c32985671d8a13cc3a58fe511d612d47e18f831dc2131c1f980950d5605a40f0474b88060fdc17c842914160c9c475858789f2306c62286530ace193476284b51f06131c15080950b0e16f2391c8e90cc713ec622864d0c4221f41e986630832320427f897e8cc713ec622864d10fa22cc1e5866289ff13e425a819889f7311432685d30ffa13ec4078e9d0ff513ee4158815199a20b2232c4fb07b23cb2216c42d079a0f4c45f442d979e0f6445a4403885211943a583fb02fe13fc29a842908ca10b427984f9188a392c3268419080513fe21483fb02fe10b439184ff03851c8e2148b7089ff0fec0bf8ce91e75119623483fb02fe129421684f9192a10644078271157e0ecc3c0439987322e12216c42d0e96024400183fb08ca06040c38343085a0fec0bf8b7109f2392c20c8b4d075a1ed2232c3fb08ca0f840bf8ee9188a1934310843305622ffc258c4eb0961119621684f1188a193c27f853708ca277227fc3fb02fe3ba483181c2885b0244234842d09fe000c25283fb02fe325428e84190c9a188421982b92022070c4268181030e0d0c44e825d155d10b600184a507f605fc21681c3106206040c3872286cf007c1b34723894a13e46228c950c9a1064310843306860ae452e43fb87f6034c06d872316350fee06d87232262034c048822707f633ba058c0b104491c8e3a9872301a61ddc38547238ea61c8c11380d30eea1dec3ad478385623fea3bdc36104c20964385886d09f2306c4df83b310a11dd63ba80d30ea61c2c1d98a8c8eeb1c8c3a9822701a61d6c86482b11ff621b23adc75301a61c2c1d6884a83af0fc40eb475585720dca3a9c3fb0e461d4c1138cef223a200a3a9c75307a20f7c40347538e4612943a7c22719dd1d2e23789568e47034c048429f894a127c14f470983123e7233fc18917050b161b182c48ce7395c55b462784ea36820ccc49d033118362818efc8b93125c807448d893e409a220c3d30c19090e13e8fb683fb303406a41eb884a2cea0eccb1118d5075e1af81ea81a711a422080db01a618cc20781d7188a19343108c6508322dc4325886f0ca6159c76284f916b633bc5c08f0d17f61234121890a83af034c20786330825034e06d844116e231143268ec50492034c0ec81fd0b923e0c78681f5034a075c10c45c981b62dc40ec8f3b0e9633ba265c9bb07320ecc3e841d780ee075a209cf8b130d099e5f283a5174907662ac81d9211e07d406d8b71188a194c2b3800309f2132c60e8f8304ce12dc7f882f113f2097446441d98ab2036c5b88c450c9a3b1432780d309e207641f082190826075c0d285c901b62dc442441d98ab2036c5b88c450c9a193c265862703b2075c2a284130431189e06d8b711d8a13c40d285c99e1a213a265cc450c9a18842788f27099617241388acb1cee2ac22e4c8cd1cee227a0fecc450c9621bc32684f1218633bc4f489f31e5621040fe88b48b5b2ac41d68782899722447958aaa891b12d4199444188d2092422080db1539110622080db12a1110606d851b07f6110489e848d122a09c441f8ccd1185123646282711585110620783fb01b61104246883f118a3334429448d84e22452220c9fb17350fee06d8b70838722f478d40d38492034a0bec4b718b5034e23481c301a6000c0be863305e20fec2788c450c9a1104253848d20f60ea2246c94f0fd22022220c00305e21d3a1fdc4f901b613c428e864d08820fec7d490ab10150fee7898b6513660fea220ca050eaa0e6c4fa417d81a6070c5ad80db000605f4220840984b62862069c51b01a6000c06d81c3081211042078c450c9a418c0be887d227e0eb438244098812036c246840f13ce26d4677448d8812103c06d89b519de0eb47c6444185e227820e1c0db0a36414422080db091a18cc0b58ee9188a05f432985670b5a098c40588091006203477f81c30996447a2d6c7250766238a246c4410a36034e89e80d28883036c28d9051168a103c622864f0c9a036c77484f120c6086467780ab227e447c220870908cb200c73588da88832b4c405440981b63ba2045c0cd0115100e79d888f1e562aa21fdc4a919dd099e278851d04ce3c6a16dc19b04690a6624b8f82851b0d8480a82db0cfd0a168b583b5074221da104c7a905320e4c3d541fd84de40620f3c3fb098d04ee09d8b2707421e920d1c3df0675036e06d81b31f3a21ec80d81a3061e000a0d1c0db036621ec80d8f9d0c6602447bb915d034611e428a867305bd068e28d80db036621ec80d81a31f3906ce06d81b32036108410c84ad083a139427484ed170611a40f382491df200e483c8a3b21ca07f43b68b810f860eb4820872883fb027c3b08ad1071a2e220f3c1e7043106ce06d81b3000645c487e84ad05a60b340da907c8367146c06d82190366107421089f103cf28ec0da820b027906ce28d80db043241ac0d9847900ae079c32d83770122281c004803100ee39620f3c21900ae2edc87e8e7d0a2a20d40da8031027906ce06d906b0a36068e187848481b7036c0d182490c66))))) (q (q (q (ReplayFast.packedGroup 6 0x9c04d417184ea42b488a85210f3e1de43d287630f361e643d0878507aa096424f860c826b1434757845e8203051c396409b801e000c11f80050a1a023404d85270a8606543e6838306fa05c402183650871026e0468003047e00140078525026a065404d81b1000611dc28681d100860aa417083f3225617f42b7836519420d0408081630f9609d40e28627037a37c20e8d0570f1a09e43e581c51c4506c61cf83b112d9026e12680030135065609a8cd282cb237c49281f912e504d6001810b82b60c52046c219001f003c05f8003047e001428687e9000608fc0078525017e009e7f68cd2801f015c1088003047e0014286800f0a4e15042a1855518fe02340f584ef06ee071c013408d800a000c11f850d0fd1003e001823f000a17dc108852506d617442ee850d18ce030418f8bfd0006015c277914106ee0dd4007816302ca1124085845b145a20e41398135011a44ac0d8408d83c6023403b8cb70329003e0e8845b001d1776001823f0a4a423c1b545d180ae000c8478163222a211c13a882f0ba10dae002801b06d639c2002c003000a036613a80088137058c88a88470136177413a85d1014a366c6ba80d91b89026e88a827501351e2615088828a43341407480dd1a19026e0b1809a800b3fac0024021808606044338881017a393c29085f4800b00840028003047e1e2412687e1004200143c4800302fe24fc4a288f3123e250413590368f4703740748d0e8f131e248af80030fc208fa3c4c7890c66000c8ae8603222a09d43cecc1f1c411e2610c872d000608342fb88d909022514479891f127237d40fc8c368e1f251448f85ab128100867f58020886b15547224305802e21720cbc4f309ea258204cc1971bea265a013c27502c6177488a80271bae387c21a8e26804300142408003047e1e741c18099000608fc2408219049a1f841c1802119a639141268003215a2924182870f01aa1f0a387c003108e44548568b710f110c163d2870f0ec61e8c3c283050fe1008601082f68f13050452485b10f110e0e1bf838309ce150c29347e98132149a3cec7e90f391fc613086688fd30014001823f0fd214847f347e980ae08442408003047e149c2738bff02c61f842ee9089004f37246d88d19186a373a002cfeb000a1fa43f8824d0006232c106823f0fc2180c01340998aaa334a013c24d020a000c06a8275222a38946bb8e011c4234e46ce80950132009a002c7f1049a000c11f80050fc31f840e3400580061fa446587f1031a0614002823f0c06274c40d8275222a33946698721185e15543e890628fe308643f4c003047e08443f487eb8a82149422347e98422000c11f8e5d0fc3148c7f347d18956390a3cec01b05ed17463ce870f0ba203c43bc47c38f122824842814721b91e9e4a2891f0f4e23622e8c7630f3e1e143bc85d10e1d0e060b08b3485b32e5c16c408b80b200dc1c0403f842a00fc0c2808b1f251ee623f905103390706241835703811ea647281f91321075e4cc899d0836075a3bdc73f0e4a07e4395419f8a2208540cf818504251dde2888217042a02e438982128eeb1ddc3ba8bfe852f03fc14b408b89da13a420f85170116008a3bbc4ad0842060c222477589da33d471e476d9cd20b1a0ebc97512b226040eb899c8ed314442aa85288ecb4324751828c8eb71444185417d88d605f23a9c41b0c89020e25b8082853f145414f474d9026097448e474b89e62ce210bc217042a067c3a1c18104251c8e391895f079e25da391c3cd1f811c86280850312e1085e3558663042e41bc389cead1f2d1aae1098215017602d40408f968cc742740cfc19f15323e5a30fc49f094e23aa30ed03712c516b639782b90e61162e23183a48a0f12ec18c41ab83561d5227dc4f307b6275a209c61f1cb50b5e279849f06d102f61628fa505ae02f41c143f38bbe0b841bf43ef98ae2faa1d2c4b7187d0da628384b707de0c621b3c74317ce1da45a142c7985a41f2150c70507a61cd214fcef3013e3e5a14bc369219508ce28b82130eca3ab4119419b83363e5a133cf1120cd06be03c809082573cc482c407988d202bc207829701a601e40c38181015e04ac1f480bf221904ae14b80d302fe0a7c27c8c451c96193420c862102fe0a7c219826702562e5450d83b3035d04ae1d282b916cd01e614b80d3015e0a841f281590256156462c821100f21872150c297015e289c2148ee907e62e041508412852f146c05784fb0b16311432686210006161c5c087bf093e16b4331853b052a0a5c86d817f0302061c16383672245198e0398e4f188600222d6c07307d6300c61581268b1701cc2ac8e4502b2351a2c3c3eb017e417227dc0af00ea311432680af00062b242e9851b0e9a1db450c87131d3a3c12163cc0119020b1a201c54105390fce28d8b490f710a8662286530ace193476284f9207902be057809083c308fc3d840af88d202ba0b4c2cb053502be20180af09f205a460d82b10006078414d85fb188a193432984af0a92126427982a1085a3cac4f942a1a26e1c8214dc5591c8e2ffa0f0c403015e05a46228653095e15240f08c450c9a126427986811e5616b20f0c403015e05a46228653095e15244084169880602bc40788330006311432685591c8a391c14d8e9f02d203c44fc416997ba2aec5c683dd1c7d02be622864b10de) (q (ReplayFast.packedGroup 6 0x155c76f87eb087e08440928e64805304e429d850f071231da012c5f101f202ca008c215002200940158ddf0052362404f8de300a200d46518d1d005e26846a74035a192408a019c2c50f6100a66f280331b4600a46e68e730ae6055c0158ddf00523e846f140338c320c54008402b805600cc68e402b9bc600ac6a7824f005f00a4184904d0aee1304042801107ee0d4a015c0291bc600cc68e808f0612011c0128de300ee00441fb808f061200ba012c01107ee00a408280251a9e00e408f811d1b66368c096802b1bbe378c04981550b5e15c47d080551a3900ae01590951a3900ae0128d4f023e36cc08e8da3025a00441fb8029020a378c04981550b5e15c40158f42805f0c9c1a9402b8612378a012c02f1a3a009408280291bc600ac6f183091a3900ae127802a805f00bc6ef8033808201fa017c10502ae00a41988de080574134042806c802337946f18011020a3b3468e802b1b6604cc2f6402b8022378c1ff80290232368c03787d68023378c0158ddf0082004401780331b66397c6c48035008a0c4468e404585f200a40224035805216446e68034808b023c2b68052806704cc6f1809307fe00ac6ef801105f200a47668d1d008a02240728353064e16246a7805f004a4134027856d04fa00cc3284089812600a4023c5b90c0100ae6f180291bca0ffc0238db31d9a34747d0802b0aee041426080510359011e0238de280df0ef46f040479d9a3474023815c80a30c9c19a80771a9d011e0148105023e16646a7403383ee082c6ee401180a2379400883ff1bc5004601480111bbe0c0c3cf4011808200bc65285b5054e0b7c19380331b4601bc00e809f1b12004420e8d451fb6143458c4011854e00a417b8de1070a379402383bd0b26004419181b5091101be020806f0b6900ce017803280df0a9c72a4033808216d405082a714720104061402f805e378c01982fb060e0c246ef8de71a3a0ddc1bc808a8067378c0178de507fe00ca028c0571a3900d630c8da2806700a43cf402f9bc600bc0198ddf00520c4c68e8fa10aee130401a808d1bc100ce187802f805e00cc02882cf05e2312c8288de680a3378c0148ddf1bc20ca43d7803587fe3792019c5fb005f00a43e58de48053378c0148ec700520bcc6d980351ad63b9401c811f20ca347401780331912397c14d815c805f00a41798db3194a0144832811f067e0d0464c4029805200bc019c83b1a3900be01790951bbd00a601990231ad600d401480d080a303a46b54033805e377c01980cf1db2005c6b580e900fe347201ac0e91a3900ce01982f31b660a3c2d340339bba00cc2618de8806700bc6ef90951a9e34740128d1d00a23792017c02f05f20bfc02e8d1c805f353c01780331a3a081c0db812b00dd00ce0178d1d1bba353c12983350c02059c6f4402f9a9e015401a80331ba235ac65a8de708560cd401780890bde0dc415e4089866a02241798db30af618042f58353020a0fdc0ae42f385e6039c6b542f381d6055e7668d1c809f10140758157009d094e2b89058849f0cbc6f0424389e6127c192422b8a1209ac25b857c842f12d42998537049e30f42c184d50cea2fea0f3c533096a079c7a941ff847a20f20edcc451aca09a432686550282174c2c283c3050207d4076825303b507c610e809083a71064299853719f6136461e41cf84723afa09ec1f5027905de72881b281e7144411c82a3042d01262868526806f090c179403189d200c40c4906a806314fc0f88031087a074c205403183e2153407f8c7b09d2138c27584ad0f3200dc82780490062077a024c17703fe01240db81cf0456087c12384c31d6a03cc4bf41f189d233dc2a684ad03120774602813d006e00c2064c0c903e116f63af85bc8a9b01cc25681891ef221ec22282cd0006082a203c54d080d1e9682883008f430fa405f91048f37330c83a4799888a14f4277478596ee39345be477998421d9a3b1c46900251c760048663800609d2313c50d1e9d1836001855a8bfb40cc85145dd8312036a2e8c2390009173633182148adf05fc069445f84de30f21eac46919c10e9624b84691f050e8e002852887071ea449542db89ce0b6a1bac003047d0dae499826912390d262a0834884871c74121814916010c2e623838c84e70e8c39840e181c2038c68d41eb893e27020f1cff7172507463bf8002836313d4850419589ea3c020b8c2cf1639040e43585cd181501360d8872d009a24f4081852d0736143c49c4103809a24f4081893902e2322c0e882a306c2150c1bd837d09022cb47558195013e443a0e8c72d037b0e9c49b417188ee05c20d8c85f009b01340b841959a261cb2026c135128e44a40ca804d189a015c3968ed91a2506564a3804d1916089c6de912906c2432479a9049090d01360268171928a250425b8dbe809b01343dd8947026b1434185404d998a0132081c39b0e59023619481ac804f282401380dd01ce341a013ca0919fe3402010c38f0e65003e1d2873e800b000c06c8003047e00140078021083a11dc09a82188043003c001823f013600140138633011a14341c180430042063c040817508bd02361f485250a8e18cc7208f6106c60d9402182e10682040a013c003047e0014286808d182a009c126809b001e065429381c70a8626f40b84195800608fc002850d1d06009e001823f0a4a) (ReplayFast.packedGroup 6 0x2bc0d6864d0c42089c27c899b1902306c0bf82b107f643241f385fb104106ce4cf81b308d231120d9c1b30c9a38e44244135847a0852088c11102a2051c4c48811023e259c09a8c1712e504d608f8967036a331c337859704d6142c48d411f823e04d20dec3ab009906d60da897307e225fa0dac111028e20440a88c17131104461228973036a04444c441b5848a25cc0da8967023f0eb44cf83ab023e01320dac27d043a423c2aa81bc822306d44b3811104963a4c4084245848a0e6c4c4424592fe0fc474b839f072a097c130804d12ce23ac40880bf029507de2d48e8f216506f6048899e836b0e9c4c441ab9f5604d61ca8972808f096c023404f809e14a208fc11f13121c1c30d8967026a00ac32f41358c36265c2878e8308c200a44c8826b0cda19d431085852152255c1f18fd5028230644cd88eb095e171208fc73f0222092c4088e93074e259a088c3ed12fd013e11c861b1dbe0012026c1f70006247c088893f023e05fc4a281ab11e63d642828135000a013476f84611df6250a026c04d035604d40028e93009e1cb209ac04d026a339c49b41358e5a0db402781f7023e05fc0888945127e000c48f81ab1eb240dc09a89408357251408f817f022224fc02681f70a223bdc11c8f7f049a24dc27080ab017602d404b894118120d640da86ab0eb224d41ed81ab128506d60fb8239009a3bdc3968cc5009d047e4a281f71f3e047c49a8111127e23cc001891f12863dcc25a866d1d8a0cac7f4411f823e2364088804d03ee3e7c47985050006247c7ac893f21e206945bf8942823f07dc7cf88f30006247c12f81f907ea250a088c003123e07dc0da8f9f128a23cc0de89410222236408f81db84be08aa088c1f7009a06d47cf88f3128a040449b8003123e04442a684ad126a0f6c2508869121106d60fb804d0202000c48f8111031223640da81db08c210ec23b8945023e083466090010e46180c32141db830a01340da91230006247c0c488d904be07dc08089370222350449a83db09520efc2c2811f210506d60c488d903ee01340808239000a06d476f8723128a000c48f81111eb2304a0dac1f7047206f44a088f303122364001891f08c2059c4a24111809a07dc27984f5127e24dc080cb1d0c66339c21e8244809b0404479804d1f3e07da080c003123e2004080893d029a07dc282826b036a24dc0ed89390a1e0d8408889e514621794269830a83b72004080893d0006247c439824a836b000c48f8801020224f40a683d909ea07a4088c003123e09ac10e8801020224f40a6826103ee2514387849f037a24fa080c72d020224dc1f081f70006155420641018006200448f80ad127604044798111121104067fe81f6809b013408090f9127d04060c489d2809b000c40081f7036a118408081db126e0134122c2390422001410bc65d0a8604e2026c1f71cf2057c02641018006040448f41db8006247c0da84611002292c2f181f713ca014c47941b58006247c40081010006247c400826102fe06d40c4893f1286076c7cd41b5928a06d43d341f7928e074c49a8003123e250c24d81f7100209841ef914483ef074c49a89430936251c2348003012207dc0bf81ad0c9a1884640893f0bba047c7c1894483ef074c4a1894708d2036c49f84f9183618cc60f41d38006251c0e9886511b2251408f81f683a7247c10b880104c2251c2ee81d3127d085e4a38217095e153449f81af044e06b432989450a92250a10bc8d9128e047c234894503ef128c7c1894283a7000c2148ca7128e251424f8cef03a620040edc3d31275074e484891f188a19542c281db023e3ca20dec477037a411c2a0813908ee14340de90470a820e8a0dec8f30a0a25140da80030312247c08f88d904d640320dac4b51285025604a85bc835b089c622419f883631220b3c509096e09ac1f7415784de02120aacc450c9a17841228cee82670b2c8478eb1069104b639288ed076a2362095c4af21b626840ef411f928a283c48f408d84c6023208cc47720d901ae0298e9b047201ac23b853b007e084a07cc4c91ff218fa076c4190b7503963368b14805311f4014404988ee0122059c8cf116e0c6c44940a1893a33ba047c41f088902361ef84a90639022e16a82cb090502262fb8f91185102160d38217021901fe0a587430fe501be2348c1a80db069c0e9406b8472189c0cf40538a223e12015c02b077501461f189ae808f106c25d8046809f06f449e4047893a069c107845e808b0bc401c80ef012e00fa01cc81901b600a45bd8039133a267c4ac88ed05e2266402284470a8a42044b4877118c6157c48e825b03290116014881901b60bc44cc8039059e25a44ac83db056226744cf84b3083623b44c080470ee20d74567806700d2318c07686350c7618e430485850ac60dcc19b80ab1316048c2078141191e24ca01cc0291032036c035906b095a0ac416982cf083a266401c80450e1241f2023cb7b133a267c4ac877109660b9c245404580ce2dec0d2899d133e25644b48f6307b618e42b18771067500e62568bd11df100d62008e30805f0ba4728402b896e12d44ca402980523e1c09c85571e8900a617881390aae312c76f823904ea00a4419908902c6441c6e340298272155c625823904ea150476f802b06220b3416982b51a96084401485208057312c11c85430a82))) (q (q (ReplayFast.packedGroup 6 0x2cfc1ea81990e4907661588f6081cb0444010800f0e721cbc16a873d01ca1cdc12982df017e0a3c86f81d908f61cea16fc06b001e1ce424f84f3063a165439885ad167a39d4026861b0e75039639782df0e7a044439582d500d6003c39c874b0cda039411c8f730e4d0396035800f0e72044424f84f30e5e1cf41eb831d0b2a0b5401080e50e663a4c3988e7708c2312a072c06b001e1ce4088872f0e7a1d2c07242df85aa044401082d7047a3eac673883685ab003c39c8111093e01ac279874108de3114327901f0e69094e1e88734804300cc398811104a60b5439b82df1f56008216fc2d521121cac088800f0e72127c019827b0e0a13cc16f81e90e4d0b7e08882d50e6e003c39c849f0e0a01ac019873120a6178c84481630e56094c13d84f304720e3c2d88c8f19161ccc132872504663b3c10981811a990b56088825305aa0b5c3954253801e1ce424f803304f601ac129874085af15640078739047a07fc39d863102fe123216ac00f0e72044424f803304f61cc403582a10e82155416a850d0c36013415b82bd09e60d542ba8e6d187205fc26d8c5304310b56019827b02220a843a0800f0e72127c03584f30e7603cc3348726857b118474142a1801e1ce424f806b04a711bc67740338e0a003c39c84f300660134001872b04a611cc622864f0222127c1508bf884a700cc001872b0e0a1d0415e82530eb61cdc84483d9009a01ac007873909e6044424f847106a216c42038c3e84a7094c3a042bd8472094e393803300061cac382806b001e1ce42798111093e09ac518873707c215543c44033854200cc1298741047a08e43938111001e1ce424f872b0e0a01ac279846d03d21cec30d908884a70a84035800f0e7202bc1138cef049f127c08840338542003c39c824f0e8202bc1138032849f094c506824e84a701ac0078739189639e473087330e6e044416b873a849f01ac007873909e611ec08881eb0e7500ce1508c450c9a13e4035800f0e723c6c78384a50e4a00cc397406b801e1ce429a806b0e62094c3a082d5188a1934310824f056b3d8405f8dec84a70af4035873104a61c141f4863319ce02fc753823d04ce1cac0a1874484a70b7c397800f0e720ad413087330e5607fc129873a85bf0af4035873105963d84127c70504ba1ca2035c00f0e72093c16a874100d61cac0ff873b08c6044216ac00f0e720b4e2378110849f0af40078739049e1d04169872f07261ccc622864d0c4242a4178873a85a70b4c392825b0e510b4e1278741095e003c39c8111229e1cf2127c24f001e1ce47d5823b03fe08f439987270e761c841ad8729041e283429842cd8c42016e1db90e90865003e02d800f057b000c127c72b00d70964394405b801e01ac088805b0e821774392826304be1c1439581590ab21cf423485c881070f942d1405b88fa003c7ba872b04c2097c38287090e49003e041800f0e66016c3a0806b07261cc4051d07f059e2ffc05183631ca2036a041c05b0e8204442ee80030ef60e9439e405b80b61cbc812806a80b701ac0888555001e1ccc250805b0e6213d41c883db009a0cb430d847d0cda1cec73c8527096e1444393865f049d016e03581110942140c339804d069a016c041873b0537143423b8e8280b70fc439a400f80d60444007870d21320134397834d0942016c3a08edf08c211dc39d82030e5209bc3b2872680b701ac86482c921321cbc7f9870d00b60134626811101b611d421e8437188a06743298ca90ace144c0be873a801f003c398829b057a1cbc1ed91450e810af639e800f0e8211a4035829b02223bb467783a50ec609ec0fa82650a9a21d43bd429b8e820444251829a801f1cc427a8111057a003c24b873c857b1cc41e78734801f01ac014804d0222003c1a690250e5d003e0358edf08ee1cec230800e856b098415e42738e4a1cf4394825b034e043426e864480d71cdc035873100421cdc15a8029009a01ac13941018ce6040215ecfab0e5501ae15a8673009a1cdc1cb873321321cbc08884a107ae1e3403581011f561c9c382872b2112058c130826b192216c215ac737056a273c1d7804d2102151439a8c5d0e760fb415e866d1c9a044215ec2b50e6e1d0427885dd16221c143928f490e790ad65a2874085371774392428f8e7a094c399811108c60c9c20b84b3051e1cdc5198c7306361cd2147d0c905622a2c39a425382221cd41e8835f07e23a04726866d0c4217841e08e5a849f08f4395424b84721dda0e4c1510bf9044609a893100fe04444814135826a267c7d581c912e501fe0e4807f12e500fe01f841d1f2501fe09a899f0a2208e403f89890a563e7c29d85431efe09144b383a70e7d09161b08e690f6d072603f898907361cfa09acb2300ff01fc09a409985f202620dfc2cf0ee902f61f480bc836b0f6c3aa41b387d228aa08bc25f022d06ae24c81be823f125c81f41178946072203fc07f1ffa06cc39f407f80fe24c408b81ab12ce1cfc08f8903036a1d6c4cf41b5964a06ae6738117822e04d6481807f12620446088873e822f08e44cf8b250472305c590899e80ff103c39f88110ab206cc09a80ab1f5608f40ff8003132e08ec73c86310a56215c230847d02fe00b427381ab0b3a26444b3841700fe3a7c475861f223e255c21783df022d06ce4cf90f5133e44e44cf81b31322) (ReplayFast.packedGroup 6 0xdec16482f50306016404b4135826a05a416482cf02da14ec1518049030700241148ea482db05a4146813482d305a432e8361165a145c0e782451f3d05a609a851706c215142a1853f07ce0fa42938c6f055239c40aac4270c2e04ee00c82c6826b184c2a18e9a823f0b0433340eb817a0a5a070c5b7061901be070806e817b005c00f801d0a2e1e5a05bc02d012d028e23e8a1e80df343c0758d86804308f42ab82a3004214bc001847d0c6205fc09a848d00de25bc29584b708c213dc05182650aa219bc2cd84510836263a051c557054608ec42b883d0342365c1c3822080df18c40bf80210aae04d4246852f000611f411d88fc806730bc1968c5e8043155c2978461107a0084001863108fa05fc0198b9900de32045d0406f806620f401085570a5e2e8c230852b09ee188408f8ba08067155c847883d130a00cc1cd800e80430084019c557054620f44b8402186da31542ab852f08c220f41ad80030c6211f40bf838f00662f8c5f48021135601bc5ba4033907a00cc2ab852f000611f44c640338aae20f4297846118aa18c40bf835b093e00cc03783950f6501be15c8f99036900ce41e838f06da00841ca87e48043155c297800308fa14ac271840f086a360a009c01308d2146c863806f006600842a58b110bba0ea42d9849d10a9008605190c70042036c1f08033162217740c2818d221a14d42348211223e205c25a85591e95028e86380210066004c2348cef092e04ec1678bff06ca17744e18f38804300cc037801308d2008467784971619008603786572252431c0518b1b1fde0082051c469218e01bc01980a302b2195c894882702d20fec0c081e2814715642e48b0c8067431c2659157225201bc051803280df004c234806f016e02f41d08cef093e2f1205ec42908d2418467740b780de455c89481bb0996431c00984690a6a02dc1d0835f104a15ac0aa8780816f14d42348c450c9a188405b8af504c20ad445440b78a6a06bc2348249056a078c454818104c627da037c0bd036e431c05b83e100de10640d7821d002611a4278871909f2311425a82991f86193432587630c423b140d5813f04fe05b477040bd80de004c2e084690026431c03780b707c2126467780bd07423ffc3a840bd88d213c427c8c45096a19343258763135a188412081aa816f01bc009851b016e17042d940b780de106424c801308d213e46229145096a3f0c60d864d0ca602dc3e58ec50ace2cfc19981ec816f0ea412e877c80df106424c81af218e11a403784f91c9605fc319824910b101be24c8013228900ce5df83a10fd9004e05b820903160f440198013017a0e845ab8f61056213e403740bd88d21ed43d584fd03b2306a05bc033002607640c18013006608247f79129076a0e740d780bd085214cc28d8c710f9e02dc28a9100841300cc0c1801304123fbc5888954841300cc0098b1103160f4431e418b8316004c23484f90a3a19343108033037618dc64041bb975e0e843ee418b8066004c5888bab07421f62019c7bd07a2082401983cb0a361f0485a8ba680673fc423490ef06de3fea009c46904f6004c16a839300660b5427e851d0c9a188464084190a361f4c1e5868109fe1714257881e80672e341e9889c8027004c1d08032802714dc0c5828507a6004c1da81ba80271ba4375801317610a160c5827b030611a445183d10cca0a1484b8133115612bc8a7427b84f60b5416f88a3114e0f4416b866485bf0b541ef83d316a20b5c5d542d58fde225213dc2d507420e7413d83d30f7a0f4c29b82df05ae1bcc37a801317a90b7e1e983df0f5909ee38b827b07a21c4438d82d7858a401c1b2817685ab062c1d087dd07a61c7a0c5c8a907a62eba0c1c1831eae1c8c0c582d507422ea41e88ac903d90b5639187d707a22b243d7418b8a360f347ad4183830611a456888b3096a10b20c1c53707f20b5c16a87230a360b7c74880db0306062c13385ce85bf0b7c5e687230a66106431b83d485bf0b541fc8723079611a42a68073095e0b9c59883470f062ee216ac46919da0fe416a82df1226174c173872317522ee41dc8e9d2026299458f8af085cf0e843e542df87f214dc16bc8b3115e1e1c1e9839d0de21bbc009876685ab3f244fe42bd997e394a150c25921890a3e46d81f9124100f6287909b00d600f4240427389e616fa129c47d0e1107961ed8a2283c70f848a3914280b7129431083db0572016a0ddc7c907a61c520ccc1891f3d025676480088027125c2348c4509f212d41d291450ca6444c0098ad103ca0f7c2b38095098d01b61378f6480d7139c1b085d10a55008605f814b1441003e0dd874104a618c401081bb0e82094c7cf8727033201b408880e5001e1ce424f806b09e61cac39e81e3077e1c942c1875684a70664036800f0e7201ac0bf8f9b0e7906ee0cc82a1022106660cc8737079a1cd2036c111001e1ce4237874108c61cec0ff872b08e2013423081990e6e039424f802100d613cc39e8eed00da161c391832d0cda3c0c7b987331f0e1c9a036c73d1dda0444007873908de1d04231873b03fe1cac24f84f30e4a1ca4134806d04e50666088800f0e7206640dd8463057a143439d41bb8222066416b872b01ca003c39c80210e521cf47768b3f04d21c9403681ba8333003c39c873d08320394088849f00421d042378eed09f2)) (q (ReplayFast.packedGroup 6 0x158c31d85810abe01f409a811f00161b5437c80010fa21b7a005c11b0d4e155408a86390af2052476286410c76160c29c810500fa04d408f806100ca0f4c31183c9078e134409d83e1037e01540248939001a002c0be86a082771b443738261092e0c9208ac6a70aaa019403181150292124c09d80490d41052603080650dee188c84786e4827701940318148822b01940318e87022a04ec0a4c48f227504ee08f86db0dee1bfc13083d304861c0a08ac6150b06047c0308063022a1b6c08ec9a90d950456353806500c6124c08a411b820a01f403280630d1e046c308855f0d26123c34a411b8d4e155403e868d026a0184032862307921a24345810b87c20152082c07d023e018403281050d0e1a34305810b0c221a142af86a700fa066434886290d25041608f806100ca041413086d50c1618442af86db0d4e047c03280630c52124c36c811582321a82082c3d9023e0184032805f020a1b5430586150b02044c0a4867a820b0f64353806100ca018c316814d0b42158474385e90c1604140cc86f519921bda082c105050504362798794804b13cc675400d80c2018c36689a90db9002e00586a700fa04d408f86cf086a1b5a005c06500c6123c31d85830d4e01f409a80611352244c21a86c48003125c006800b00020184032805f00c609841ef81a3032a0ce4664811502260d340a38025057501f6353811f02aa01f2085c26b00c20194305860f2031041613586bc80fb01f411c807d00c2019402f8d5702de36a203ec10b00ca09d40ce807d0d5a1ae413586cd03f208146fd407d8216067413a806100ca017c03189a904d2175c2c18dab1ab233740c98675023a046c6b88dc100fa3a540c5813a80fb018403189a90bb215e4032807d0d7e182c35e407d80c2018c4d485d90af2175c0c985d50b2e09a408280650a0a01f435980b18c161ac203ec20f00fa000402f8063022e043439183fd06da02c2086c10d0e05067603080650d5e1b0c36b86bb04b6308c2ec85790c161b520c5c1170d8104ee030806302761ab20c1c05f00c61c0c08b86da82df04747bf4169896e0442085c10b00be01940318d51186632da0afc21103a9042e0c1807300c20194031810b0de21bec0b7848f07e205a431c410b80ca042c0af41838dfa018403280630dba1b3437c8e89135105ce36a89a90d8d042e030806500be192408585f920161bda0b7c0610dc21bec37e83c50de105a62bc86ed0c463a4c4af415f8dc6113436f41558aaa3fb209dc6a90a0a154a09ac0ff18f5047e01086a68217019402f80630c9219642474109975a3862083c035049503f671a84312055033e12c890c8153033c0838079163e03f40838079035a19343108227019e02a425381b7085213c41fd817f1dfe10cc1588003205208dc822810901160a7a084c829111a40c445d40fd820e033c05480fd000617ec1d44107815203f405781ad0c9a1ffc2328dd481fb033c27c84a7017e08640bf82d30a3a193431081d90865033e07e80790812033a07ec1af019e097c25f40cf844e1c8c05ec4a719dd02a608280af094e02a4131822702fe33bc08283d90492422449481ad0caa1614647811081530414057822704c6129c0e183d9188a19343108c81130d01de749810a8087010c02090a500ee3a4c864816280ef00d411f80430082429403b8e93006a4324054407780ee35240218e93008200d46dc8dbb065e02f46dd90a505f636da05ec93f015e2c4a021cc4d00ee3a4c02080350cce21ac07e827902be0a9c170804307f628940848dc3118101de7498077006a3ed2054c0e1015e22e202ad12b0082168c853404185e202f40c0805505822c2c167804106c2185c16880231d260e2c07f80a8817b08641788e9300aa0b3c02085fb06c20fec18780bd0a1e149c2a0813a817b41445fa81071c5d015633386130a86015405e802d05e219fc23f8316817b084415140558c26150c01a8361017a047c1518c67019e015208fc035099e02f61788667004227c423f8b6e80ab08fc287838c808300d429f8613001209d40108ea905e20c443dc403586c2145c0b480350082022c05e84e919360bc428b8ead108a010c066805502d902f601a81690082022c28b836105e228f2045c51706c2184c29f82f105d2185a020c2f5006a05a409a851706c201040458a3c80831e8417a803502d204d428b83610006022c6378a3d082a432405e816302fe0d5c24180411b7902f61b0851702d200d417a8135011628f4480408b86ae120c126819c8083038445c89b707a900d67498035011609242fd836107f602f41bd8b2d0562084c0aa8041023d055628b800904520e3208fc1350bf605a4637841517ea11fc828844313de38bc4388c39145d02f601a808b0bf6145c1b085450a7e04ea045c5fb02d2145c1b0865d023e199c79f8e410a8a14fc16880eb221e055201ac219006a14f4257854502d2145c1b082ad1e3e0dea01acdd3006a022c7328c6e811701640b4813502e501061b080bd181100d60b481350a2e0d840668183008201640b682a918120b840118c2d21e207740b7800306ae022c18a80351316074c43f870b0fae1f943f188610fcd060e1b081830a7e0dea0c1c7a1219204d428b836102761834895413b827628da0b6c0971d8200220b4c8cb02d22a9c63741698a7e42042748cf506c2) (ReplayFast.packedGroup 6 0x1da43eb413399662d1c1ef889682570284084c003002e044447c892700d20fd44be40238212008c050811111c2128c8a241098212008c232860701be045a084d133021202848a241099e72008e09581330046127c0d686550b0a2af408488b520aa1f7a099c12b01421d3c01181ad0c9a18841138133027f0fec0bf8c81202104ce09580a10e9e0f2c30380f7002d008e09580170bba0284011874f079644c42a780f7859603da011c5dd11622ae409581ad0caa16140118afb20aa1f62095c5dd015e25e2084c49f00462bf206fc133212d0286403825d1221022e234825b0141008e1248189030208dc8148d5501be008c08484e5063e0aac00b80c301161c4a084c2490302355406f8023021208dc8148249016e3092084c249030206245b8823b049205fc11b8d55092a271c828847f035a387466b864d02a6345c31081091c321de409540df8492062411d8181046e40a46aa8495013e02e45b8802d012e054c4e39061044e037c68b87be81bf07ec816845702ba037a09dc81d111504de27984f5132625a409ac02f002d00f62e88525007904b67d98016825712ec25b8bec8243051c0fb411f988220ba000c4b70a020c746178273187e0c642cd8641027e114c26481ef000104760fc90168237118c0b341178006005c048411586960132089c3d30659043e1548346819704dc065410b88c6105c0d686530aba31a2047c2c9011d03461f18031142100060008eb8819b0004759409d8426107423c80cd087e14f428a82eb013a3942066c479012a0b3c1788e610321029e1ca800e813b3f6c10a409588f201140094017802e013202ecfbb0431005e02e809d014e005c1538eab012a042a00bc2a71d5602546568003002e03347f58277046a08c422e8239180e2e9a066c2a7195a000c13b82f5210d02566568003012e025413b8234814f01741538cad0006033406880a709de09dc00440d19d5603441c4816d18d90336276805d054e03347f580d1083a005c04f83f30609033602e809d019a13a4153810b995a042a04ec05d054e32b40018019003a0274274842502f2191c0ba817b05ee17d43198277006a3274102822d04720704096409d803a3aac1538cad013a03441c4816d09dd0276001809d021e044c1f48e93017e0df47f5827705b5044e001815a821f007400c82a71ed20b8c728810f022604ac0a14113854e007400c82e31ca23da4255821921fa3b940908344821f43f42a68206813b003c00c82a7195a000c6898edb004e13bc80e821106ee43f4171809d0a9a083204ec00f1a26009c1088019054e32b476d84ef06ee0b8c06d8239203a0074001809d025606e204ec00f013a3602085c023181641ca02ec05d038e043c089800902160ab2087c10f0227000c13b410f995a043c17b805d0012071c22d84551acd043e087823902260bd42424113a2c2071a087c21b05fa025c087811309020bdc01f8f9e82270bf404b8cad1ce2115422d8eef1de60e24068410f85fa025c6568003090a121c20e845b01ea3bbc1068d23147205dc0dc410b8a22116424241058e6a0ec44bb40b388ce25ea058c94d0572257203ecbd30c362f22034cf8911c10186251814d20f60182031ca5911f100be03180b9005e0d8c1b08e511d0a09445fa81d680c719ac1678219031a06146be854518ba2664280917102e238f4614844f1afe2e5c7978a1717ea38b40318d791abe0c6408780b2805f0b3c5ff802f13020fb44c5402f8172030432382cf00d200bc4434069859e030432380691ca2221a034c2cf17fe05c4797917105d6266403485010cb6285c5fa8cf905220c62034c2cf17fe084416c406380d230ea030c5e3191d017e27a85f280ab374c319818104cd003624e8fd280030034000805f04fa024402a800100be09f4048806100c606b432685d302390036000805f04fa024400686ff035a19342c781830bba1ad2006c00100be09f4048807d0002017c13e8091035a19342e9800c80cb125c196405f8002017c032851d08d20002032c4f90001017e34d864d1d8a019489d86cd00021934058858f00be018c2ee824902fe1adc12d81cb093a1c0a058c0010bba174c366810501621aa2082c06100c6096c12a820f0d8102c6030806304ad01963268ec500ca018c24786a280fb0004032806319b606b202ac1ad0c5e18a2000c11f0d3601f4000805504c2018402f8679028e02c435489e50bc6163408983d30d6102c6000807d0d4e08e4058875b0d6502c6000807d00aa0184032862d0b423a1c058407d80aa01f40a3867680fb0154130806100be01f408983d30d3d01f62b085e900fa1a5c4f2805480fb015413080010d4e01f408f806100be018c288811103f2045c10681930bce0a0413282390822369202ac07d0d05012611c8d8280030414353811f00c2019408d80010dae1bc41e9805512be01242d285a10b2e3a1c1e483c719721bb426b84df0a1e00d41c686bf018a1982024c1050002046c37883d3023e1b5c130806100be012408940558de2047c36b826100c2019402f835d088201260a3867c8017051c00740018d4e155408d806100ca018c08a863b0c72160c2bc81490002002c1e986230792012413084911992125c38040498d4e155403e8135023e1b4408586d28017047c030806302e5000608d86a70aaa045431c85790292)))) (q (q (ReplayFast.packedGroup 6 0x107423b811900523c54470806912ba253479c825f0361019603588f880c701ac47c806304fa25ec0888c85096e19c42b3806f00ca076c470406f801a008c2a6870904a625342308c5b009901ae0068239002e01ac86a806280d7008c0068f7f016a08e400b8f9f0a221c4c04e806392f201564be8023001a01ac288842900aa3e7c0c381cf1dee08e403782e512ba253411c82b9025a1d6c70a84b504020e9c6ed405580aa23e4011800d085209f42888ef71f3e3dfc11c80bb0d56073c031820d00ca171c0408cc520b61c8c13282bd04be2382037c3eb095e01cc08781d480d723e402ac05509e60444470891112fa083c0ab40558222015424f826b0a0a13cc4be84b5185e09644884055804600340358e93017e01542e8821480d701ac0068723204a2532035c02300d60f6c4ae832708521e8402a888080d70c9c0068023022201ac4b5807d00de1184231847112f601342868e8312ee0e3c02a895c80fb008c15887a1016101be2528429122209648218c3880d70444252832700463a4c4ae80b100d60b344be866d1ee501ae4ae800d08c23b7c4bb8067874e003a031c4a7093e280a030c46b0099014e1d8804c801b260402985dd12f201844be8981001a02440d6864d0c4211a4640817f18ca008c31980b080c3260427c805308d2008c152897c80a72604088800d08d2019414c897c80a309b40a2400d801a01444c08079021606b43268621044e09240bf8c8117b901464c0800d00f210a4011897b00a60144001405393020034011897d00f206b43268621044e320459f856e80a3145411b82f10d5500364bc891100a626042348c450c9a3b142e9805114062f740d38e9d00060034539806117b5014e4c084690046014c4be898108d23114325886f0ca6159c028897711c2079c0454061846e0252029c55902b217244be40518bba2602002c017000901261a6804c807b0adc026403189e611b2011c155004200c40118155100e0124028805309e6186c01e88f9124e23844bb826b094e28c2029c06114e10146018897900a60124050860700a1014e031802309ce3a7c024803d00620284032805315f62f545e9822b14e1014e024805280c70554024803d0062018c293846100ce044449388f912f6046c470406793fe2bec5ea8bd302ce29c2031c1550aaa012401880a112f211940284049807a055401882390a2208340328cc1025a01247cf8e9b0eee150c122865c807b0554011803d0c3607fc0358063116a29cc57e8bcf21620bc45d8406382aa008c01e861b03fe4224033849f02aa00f40ff80230c3601ac03384f30142249c23280630b6100f60aa802102aa01ac033803d0142014423280d9086901ae0338155006208e42888f9f02fe01ac083895d01e615540378bcf071e08cc5d8406f89c225ea035c12d02a9019e0188978807b00c401e897880c311240ff807d15f642c41788baa807b01840b5803d0142044424f84f312ee25344bd834f0b15018601e81550aaa3a6c0108053814244cc028c4f30222249c47c846d12f500f60aa80230c3605ac4a681550046186c23d80a1021a161401e880712ee014c86088f8807b07fc49340238046260401e804d12ba0eac007403d807a11840288003002e0134018880711c225e449388f9001e129c27980b3028e170c2868e8308c900f60288003041a019401e8cbf100e2384088892700c242e44bb403d80ce00c4001804d002e03640828017000a432401e8c4c80d340144bb406780a2000c1068065002e01346fc80051dbe0412032c06912fd014600780510062019402680990a1a14b40018017000a085c06c81cc80cb4584028800302b6005c0378065000a3b6410b406598960352028c03100a215042a284af214e12042e890d680a3005c028818100ce1c741088065049a01ac2a1851f0f6d01ae0018017009a00c405082a30a56151c2fb850d07960f840b18d130fb21eb45fb87da80cf00c40288065030e060471e837d06fe14fc10a8523020501960c381811c7a21e42ef40518426319c00180170a46149403580d922560864060876d087100c60958189095a00c40439171119619fc32d808f002e000c06089b906ee1ec483e837501b2148c6164031822204ac0c480230142019c018877f1032118423e875d172226645fa8bdf09ea019424b87530c82069409e84c8806304ac0338031095a04cc0288105009904ce0018017176d019e09581330286013400b800302ba0524033895c82bb1184235906d12f5019e27a80a1065a19b409581550232019c5ae8a4d190a2b72033c4f5069a0acc0f2833d03ea019c7bc4155804626020a1c023028600a44c041438292050c4ae4149892e12845af414382561dfc0998023014213d4196831d0cda18240a1847d13322ecc72683950fa9050e25688cb1e8e02ac15888a506e504ae0118981025602843398029028639fc85b8a010e4605240aa84f512b905564b5832d0cda05545e58b1517b105561b4897682931c8c5c78bb117ba2f6c3b384f50a06141a0a1c12b005219cc0a48143171e2ec41ca87de829311f411e85571cf21f1a0a1c12b0ce600a40a1892315de0e543c5414380d204ac3398133014205244ea8889168e128c4428142829301a409580a1100e1284339895d00be16140a1c67312ba13d423e90fb1e1e0a1c0a6876b0472) (q (ReplayFast.packedGroup 6 0x445b540bb80222e1a059c011156902c60088b58815f004440940a980222302050c01111a1026e0088a60813300444c5409780221a9204ac01117cd024e0088a7c8123004442d408780222472041c01112b10206008897480f700444764079802224ca037c0111209016e00888ac80a30044421401b802225a200cc01113390056157808312bd004e0e3804c802300441d9800e8023004400c8013130617740888f6d074a261a009c091022e006c08880db030a06342ee84f1035a193400988d7120e0d0c251825b12460cb41ed90b71241004e0d686550b0a045c08885dd00a200541788012802b00548a4891680a306b4325886f0ca6159c1138af9096e2fac46a401b8022006c405800f0a3601440d68fb880a3044400884f91256192c437891504d22a7a01bc3cf0019006e008892b022e09840f888fd035a193400d805512c22264829401b802213c44a88f37131d006608b8011022200644c185dd09f2238c251801b006e20240b5826308d23c6a01bc0190022260c0378b44803701545a24019801e004400c85dd0f1e00442ee8117001e010458b4019802611a408b8111001e004400c88e513c63114326864f0036202c60b8b16803700442788263011a414c4a8805512c1006606d81170036103c00c401b8ab21f4473f802b005a091a00cc4f9022e1c340078f3920c63c6c1d6913e802301440d7801b00320d8c0088023846e1ec200cc1af0046129400d80190852146c11381ad0c9a188403c807b07f605fc2178c01086610541588bff0102016c0b1803708fe36f2040c01b0046129411381ad0c9a188403d801907f605fc21982b1209501ee1f486331e4a339a03cc01b163e008c2528227035a1934310801901a605fc640842f082a30041138063119209c45634063846e016e28a80b709dd008e00d805100f22c7c011846f00a201e40d6864d0c4200641fd817f1902016c4478e3f1551016e02880790032008c23781ad0c9a188409f40518032006c214851b0022010c009402385a6311432686210032006c0088b7918ca3204158817f0f420fea00dc1af0032006c1d680e48037006c00c89488037006c00c80510022354c01181ad0c9a1884113805b081e0024124895f02fe0604640842f082a345c1cc405b819e248a028c1ad0c9e13c4871800c8037006401181ad0c9a188411384f107f605fc640801b1a860cb200dc01907f6089c0d6864d0c4205fc640853700a100660d78019022e0154008822700e2006c81481ad0c9a188415f80630c9e003402d880e80e30afc6794063990205fc10c8cf30035016e1e9805b075a259202dc793010e1fd200cc117002201540d78b3f00b601c400c801080b7004408b8055035e2cfc04084af1df200440c380198032004a028caaf113a38fc5d2401981d6030c5144011803201e40d6864d0c42089c008805b1901004603d8051003201e40d6864d0c42089c10e84290a3609248148d55046e05fc822818f194230840088175019637bc23f80631fea408a03dc051003201e40d6864d0c42089c02d8c811429016e0bf824880a302a400c80790852092483782370ab2103c8479092803301ec04982d3035e06b4329856700322fac0884019835e06b432a85850ca6159c03d80a907ee016c193811705f20b4c04980190142003c0888e3703f212e40a7835300a217fc34c80cc812701ec0d781ad0c9a3b1449781110252241a03dc019085213c408b807b07ee06bc0d6864d0e96236c02a8723013101ee02d8019022e015446e81af049e01ec006403b87d218cc05f803a80b702540d78089035a19542c286530ace193416980931246016c490409385a6044408b82f9012e236c5f58e3719a2323c049835303e604c42ff869d0199025e02d88dd1906334204ac0af0032045c04b8055012a43440d6864d09e2044c0064095822e025c02a8429012a129409d409589e2006405781ad0c9e025c08b8055012a200a04bc0970ffe025c3fc80af01421ff204bc0af035a193404b809b1baa0f7448680a1835a19542c2826919a201fa04dc0af104606b43268019085213c404cca0b0659025e0d6864d12460f7404b89a71c7e271204bc227003202f204ad01f001901ee1e7874e803300643a383ad001d006627c82d30a6a14743268621056a205a00ac5dd11cd002604a853d0012077c76380090a76087c04b807b0192112c14e40098a7a02540048ef9002a006476140099d8e025c1448008802b14fc29e8ef9002a049a04ac02d012e002414582890192112c10f408f8ab644aa045c0170135022605f86331c8243dc510408789e63c8a040c18121f901f64b8896f129613ec4ad406f82e2045a035c61b12e101560358021204a015416585fb0112425c05f806f04ea01f40e2839b0f2101f60b18dc280df09d40b1876f00de42246e2406f8f9603bc417406b80aa01bc03581af0bf63a142a5406b80d601be0378541211d01be1658bff09d60b14564805502a6078406f406b8bf628d2034c77317ea367a032c12d0495015602a83e701ed018e6aa8249046e0204779405580c601542fd89ce80c7425c7668673059617ec18b847b049501567f780de8047127c4ec400d801a008c0108926804701540118978809f14342aa804e8047008c00680630232238412f81088047008c006810100ca09ac28280630536) (ReplayFast.packedGroup 6 0xc017800906c6002c828847f01963872005c2490846018a004c0010046001a000c00b000e000c017800100060024009800f00320262009c007005e01540d9803a8013001c01a800b0a32000c017801f143a0d9463380130012185a009c0070006015401780eb0022002c087841718ce05fc828801d03c600d4007809300260c0402d825d073602ca00cc007006a0e6c089800c8027001c01a80510151002e1778002800f00e408c801b022200e40058003046e00fc04e810f096e14046aa9029000e00640698013009a30bc18c803304ca156472f86c90085006e01c800b000608dc01f846100360114012403f801600e411b80070032360a01cc11100ba021c01f826f0016001c01c810f001e000c1788eb70032034c009804d00da30bc33784f50b2e423405d403f801600e4087800f00060bc4594809a8073044425b8060803300e404381110026001c00c84b5008e00fc0208010807f002c11b824919b200fa023c111003212d401c800b000601840234041808201ea030c501010e004c003804d00f6006c037825b09ea088a021c0c30019010612d832080731efc207800a804b029c040401380161c8c03080750125001e003800b000600e404c82f10025001e0058081004a0044003811b0f7d009600d800b004a0e3c04c400780360d6c020806f000e020c0308067001601340da86050aea21bc1aa8109010e103c78580988083006c0038083001609240c48011057205fc030804d001e010c08483a7081e0262003c00d008212bc005807101f603fc0038ec71ccd01c6020804d010e02bc00d80f104ba02641f68c5080b7244c12e80a8808312bc00580030012393c03983eb008201c40ea405180a2016c2b2809080830024870829505262cd4108804080d31894124402583a2004a005c01b004a02bc03c804d1496178c086826100160a0a012c079004a0964043402580d2018403c8111004a013400d800f002e13d4196866d010e2be4087839505e20202034c08702222cfc00c80db00f201ec25a8084804b021c012807880bb12d400c402580de009402e806181060f6c00d405d841e096413a80c9009a003c11f8ccf065a16c42e5814101de14146208db4804b09d4064804d00ba0094067820d0f35009612c804d036e15340088b9f0a0a04441398025185e19a42e58583096a03f202ec27501921c8c02e854d047e07544318487194e383202ec0cf022209641fa801880af4154007404d8222125c00c40418806077a01ac05d009a00440208035017a0442021c0ed003100d6034805d00c2015c7498035047e058c0708c8b00850186020800300ed015e026804100ba00d40018487019e08341ba8df88087013402e804300ee023a026c05d008200d41ba8215213202fc0078061008202341648211012e2db40268056811b01740208035219203dc001808c812f10f410880e4811b08fc0b180e11b7501a6020800280af364407180571a61018601a804100ba0dd4109404180ba018438682f10002043c00890c90562010402a80f320a23a4c049810111410186178805d00820154079810f005e3a4c04980d30a020044279800d02d2018418c405d806a143c034836100b901a6034850f0cba199c63c853f011a040c10c408d8cce0c3c10b406980d2085c333843d043101a62878021006a0d8406080b901b2191c277405d9db20e3201ac03500ba19cc00b405d822e00d628b803506c201740608069011a092400880351d260d8428b805d018201a40808361006a145c02e8017018201a402a80cd00320bc408784f31d26024c192853900f63e8c043408d8b8e084405b4069839e171c7cf405d8a2e00d41b0865d0cce14fc02e406789ea006a030c3ed0131011e178810e8073019c00d40138002062408780190836004c00080d1095a032c01c8421001a0bb42808047088e1184228862b0aba3b14338819f02160fc4058404781a212b420785891df100e625690be8027043c242806100022f4408d80cb1af6000c07a8fd1031208dc1618039013e01a2000c00108fe414400980fb019633f2009d05108fe043c00c80cb023a01bc03d8047010d0006075801120a2004c2078111012e024c0db84f3021e09f408480008027414423f810f0022105c2798111010601ec0468e5b192e0ac400d8d7f1d9a004a046c595011a103c057411d846e387208dc0210236006c010840f001e02b4057411b87c202ac001805520fe32c40a584b0820f11848288e830a2223fc088846311f90186030811081cb385c10d80df1a650136183804c81bf0c2402640bd88e20132017c673005d028627981ea810b047413484cd09b2021204ac0170191024e08380df00aa000c00b8093001e021c057808100f20484037409381be024c03b80df020e01540014093812a006425a80bd0e4601540018017023603947eb81270125025605083d90129049e1ec80508237000c0704013862e004a008c011132501a600880688233004409b4117802204d2089c011025d00be008802e81c30044070410f80222662086c01106d5042e0088784821300443a64107802227ba082c01110e1040600885da81ef00441b340f38022285a075c011088503960088f1881bf00443ae40db80221f12069c0110521033e00881b8819b00444ef40cb80222fd2064c0111449030e0088f32817b))) (q (q (ReplayFast.packedGroup 6 0x9400180ab00463b1c04a8070804b008400340238042018c4af815100de015400b8003015603a42cf8071003a344200dc0210089000e0128021002e0444001802900fe0004040801b09c6025c004803100820e54011896312c210ac2094031804201fc018839500ca01f412c890e8063008400c80790ec238a2014c02100a200a44898111006200844af839512d900c601082590e46005c1c288fb008600c401f402980421c8c0888151074e00d40148021007209642d485e304e6258201cc021121900d6010803507362ab201ac0210392256a001c111006a009400b8055000601fc03a803900da041c02080c7072a008402a8017010a358c0fe80791ad90216010806300ea041c02a80170bee00cc1358d8a808301fc020846312dd01b66b785f71b1a038c7668d2a80730084001807f007201ba001c003004201460318013874e0142001c0210e46005c01a801309ea01b424f808503f2097c7a08f0f0005021600983a711c501b627a809911ca008439184a304be3c3c0368f40802700843918017006a257c0a88012804b00840124035804200d4012c00500fe009201ac035004200a4022c065072a018a01ac0210052005c0888a13006a128c0fc8045010a3f7411580410e463c3c27a8b84810b00a447b40458042044401a8a13002e01141ca88f4808b07e42bf83f1001900d60108029022200d404e8039872a027a01aca130052015400b81110072269428280348073044400b80551426140c01ac021003202141408dff1ada330c2be85e3008a12d425e832d103227ac1ed89da8043005c01083f70072008400c8dc3006a021c010839b0121021e0108019010e370a010c009004200d4045896c8043022c0108913001a022456d880880db054453b406980ce3f6448a405b85ea01a402b8004803b01b402d85430039004e46e88f50026065c2e1406f80c601bc46e406980d201c40368038811f239c026806f83f20442027c09305b9007676c808e802301bc008400b80160072000c04f0001027e0058164813b002c7c7409b80160a3a014c029000102660058382812f10d4000409580160e02049c00b22b902460058790811f002c092408da1b20002045d0b90001021e00581c4810b002c4d140838016422a040ce83000101fe76f800080f7002c5e3407980161d2203bd001000101d630d800080e704e400040718a4e0002037c525000101b62aa800080d7143c00040698a1a0002033c00b12550196005892480c7002c49140618016248202ec00b0ffd016e005816280b311dc000405788f6000202ac00b041901460058928809b002c496404b88fa0002023c00b120d01161088010808700040148edf130501060008edf00d500fe4b682f1130900ee005820a800f001c402403980160582019c00b002e09d2017c00b001e005c13a8f45005e366400b804b1db234d40748d72805f03740718d731d9a34d2012c1bd00a6257a002c005002100860008011006a01542e8401f801623c2003c00b1246001c00b801f12be42c447a401f802e23d40058001003e13cc491826b04c2003c0a3824f0b624094831401f8002002c0038385124609844b081110536006c7c7822b12c5006e00084ad0aaa004400281890145001e00383d30019005e00082390021001e4ad80010036001c4b08029002e23d200dc00f000e2584088895b00160004491814704c209ac2d5896308ee3b7c4af82f100a5001e0058001124613cc00d895f000e08e400788f5028e093c0f4401b80160004491814d09e610a400882390036297c00f81e88037002c491814d09e6127c00d401f99962e9200dc1e911e9004e46e84a712c10046000801b002e0084625847b1f3e00440078013003e01fc0bf8029074e008e30e89608043000400d80211f3e085405a80170a221c4c0cd809d1d160bac0af40218002006c09680210002006c07a801f0466092a010c001003e006c00b85110042008c86a85cc8047007c6c14021800204b400d401f8002006c00b80350ce60192009c001003601fc0038013130600447cf817f206e04b44c240138002001c00d8013125201fc00b8011033219cc10688e31eda1c8c65f8c12803b24b481b892a8037007c00e8007130a006c0078035074e258a00fc0011f62198c00891611a5a037c704401d803a198c22480110056383a00ec2ed0037000401080110036035c13c8da71c0e382c1de800c8037006c00880191b1e0e1c705401b800e25b400880192176382a00cc001004209e2008c00100420042009c23b000100460008f45025a00047a282650a2208bc0008ead1f3d00260058f44800f001c00580091e89001e003800b80420002003c00904ea001c004cffd0001001e10a8001001e33142fb80ef2241000e0a888fa8003001c01a8003000200bc00280f48003001c001802f022e0004067820d047e00246f940038006002c00380890007004400c8013000e015401a80090006329c243808b1c190046000800700aa004200cc00700aa00d40028001019e329c24390fe8027001c02a8035017e001410a4011802e09d2005c00b015e021c000810501d600442798093077e161402b400b800201e2004c0010129000e0d48dd300b100060038003005e004401a8001001201a40878417046e339c0698055019a024c124817f0f4900260008237000e) (ReplayFast.packedGroup 4 0x12460985690b06433407e400380020044649800f0026002c1358111000614d424a84a10b5601dc0a8894e800705a4000804b0026002c135811108c2080c07c81150092000c04d400b80260874088800100221184006805d00f6006400d800b009601648b0804d0352080c649804900c1002e010800f00c6002c02b81bc801b008403184f5008e006c897800c803700840078063093e006c03340138042004c00b803711e9004e01081110002005c00788f5002623f400dc04b0379004e00b801f002609644774013804223d423080a11cde23fc02b803c8007000402c804b011a00ac123824d193d000600780010046004c03f801a8003005c0048003004602b4088801d002e00940528033018a02ac00081231d8e039c0748d148003005c3fd87fd0a0a083c11285690b2e19d42f28cf10b5220340008082804b007400180ab01de009a00ec0030156303c00e8111004a000c3d184c5005d007600b801c804b00ec014802d0006005c00e80248053439c001401d803a01cc06a40238042000c05580231196005c088819712c2008424f806311ea243407381f70542256c03f87228047008400180ab00aa01bc011807f0052303c0124029802e0352012c0ab0049008e010806f00aa005c00180ab004601ac10c802d01aa0096074859e8047)) (q (ReplayFast.packedGroup 3 0x3c740014005800605fc000800500ae00ac0038219001e005c0198009001736740718ecd1a71001e00b889a800b003c0de80210002005c00280590012198c088800302fe001c4b28b3f009e12d43ce40058042458400b80090cc606a40078001002212040de8053002a001a001c00f0026087400c800b04d61414088800100060014006816919e240dc3378069122a165c0a080ef041e047a006c26b00ae1414230898d1df62652002c001000a0bd424040038042003c000804b000606f400340038042004c005826b043a0064000804b22c206a402c8505022200442308c930006258c48b895309ea09641ed84a100be) (ReplayFast.packedGroup 1 0x1002e000c0bf889a8003005c004800f000200cc002805b00ae45844174005801e001c019800b02d2001402a808f1b16038c7668d24800f))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok25403 : (runProg 6 (evenMask 217) (s25403,get4 s25403 0) p25403).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H4_R1_H1_R1.H2 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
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
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z669 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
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
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1448 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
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
  have Z1765 := (m.sepC 34 (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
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
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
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
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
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
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2631 := (m.upC 50 0 [54, 58, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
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
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2879 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2882 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2933 := (m.upC 56 0 [57, 58] (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
  have Z2937 := (m.upC 56 0 [57, 24] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2954 := (m.upC 56 1 [58, 60] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2958 := (m.upC 56 1 [60, 48] (by decide))
  have Z2959 := (m.upC 56 1 [60, 40] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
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
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3102 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3104 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3190 := (m.upC 61 0 [57, 29] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3979 := (m.poolC true [11, 19] [4] 0 0 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4033 := (m.poolC true [11, 52] [2] 0 0 (by decide))
  have Z4035 := (m.poolC true [11, 52] [4] 0 0 (by decide))
  have Z4051 := (m.poolC true [13, 19] [4] 0 0 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4133 := (m.poolC true [19, 28] [2] 0 0 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4145 := (m.poolC true [19, 37] [2] 0 0 (by decide))
  have Z4159 := (m.poolC true [19, 44] [4] 0 0 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4175 := (m.poolC true [19, 52] [4] 0 0 (by decide))
  have Z4181 := (m.poolC true [19, 59] [2] 0 0 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4197 := (m.poolC true [21, 28] [2] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4405 := (m.poolC true [28, 52] [2] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4589 := (m.poolC true [42, 44] [2] 0 0 (by decide))
  have Z4591 := (m.poolC true [42, 44] [4] 0 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4621 := (m.poolC true [44, 47] [2] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4625 := (m.poolC true [44, 49] [2] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5878 := (m.poolC false [5] [57, 60] 0 1 (by decide))
  have Z5898 := (m.poolC false [17] [57, 60] 0 1 (by decide))
  have Z5918 := (m.poolC false [30] [57, 60] 0 1 (by decide))
  have Z5942 := (m.poolC false [46] [57, 60] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6089 := (m.poolC false [5, 46] [57] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6329 := (m.poolC false [15, 39] [57] 0 0 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6493 := (m.poolC false [23, 27] [57] 0 0 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6497 := (m.poolC false [23, 30] [57] 0 0 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6533 := (m.poolC false [27, 30] [57] 0 0 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6577 := (m.poolC false [30, 36] [57] 0 0 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6597 := (m.poolC false [30, 54] [57] 0 0 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6684 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6705 := (m.poolC false [46, 54] [57] 0 0 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 54] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 54] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 54] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 30, 46] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [36, 46, 54] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  intro h20 h28 h44 h63 h64 h76 h84 h89 h90 h93 h94 h99 h103 h108 h109 h117 h120 h127
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := posOk (f:=f) (i:=99) ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mpr h99)
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u72 := (R u103 (R u71 Z322 71) 103)
  have u69 := (R u103 (R u71 Z326 71) 103)
  have u67 := (R u103 (R u71 Z329 71) 103)
  have u79 := (R u103 (R u71 Z331 71) 103)
  have u87 := (R u103 (R u71 Z332 71) 103)
  have u26 := (R u90 Z1288 90)
  have u35 := (R u99 Z1765 99)
  have u39 := (R u103 Z1977 103)
  have u104 := (R u103 (R u99 (R u71 Z2010 71) 99) 103)
  have u101 := (R u103 (R u99 (R u71 Z2016 71) 99) 103)
  have u111 := (R u103 (R u99 (R u71 Z2021 71) 99) 103)
  have u119 := (R u103 (R u99 (R u71 Z2022 71) 99) 103)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u122 := (R u126 (R u121 (R u90 Z2998 90) 121) 126)
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have good : Claims4 f s25403 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z4909 u20 20) u84 84),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1206,(R (R Z5288 u109 109) u117 117),Z1206,Z1206⟩,⟨(R u44 Z2461 44),(R Z5942 u111 111),(R u44 Z2461 44),(R u44 Z2461 44)⟩,⟨Z3691,(R Z7704 u119 119),Z3691,Z3691⟩⟩,⟨⟨(R u7 Z314 7),(R Z4999 u120 120),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R (R Z1628 u28 28) u64 64),Z5497,(R (R Z1628 u28 28) u64 64),(R (R Z1628 u28 28) u64 64)⟩,⟨(R (R Z2715 u84 84) u120 120),(R Z6292 u119 119),(R (R Z2715 u84 84) u120 120),(R (R Z2715 u84 84) u120 120)⟩,(R (R Z4035 u76 76) u117 117)⟩,⟨⟨(R (R (R Z650 u69 69) u93 93) u109 109),(R (R (R Z5098 u20 20) u84 84) u117 117),(R (R (R Z650 u69 69) u93 93) u109 109),(R (R (R Z650 u69 69) u93 93) u109 109)⟩,⟨(R u44 Z1832 44),Z5633,(R u44 Z1832 44),(R u44 Z1832 44)⟩,⟨(R u63 (R u57 Z3029 57) 63),Z6733,(R u63 (R u57 Z3029 57) 63),(R u63 (R u57 Z3029 57) 63)⟩,(R Z4683 u120 120)⟩,⟨⟨(R u90 Z895 90),(R (R (R Z5170 u20 20) u84 84) u109 109),(R u90 Z895 90),(R u90 Z895 90)⟩,⟨(R Z2187 u122 122),Z5754,(R Z2187 u122 122),(R Z2187 u122 122)⟩,⟨Z3382,Z7191,Z3382,Z3382⟩,(R (R (R Z4822 u76 76) u93 93) u117 117)⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4928,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1358,(R Z5424 u93 93),Z1358,Z1358⟩,⟨(R u121 Z2542 121),(R Z6028 u119 119),(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3776,(R Z7775 u119 119),Z3776,Z3776⟩⟩,⟨⟨(R u65 Z418 65),Z5019,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u1 Z1666 1),(R (R Z5529 u93 93) u120 120),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u62 Z2786 62),Z6404,(R u62 Z2786 62),(R u62 Z2786 62)⟩,(R (R Z4171 u20 20) u84 84)⟩,⟨⟨Z691,(R (R Z5116 u20 20) u84 84),Z691,Z691⟩,⟨(R Z1894 u39 39),(R Z5672 u109 109),(R Z1894 u39 39),(R Z1894 u39 39)⟩,⟨Z3104,(R Z6813 u104 104),Z3104,Z3104⟩,(R (R Z4748 u76 76) u120 120)⟩,⟨⟨(R (R Z967 u67 67) u84 84),(R Z5208 u93 93),(R (R Z967 u67 67) u84 84),(R (R Z967 u67 67) u84 84)⟩,⟨(R u44 Z2252 44),(R Z5779 u117 117),(R u44 Z2252 44),(R u44 Z2252 44)⟩,⟨Z3451,Z7298,Z3451,Z3451⟩,(R Z4843 u76 76)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4963 u120 120),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1448,(R Z5446 u109 109),Z1448,Z1448⟩,⟨(R Z2608 u122 122),Z6104,(R Z2608 u122 122),(R Z2608 u122 122)⟩,Z3827⟩,⟨⟨(R u90 Z486 90),Z5040,(R u90 Z486 90),(R u90 Z486 90)⟩,⟨Z1740,(R (R Z5569 u93 93) u120 120),Z1740,Z1740⟩,⟨Z2885,(R Z6496 u28 28),Z2885,Z2885⟩,(R Z4359 u120 120)⟩,⟨⟨Z758,(R (R Z5133 u20 20) u84 84),Z758,Z758⟩,⟨Z1969,(R (R Z5702 u117 117) u120 120),Z1969,Z1969⟩,⟨(R u126 Z3201 126),Z6892,(R u126 Z3201 126),(R u126 Z3201 126)⟩,(R (R (R Z4766 u20 20) u76 76) u84 84)⟩,⟨⟨Z1082,Z5240,Z1082,Z1082⟩,⟨(R Z2316 u61 61),(R Z5804 u120 120),(R Z2316 u61 61),(R Z2316 u61 61)⟩,⟨Z3524,(R Z7455 u101 101),Z3524,Z3524⟩,(R Z4862 u76 76)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4981,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u62 Z1516 62),Z5471,(R u62 Z1516 62),(R u62 Z1516 62)⟩,⟨Z2666,(R Z6196 u28 28),Z2666,Z2666⟩,Z3876⟩,⟨⟨(R u44 Z553 44),(R (R (R Z5065 u20 20) u84 84) u109 109),(R u44 Z553 44),(R u44 Z553 44)⟩,⟨Z1761,Z5602,Z1761,Z1761⟩,⟨(R (R u57 Z2948 57) u61 61),(R Z6584 u104 104),(R (R u57 Z2948 57) u61 61),(R (R u57 Z2948 57) u61 61)⟩,Z4527⟩,⟨⟨(R (R (R Z809 u72 72) u76 76) u79 79),(R (R Z5151 u20 20) u84 84),(R (R (R Z809 u72 72) u76 76) u79 79),(R (R (R Z809 u72 72) u76 76) u79 79)⟩,⟨(R u121 Z2112 121),(R (R Z5729 u109 109) u120 120),(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨Z3322,Z7038,Z3322,Z3322⟩,(R Z4800 u76 76)⟩,⟨⟨(R u7 Z1132 7),Z5268,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u126 Z2386 126),(R Z5843 u117 117),(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3614,(R (R Z7591 u28 28) u101 101),Z3614,Z3614⟩,(R (R Z4881 u76 76) u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),(R (R Z4914 u20 20) u84 84),(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R (R (R Z1232 u72 72) u87 87) u120 120),Z5296,(R (R (R Z1232 u72 72) u87 87) u120 120),(R (R (R Z1232 u72 72) u87 87) u120 120)⟩,⟨(R (R (R Z2501 u104 104) u108 108) u111 111),Z5968,(R (R (R Z2501 u104 104) u108 108) u111 111),(R (R (R Z2501 u104 104) u108 108) u111 111)⟩,⟨Z3710,(R (R Z7736 u28 28) u104 104),Z3710,Z3710⟩⟩,⟨⟨(R u7 Z338 7),(R Z5004 u109 109),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1637,(R Z5512 u93 93),Z1637,Z1637⟩,⟨Z2735,Z6308,Z2735,Z2735⟩,Z4083⟩,⟨⟨Z654,(R (R (R Z5103 u20 20) u84 84) u93 93),Z654,Z654⟩,⟨(R u44 Z1836 44),(R Z5643 u117 117),(R u44 Z1836 44),(R u44 Z1836 44)⟩,⟨(R u57 Z3033 57),Z6753,(R u57 Z3033 57),(R u57 Z3033 57)⟩,(R Z4736 u76 76)⟩,⟨⟨(R u90 Z908 90),(R (R (R Z5175 u20 20) u84 84) u120 120),(R u90 Z908 90),(R u90 Z908 90)⟩,⟨(R u99 Z2230 99),(R Z5761 u109 109),(R u99 Z2230 99),(R u99 Z2230 99)⟩,⟨Z3388,(R Z7217 u28 28),Z3388,Z3388⟩,(R Z4829 u76 76)⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4932,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1373,Z5432,Z1373,Z1373⟩,⟨Z2560,Z6044,Z2560,Z2560⟩,⟨Z3784,(R Z7796 u119 119),Z3784,Z3784⟩⟩,⟨⟨(R Z436 u89 89),(R Z5025 u117 117),(R Z436 u89 89),(R Z436 u89 89)⟩,⟨(R u65 Z1694 65),(R (R Z5538 u93 93) u117 117),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u62 Z2792 62),(R Z6428 u101 101),(R u62 Z2792 62),(R u62 Z2792 62)⟩,Z4195⟩,⟨⟨(R Z703 u94 94),(R (R Z5120 u20 20) u84 84),(R Z703 u94 94),(R Z703 u94 94)⟩,⟨Z1925,Z5678,Z1925,Z1925⟩,⟨(R Z3119 u122 122),(R Z6834 u104 104),(R Z3119 u122 122),(R Z3119 u122 122)⟩,(R (R (R (R Z4754 u20 20) u76 76) u84 84) u93 93)⟩,⟨⟨Z1044,(R Z5224 u93 93),Z1044,Z1044⟩,⟨(R u44 Z2256 44),(R Z5789 u109 109),(R u44 Z2256 44),(R u44 Z2256 44)⟩,⟨Z3458,(R (R Z7356 u28 28) u101 101),Z3458,Z3458⟩,(R Z4849 u76 76)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4968 u93 93),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1458,(R Z5451 u120 120),Z1458,Z1458⟩,⟨Z2613,Z6124,Z2613,Z2613⟩,Z3854⟩,⟨⟨Z514,(R Z5047 u117 117),Z514,Z514⟩,⟨Z1746,(R (R Z5578 u93 93) u120 120),Z1746,Z1746⟩,⟨(R Z2900 u64 64),(R Z6516 u104 104),(R Z2900 u64 64),(R Z2900 u64 64)⟩,(R (R Z4405 u93 93) u117 117)⟩,⟨⟨Z771,(R (R Z5138 u20 20) u84 84),Z771,Z771⟩,⟨(R Z1976 u104 104),Z5710,(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨(R u63 Z3228 63),(R Z6936 u28 28),(R u63 Z3228 63),(R u63 Z3228 63)⟩,(R Z4772 u76 76)⟩,⟨⟨Z1100,Z5247,Z1100,Z1100⟩,⟨(R Z2321 u61 61),(R Z5817 u109 109),(R Z2321 u61 61),(R Z2321 u61 61)⟩,⟨Z3572,(R Z7465 u111 111),Z3572,Z3572⟩,(R (R Z4868 u76 76) u109 109)⟩⟩,⟨⟨⟨Z267,Z4985,Z267,Z267⟩,⟨(R u63 Z1557 63),Z5476,(R u63 Z1557 63),(R u63 Z1557 63)⟩,⟨Z2671,(R Z6224 u111 111),Z2671,Z2671⟩,Z3880⟩,⟨⟨(R u44 Z561 44),(R (R (R Z5069 u20 20) u84 84) u117 117),(R u44 Z561 44),(R u44 Z561 44)⟩,⟨(R u99 Z1793 99),Z5612,(R u99 Z1793 99),(R u99 Z1793 99)⟩,⟨(R u121 Z2958 121),(R Z6628 u119 119),(R u121 Z2958 121),(R u121 Z2958 121)⟩,(R Z4589 u109 109)⟩,⟨⟨(R u1 Z817 1),(R (R Z5155 u20 20) u84 84),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u121 Z2125 121),(R Z5735 u120 120),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z3339,Z7073,Z3339,Z3339⟩,(R Z4804 u76 76)⟩,⟨⟨(R u7 Z1141 7),Z5272,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u126 Z2393 126),(R Z5854 u120 120),(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3618,(R (R Z7596 u28 28) u119 119),Z3618,Z3618⟩,(R (R Z4886 u76 76) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R (R Z4918 u20 20) u84 84) u120 120),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u90 Z1328 90),(R Z5303 u117 117),(R u90 Z1328 90),(R u90 Z1328 90)⟩,⟨(R (R (R Z2505 u104 104) u108 108) u111 111),Z5984,(R (R (R Z2505 u104 104) u108 108) u111 111),(R (R (R Z2505 u104 104) u108 108) u111 111)⟩,⟨Z3738,(R (R Z7743 u28 28) u104 104),Z3738,Z3738⟩⟩,⟨⟨(R u7 Z342 7),(R Z5009 u120 120),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1649,(R (R Z5517 u93 93) u117 117),Z1649,Z1649⟩,⟨(R Z2744 u61 61),(R Z6329 u104 104),(R Z2744 u61 61),(R Z2744 u61 61)⟩,Z4099⟩,⟨⟨Z675,(R (R (R (R Z5107 u20 20) u84 84) u93 93) u109 109),Z675,Z675⟩,⟨(R u99 Z1848 99),(R Z5659 u117 117),(R u99 Z1848 99),(R u99 Z1848 99)⟩,⟨(R u121 Z3048 121),Z6782,(R u121 Z3048 121),(R u121 Z3048 121)⟩,(R Z4740 u76 76)⟩,⟨⟨Z917,(R (R (R Z5180 u20 20) u84 84) u120 120),Z917,Z917⟩,⟨(R u44 Z2244 44),(R Z5766 u109 109),(R u44 Z2244 44),(R u44 Z2244 44)⟩,⟨Z3422,(R (R Z7252 u28 28) u104 104),Z3422,Z3422⟩,(R Z4833 u76 76)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4952 u93 93),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z1390 u89 89),Z5436,(R Z1390 u89 89),(R Z1390 u89 89)⟩,⟨Z2585,Z6060,Z2585,Z2585⟩,⟨Z3801,(R (R Z7846 u104 104) u111 111),Z3801,Z3801⟩⟩,⟨⟨Z462,(R Z5030 u109 109),Z462,Z462⟩,⟨Z1712,(R (R Z5548 u93 93) u120 120),Z1712,Z1712⟩,⟨(R (R Z2821 u117 117) u120 120),Z6452,(R (R Z2821 u117 117) u120 120),(R (R Z2821 u117 117) u120 120)⟩,(R Z4223 u109 109)⟩,⟨⟨(R u7 Z713 7),(R (R (R Z5124 u20 20) u84 84) u120 120),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1931,Z5687,Z1931,Z1931⟩,⟨(R u62 Z3190 62),(R (R Z6843 u28 28) u104 104),(R u62 Z3190 62),(R u62 Z3190 62)⟩,(R (R (R Z4758 u20 20) u76 76) u84 84)⟩,⟨⟨(R (R (R (R Z1073 u69 69) u87 87) u93 93) u117 117),(R Z5228 u93 93),(R (R (R (R Z1073 u69 69) u87 87) u93 93) u117 117),(R (R (R (R Z1073 u69 69) u87 87) u93 93) u117 117)⟩,⟨(R u44 Z2260 44),(R (R Z5793 u109 109) u120 120),(R u44 Z2260 44),(R u44 Z2260 44)⟩,⟨Z3498,(R Z7408 u111 111),Z3498,Z3498⟩,(R Z4853 u76 76)⟩⟩,⟨⟨⟨(R Z164 u20 20),(R Z4972 u93 93),(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R Z1470 u61 61),Z5458,(R Z1470 u61 61),(R Z1470 u61 61)⟩,⟨(R Z2634 u35 35),(R Z6148 u101 101),(R Z2634 u35 35),(R Z2634 u35 35)⟩,Z3861⟩,⟨⟨(R (R (R Z541 u67 67) u76 76) u79 79),(R Z5054 u120 120),(R (R (R Z541 u67 67) u76 76) u79 79),(R (R (R Z541 u67 67) u76 76) u79 79)⟩,⟨Z1753,Z5589,Z1753,Z1753⟩,⟨(R u57 Z2936 57),(R Z6536 u28 28),(R u57 Z2936 57),(R u57 Z2936 57)⟩,Z4431⟩,⟨⟨Z777,(R (R Z5142 u20 20) u84 84),Z777,Z777⟩,⟨Z2047,(R Z5717 u109 109),Z2047,Z2047⟩,⟨(R (R u63 (R Z3233 u61 61) 63) u64 64),(R Z6976 u101 101),(R (R u63 (R Z3233 u61 61) 63) u64 64),(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩,(R (R Z4776 u76 76) u109 109)⟩,⟨⟨Z1106,(R Z5254 u117 117),Z1106,Z1106⟩,⟨(R u62 Z2356 62),(R Z5821 u109 109),(R u62 Z2356 62),(R u62 Z2356 62)⟩,⟨Z3589,(R Z7491 u28 28),Z3589,Z3589⟩,(R (R Z4872 u76 76) u117 117)⟩⟩,⟨⟨⟨Z292,Z4989,Z292,Z292⟩,⟨Z1574,(R Z5482 u109 109),Z1574,Z1574⟩,⟨Z2678,Z6244,Z2678,Z2678⟩,Z3884⟩,⟨⟨Z609,(R (R Z5089 u20 20) u84 84),Z609,Z609⟩,⟨(R u99 Z1799 99),Z5618,(R u99 Z1799 99),(R u99 Z1799 99)⟩,⟨(R u62 (R u57 Z2966 57) 62),(R (R Z6672 u101 101) u119 119),(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩,(R Z4623 u109 109)⟩,⟨⟨(R u65 Z840 65),(R (R Z5160 u20 20) u84 84),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u44 Z2151 44),(R Z5740 u120 120),(R u44 Z2151 44),(R u44 Z2151 44)⟩,⟨Z3353,(R Z7139 u101 101),Z3353,Z3353⟩,(R (R Z4809 u76 76) u117 117)⟩,⟨⟨(R u7 Z1148 7),(R Z5277 u109 109),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u63 Z2413 63),(R Z5860 u120 120),(R u63 Z2413 63),(R u63 Z2413 63)⟩,⟨Z3637,(R Z7657 u111 111),Z3637,Z3637⟩,(R (R Z4894 u76 76) u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4924,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R (R (R u90 (R Z1339 u89 89) 90) u94 94) u122 122),(R Z5419 u93 93),(R (R (R u90 (R Z1339 u89 89) 90) u94 94) u122 122),(R (R (R u90 (R Z1339 u89 89) 90) u94 94) u122 122)⟩,⟨(R u57 Z2512 57),(R Z6008 u101 101),(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3756,(R (R Z7766 u28 28) u111 111),Z3756,Z3756⟩⟩,⟨⟨(R u1 Z389 1),Z5014,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R Z1654 u94 94),(R Z5523 u93 93),(R Z1654 u94 94),(R Z1654 u94 94)⟩,⟨(R u62 Z2777 62),Z6356,(R u62 Z2777 62),(R u62 Z2777 62)⟩,(R (R (R Z4133 u20 20) u84 84) u93 93)⟩,⟨⟨Z679,(R (R (R (R Z5111 u20 20) u84 84) u93 93) u117 117),Z679,Z679⟩,⟨Z1876,Z5665,Z1876,Z1876⟩,⟨(R Z3069 u127 127),(R Z6790 u111 111),(R Z3069 u127 127),(R Z3069 u127 127)⟩,(R Z4744 u76 76)⟩,⟨⟨Z943,(R (R Z5185 u20 20) u84 84),Z943,Z943⟩,⟨(R u44 Z2248 44),Z5774,(R u44 Z2248 44),(R u44 Z2248 44)⟩,⟨Z3428,(R Z7260 u104 104),Z3428,Z3428⟩,(R Z4839 u76 76)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4957,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u90 Z1424 90),Z5441,(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨Z2598,(R Z6084 u104 104),Z2598,Z2598⟩,Z3808⟩,⟨⟨(R u90 Z476 90),Z5036,(R u90 Z476 90),(R u90 Z476 90)⟩,⟨Z1729,(R (R Z5560 u93 93) u109 109),Z1729,Z1729⟩,⟨(R u63 Z2834 63),(R Z6476 u104 104),(R u63 Z2834 63),(R u63 Z2834 63)⟩,(R Z4315 u93 93)⟩,⟨⟨(R u7 Z720 7),(R (R Z5129 u20 20) u84 84),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1948,(R Z5695 u120 120),Z1948,Z1948⟩,⟨(R (R u62 (R Z3194 u61 61) 62) u64 64),(R Z6855 u119 119),(R (R u62 (R Z3194 u61 61) 62) u64 64),(R (R u62 (R Z3194 u61 61) 62) u64 64)⟩,(R (R (R Z4762 u20 20) u76 76) u84 84)⟩,⟨⟨Z1077,(R Z5233 u93 93),Z1077,Z1077⟩,⟨Z2299,(R Z5798 u117 117),Z2299,Z2299⟩,⟨Z3505,(R (R Z7447 u28 28) u101 101),Z3505,Z3505⟩,(R Z4857 u76 76)⟩⟩,⟨⟨⟨(R (R (R Z190 u67 67) u72 72) u84 84),(R (R Z4976 u93 93) u120 120),(R (R (R Z190 u67 67) u72 72) u84 84),(R (R (R Z190 u67 67) u72 72) u84 84)⟩,⟨(R u62 Z1504 62),Z5466,(R u62 Z1504 62),(R u62 Z1504 62)⟩,⟨(R u99 Z2647 99),Z6180,(R u99 Z2647 99),(R u99 Z2647 99)⟩,Z3868⟩,⟨⟨Z547,(R (R Z5061 u20 20) u84 84),Z547,Z547⟩,⟨Z1757,(R Z5594 u117 117),Z1757,Z1757⟩,⟨(R u57 Z2941 57),(R (R Z6568 u28 28) u119 119),(R u57 Z2941 57),(R u57 Z2941 57)⟩,Z4447⟩,⟨⟨Z800,(R (R Z5146 u20 20) u84 84),Z800,Z800⟩,⟨Z2083,Z5723,Z2083,Z2083⟩,⟨(R u126 Z3306 126),(R Z7003 u101 101),(R u126 Z3306 126),(R u126 Z3306 126)⟩,(R (R Z4780 u76 76) u117 117)⟩,⟨⟨(R Z1124 u94 94),Z5262,(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R u62 Z2364 62),(R (R Z5828 u109 109) u117 117),(R u62 Z2364 62),(R u62 Z2364 62)⟩,⟨Z3595,(R Z7566 u119 119),Z3595,Z3595⟩,(R (R Z4877 u76 76) u109 109)⟩⟩,⟨⟨⟨(R (R Z296 u69 69) u72 72),(R Z4994 u109 109),(R (R Z296 u69 69) u72 72),(R (R Z296 u69 69) u72 72)⟩,⟨(R (R (R Z1604 u79 79) u87 87) u127 127),Z5489,(R (R (R Z1604 u79 79) u87 87) u127 127),(R (R (R Z1604 u79 79) u87 87) u127 127)⟩,⟨Z2695,Z6260,Z2695,Z2695⟩,(R Z3983 u76 76)⟩,⟨⟨Z623,(R (R (R Z5094 u20 20) u84 84) u109 109),Z623,Z623⟩,⟨Z1818,Z5623,Z1818,Z1818⟩,⟨(R u63 (R u57 Z3019 57) 63),(R (R Z6705 u111 111) u119 119),(R u63 (R u57 Z3019 57) 63),(R u63 (R u57 Z3019 57) 63)⟩,(R (R Z4639 u109 109) u120 120)⟩,⟨⟨(R u65 Z853 65),(R (R (R Z5166 u20 20) u84 84) u109 109),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z2180,(R (R Z5747 u117 117) u120 120),Z2180,Z2180⟩,⟨Z3372,(R (R Z7171 u111 111) u119 119),Z3372,Z3372⟩,(R (R Z4814 u76 76) u93 93)⟩,⟨⟨Z1197,(R Z5282 u120 120),Z1197,Z1197⟩,⟨(R u44 Z2455 44),(R (R Z5869 u117 117) u120 120),(R u44 Z2455 44),(R u44 Z2455 44)⟩,⟨Z3671,(R Z7695 u28 28),Z3671,Z3671⟩,(R (R Z4904 u20 20) u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z4910 u20 20) u84 84),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R Z1207 u20 20),(R (R Z5289 u109 109) u120 120),(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨Z2463,Z5956,Z2463,Z2463⟩,⟨Z3696,(R Z7707 u104 104),Z3696,Z3696⟩⟩,⟨⟨(R (R u7 Z317 7) u39 39),Z5000,(R (R u7 Z317 7) u39 39),(R (R u7 Z317 7) u39 39)⟩,⟨(R (R Z1629 u28 28) u64 64),(R Z5499 u117 117),(R (R Z1629 u28 28) u64 64),(R (R Z1629 u28 28) u64 64)⟩,⟨(R Z2716 u84 84),Z6296,(R Z2716 u84 84),(R Z2716 u84 84)⟩,(R (R Z4051 u20 20) u84 84)⟩,⟨⟨(R (R (R (R Z651 u69 69) u79 79) u93 93) u109 109),(R (R (R Z5099 u20 20) u84 84) u120 120),(R (R (R (R Z651 u69 69) u79 79) u93 93) u109 109),(R (R (R (R Z651 u69 69) u79 79) u93 93) u109 109)⟩,⟨(R u44 Z1833 44),(R Z5634 u117 117),(R u44 Z1833 44),(R u44 Z1833 44)⟩,⟨(R u63 (R u57 Z3030 57) 63),Z6737,(R u63 (R u57 Z3030 57) 63),(R u63 (R u57 Z3030 57) 63)⟩,(R (R Z4711 u117 117) u120 120)⟩,⟨⟨Z897,(R (R Z5172 u20 20) u84 84),Z897,Z897⟩,⟨(R (R Z2188 u108 108) u122 122),Z5755,(R (R Z2188 u108 108) u122 122),(R (R Z2188 u108 108) u122 122)⟩,⟨Z3384,(R Z7192 u28 28),Z3384,Z3384⟩,(R (R (R Z4823 u76 76) u93 93) u120 120)⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u69 69),(R Z4929 u109 109),(R (R (R u65 Z34 65) u67 67) u69 69),(R (R (R u65 Z34 65) u67 67) u69 69)⟩,⟨(R Z1363 u28 28),(R (R Z5427 u93 93) u117 117),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u121 Z2547 121),Z6032,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3778,(R (R Z7788 u104 104) u111 111),Z3778,Z3778⟩⟩,⟨⟨(R u65 Z422 65),(R Z5021 u109 109),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u1 Z1677 1),(R Z5530 u93 93),(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨(R u62 Z2787 62),Z6408,(R u62 Z2787 62),(R u62 Z2787 62)⟩,(R (R (R Z4175 u20 20) u84 84) u117 117)⟩,⟨⟨(R Z699 u94 94),(R (R Z5117 u20 20) u84 84),(R Z699 u94 94),(R Z699 u94 94)⟩,⟨(R Z1895 u39 39),Z5673,(R Z1895 u39 39),(R Z1895 u39 39)⟩,⟨Z3106,(R Z6829 u28 28),Z3106,Z3106⟩,(R Z4749 u76 76)⟩,⟨⟨(R (R (R Z968 u67 67) u84 84) u87 87),Z5209,(R (R (R Z968 u67 67) u84 84) u87 87),(R (R (R Z968 u67 67) u84 84) u87 87)⟩,⟨(R u44 Z2253 44),(R Z5780 u120 120),(R u44 Z2253 44),(R u44 Z2253 44)⟩,⟨Z3452,(R Z7322 u28 28),Z3452,Z3452⟩,(R Z4844 u76 76)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4964,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1449,Z5447,Z1449,Z1449⟩,⟨(R Z2610 u122 122),Z6108,(R Z2610 u122 122),(R Z2610 u122 122)⟩,Z3829⟩,⟨⟨(R Z488 u76 76),(R Z5043 u117 117),(R Z488 u76 76),(R Z488 u76 76)⟩,⟨Z1741,(R (R Z5574 u93 93) u120 120),Z1741,Z1741⟩,⟨Z2888,Z6497,Z2888,Z2888⟩,(R Z4371 u93 93)⟩,⟨⟨Z761,(R (R (R Z5134 u20 20) u84 84) u117 117),Z761,Z761⟩,⟨(R (R Z1971 u101 101) u104 104),(R Z5705 u120 120),(R (R Z1971 u101 101) u104 104),(R (R Z1971 u101 101) u104 104)⟩,⟨(R u126 Z3202 126),Z6915,(R u126 Z3202 126),(R u126 Z3202 126)⟩,(R Z4769 u76 76)⟩,⟨⟨Z1087,Z5241,Z1087,Z1087⟩,⟨(R Z2318 u61 61),Z5805,(R Z2318 u61 61),(R Z2318 u61 61)⟩,⟨Z3528,(R Z7456 u104 104),Z3528,Z3528⟩,(R Z4863 u76 76)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z4982,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u62 Z1520 62),(R Z5473 u109 109),(R u62 Z1520 62),(R u62 Z1520 62)⟩,⟨Z2667,Z6200,Z2667,Z2667⟩,Z3877⟩,⟨⟨(R u44 Z555 44),(R (R Z5066 u20 20) u84 84),(R u44 Z555 44),(R u44 Z555 44)⟩,⟨Z1762,(R Z5604 u117 117),Z1762,Z1762⟩,⟨(R u121 Z2954 121),(R Z6592 u111 111),(R u121 Z2954 121),(R u121 Z2954 121)⟩,(R Z4539 u117 117)⟩,⟨⟨(R (R Z810 u72 72) u76 76),(R (R Z5152 u20 20) u84 84),(R (R Z810 u72 72) u76 76),(R (R Z810 u72 72) u76 76)⟩,⟨(R u121 Z2117 121),(R Z5730 u109 109),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3326,Z7042,Z3326,Z3326⟩,(R Z4801 u76 76)⟩,⟨⟨(R u7 Z1135 7),(R Z5269 u109 109),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u126 Z2388 126),(R Z5844 u120 120),(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3615,(R (R Z7592 u28 28) u104 104),Z3615,Z3615⟩,(R Z4883 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R (R Z4915 u20 20) u84 84),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R (R (R (R Z1233 u72 72) u84 84) u87 87) u120 120),(R Z5299 u117 117),(R (R (R (R Z1233 u72 72) u84 84) u87 87) u120 120),(R (R (R (R Z1233 u72 72) u84 84) u87 87) u120 120)⟩,⟨(R (R (R Z2502 u104 104) u108 108) u111 111),Z5972,(R (R (R Z2502 u104 104) u108 108) u111 111),(R (R (R Z2502 u104 104) u108 108) u111 111)⟩,⟨Z3713,(R (R Z7738 u28 28) u111 111),Z3713,Z3713⟩⟩,⟨⟨(R u7 Z339 7),Z5006,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1638,(R (R Z5513 u93 93) u109 109),Z1638,Z1638⟩,⟨(R Z2740 u61 61),(R Z6312 u28 28),(R Z2740 u61 61),(R Z2740 u61 61)⟩,Z4087⟩,⟨⟨Z657,(R (R (R Z5104 u20 20) u84 84) u93 93),Z657,Z657⟩,⟨Z1837,Z5653,Z1837,Z1837⟩,⟨(R u57 Z3034 57),(R Z6754 u28 28),(R u57 Z3034 57),(R u57 Z3034 57)⟩,(R (R Z4737 u76 76) u93 93)⟩,⟨⟨Z909,(R (R Z5176 u20 20) u84 84),Z909,Z909⟩,⟨(R u99 Z2235 99),(R Z5762 u109 109),(R u99 Z2235 99),(R u99 Z2235 99)⟩,⟨Z3390,Z7239,Z3390,Z3390⟩,(R (R Z4830 u76 76) u109 109)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4933 u117 117),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1384,Z5433,Z1384,Z1384⟩,⟨Z2576,Z6048,Z2576,Z2576⟩,⟨Z3786,(R Z7810 u104 104),Z3786,Z3786⟩⟩,⟨⟨Z440,(R Z5026 u120 120),Z440,Z440⟩,⟨(R u65 Z1695 65),(R (R Z5539 u93 93) u120 120),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u126 Z2815 126),(R Z6432 u104 104),(R u126 Z2815 126),(R u126 Z2815 126)⟩,(R Z4197 u93 93)⟩,⟨⟨(R Z704 u94 94),(R (R Z5121 u20 20) u84 84),(R Z704 u94 94),(R Z704 u94 94)⟩,⟨Z1926,(R Z5680 u109 109),Z1926,Z1926⟩,⟨(R (R Z3120 u108 108) u122 122),Z6837,(R (R Z3120 u108 108) u122 122),(R (R Z3120 u108 108) u122 122)⟩,(R (R (R Z4755 u20 20) u76 76) u84 84)⟩,⟨⟨Z1046,(R Z5225 u93 93),Z1046,Z1046⟩,⟨(R u44 Z2257 44),(R Z5790 u109 109),(R u44 Z2257 44),(R u44 Z2257 44)⟩,⟨Z3469,(R Z7364 u101 101),Z3469,Z3469⟩,(R Z4850 u76 76)⟩⟩,⟨⟨⟨Z141,(R Z4969 u93 93),Z141,Z141⟩,⟨Z1461,Z5452,Z1461,Z1461⟩,⟨Z2620,Z6128,Z2620,Z2620⟩,Z3858⟩,⟨⟨Z515,(R Z5048 u120 120),Z515,Z515⟩,⟨Z1749,(R (R (R Z5581 u93 93) u117 117) u120 120),Z1749,Z1749⟩,⟨(R Z2904 u64 64),(R Z6524 u111 111),(R Z2904 u64 64),(R Z2904 u64 64)⟩,(R (R Z4407 u93 93) u117 117)⟩,⟨⟨Z772,(R (R Z5139 u20 20) u84 84),Z772,Z772⟩,⟨Z2041,Z5711,Z2041,Z2041⟩,⟨(R u63 Z3229 63),Z6937,(R u63 Z3229 63),(R u63 Z3229 63)⟩,(R Z4773 u76 76)⟩,⟨⟨Z1101,Z5248,Z1101,Z1101⟩,⟨Z2348,(R Z5818 u109 109),Z2348,Z2348⟩,⟨Z3574,Z7466,Z3574,Z3574⟩,(R Z4869 u76 76)⟩⟩,⟨⟨⟨Z268,Z4986,Z268,Z268⟩,⟨(R u63 Z1560 63),(R Z5477 u117 117),(R u63 Z1560 63),(R u63 Z1560 63)⟩,⟨Z2672,(R Z6232 u119 119),Z2672,Z2672⟩,Z3881⟩,⟨⟨(R u44 Z564 44),(R (R (R Z5070 u20 20) u84 84) u120 120),(R u44 Z564 44),(R u44 Z564 44)⟩,⟨(R u99 Z1794 99),(R Z5613 u117 117),(R u99 Z1794 99),(R u99 Z1794 99)⟩,⟨(R u121 Z2959 121),(R (R Z6656 u101 101) u104 104),(R u121 Z2959 121),(R u121 Z2959 121)⟩,(R Z4591 u109 109)⟩,⟨⟨(R u1 Z823 1),(R (R (R Z5157 u20 20) u84 84) u109 109),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R Z2131 u109 109),Z5736,(R Z2131 u109 109),(R Z2131 u109 109)⟩,⟨Z3341,(R Z7097 u28 28),Z3341,Z3341⟩,(R (R Z4805 u76 76) u109 109)⟩,⟨⟨(R u7 Z1143 7),(R Z5273 u117 117),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u126 Z2394 126),Z5855,(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3619,(R Z7607 u104 104),Z3619,Z3619⟩,(R Z4887 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R Z4919 u20 20) u84 84),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R (R (R u90 (R Z1336 u89 89) 90) u94 94) u122 122),(R Z5304 u120 120),(R (R (R u90 (R Z1336 u89 89) 90) u94 94) u122 122),(R (R (R u90 (R Z1336 u89 89) 90) u94 94) u122 122)⟩,⟨(R (R Z2506 u104 104) u108 108),Z5988,(R (R Z2506 u104 104) u108 108),(R (R Z2506 u104 104) u108 108)⟩,⟨Z3739,(R Z7746 u28 28),Z3739,Z3739⟩⟩,⟨⟨(R u7 Z343 7),Z5010,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1650,(R (R Z5518 u93 93) u120 120),Z1650,Z1650⟩,⟨(R Z2745 u61 61),(R Z6332 u104 104),(R Z2745 u61 61),(R Z2745 u61 61)⟩,(R Z4107 u117 117)⟩,⟨⟨Z676,(R (R (R Z5108 u20 20) u84 84) u93 93),Z676,Z676⟩,⟨(R u99 Z1854 99),Z5661,(R u99 Z1854 99),(R u99 Z1854 99)⟩,⟨(R u121 Z3058 121),(R Z6783 u28 28),(R u121 Z3058 121),(R u121 Z3058 121)⟩,(R Z4741 u76 76)⟩,⟨⟨(R Z938 u20 20),(R (R Z5181 u20 20) u84 84),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R u44 Z2245 44),Z5769,(R u44 Z2245 44),(R u44 Z2245 44)⟩,⟨Z3424,(R (R Z7254 u28 28) u111 111),Z3424,Z3424⟩,(R (R Z4834 u76 76) u117 117)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4954,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z1391 u89 89),Z5437,(R Z1391 u89 89),(R Z1391 u89 89)⟩,⟨Z2586,(R Z6064 u28 28),Z2586,Z2586⟩,Z3803⟩,⟨⟨(R Z464 u26 26),(R (R Z5032 u109 109) u117 117),(R Z464 u26 26),(R Z464 u26 26)⟩,⟨Z1723,(R Z5552 u93 93),Z1723,Z1723⟩,⟨Z2826,(R Z6456 u28 28),Z2826,Z2826⟩,Z4227⟩,⟨⟨(R u7 Z714 7),(R (R Z5125 u20 20) u84 84),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1936,Z5691,Z1936,Z1936⟩,⟨(R u62 Z3191 62),(R Z6846 u28 28),(R u62 Z3191 62),(R u62 Z3191 62)⟩,(R (R (R Z4759 u20 20) u76 76) u84 84)⟩,⟨⟨(R (R (R Z1074 u69 69) u93 93) u117 117),(R Z5229 u93 93),(R (R (R Z1074 u69 69) u93 93) u117 117),(R (R (R Z1074 u69 69) u93 93) u117 117)⟩,⟨(R u44 Z2261 44),(R Z5794 u109 109),(R u44 Z2261 44),(R u44 Z2261 44)⟩,⟨Z3500,(R Z7413 u28 28),Z3500,Z3500⟩,(R Z4854 u76 76)⟩⟩,⟨⟨⟨(R Z166 u20 20),(R Z4973 u93 93),(R Z166 u20 20),(R Z166 u20 20)⟩,⟨(R Z1471 u61 61),(R Z5460 u117 117),(R Z1471 u61 61),(R Z1471 u61 61)⟩,⟨Z2635,(R Z6168 u119 119),Z2635,Z2635⟩,Z3862⟩,⟨⟨(R (R Z543 u67 67) u76 76),(R (R Z5058 u20 20) u84 84),(R (R Z543 u67 67) u76 76),(R (R Z543 u67 67) u76 76)⟩,⟨Z1754,(R Z5590 u109 109),Z1754,Z1754⟩,⟨(R u57 Z2937 57),(R (R Z6552 u28 28) u104 104),(R u57 Z2937 57),(R u57 Z2937 57)⟩,Z4435⟩,⟨⟨Z779,(R (R Z5143 u20 20) u84 84),Z779,Z779⟩,⟨(R Z2052 u39 39),Z5718,(R Z2052 u39 39),(R Z2052 u39 39)⟩,⟨(R (R u63 (R Z3234 u61 61) 63) u64 64),Z6980,(R (R u63 (R Z3234 u61 61) 63) u64 64),(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩,(R Z4777 u76 76)⟩,⟨⟨Z1108,(R Z5255 u120 120),Z1108,Z1108⟩,⟨(R u62 Z2358 62),(R Z5823 u109 109),(R u62 Z2358 62),(R u62 Z2358 62)⟩,⟨Z3591,Z7510,Z3591,Z3591⟩,(R (R Z4873 u76 76) u120 120)⟩⟩,⟨⟨⟨Z293,Z4991,Z293,Z293⟩,⟨(R (R (R Z1600 u79 79) u87 87) u93 93),(R (R Z5485 u109 109) u120 120),(R (R (R Z1600 u79 79) u87 87) u93 93),(R (R (R Z1600 u79 79) u87 87) u93 93)⟩,⟨Z2680,Z6248,Z2680,Z2680⟩,Z3885⟩,⟨⟨Z615,(R (R Z5090 u20 20) u84 84),Z615,Z615⟩,⟨(R u103 (R u99 Z1802 99) 103),Z5619,(R u103 (R u99 Z1802 99) 103),(R u103 (R u99 Z1802 99) 103)⟩,⟨(R u62 (R u57 Z2970 57) 62),(R (R Z6680 u104 104) u111 111),(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩,(R Z4625 u109 109)⟩,⟨⟨(R u65 Z843 65),(R (R (R Z5162 u20 20) u84 84) u120 120),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z2161,Z5741,Z2161,Z2161⟩,⟨Z3355,(R Z7140 u104 104),Z3355,Z3355⟩,(R (R Z4810 u76 76) u120 120)⟩,⟨⟨(R u7 Z1149 7),Z5278,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u63 Z2417 63),(R (R Z5863 u117 117) u120 120),(R u63 Z2417 63),(R u63 Z2417 63)⟩,⟨Z3661,(R Z7688 u28 28),Z3661,Z3661⟩,(R (R Z4895 u76 76) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4925,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R (R (R u90 Z1340 90) u94 94) u122 122),(R Z5421 u93 93),(R (R (R u90 Z1340 90) u94 94) u122 122),(R (R (R u90 Z1340 90) u94 94) u122 122)⟩,⟨(R u57 Z2518 57),(R Z6012 u104 104),(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3759,(R (R (R Z7767 u28 28) u111 111) u119 119),Z3759,Z3759⟩⟩,⟨⟨(R u1 Z392 1),Z5015,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R Z1655 u94 94),(R Z5525 u93 93),(R Z1655 u94 94),(R Z1655 u94 94)⟩,⟨(R u62 Z2780 62),Z6368,(R u62 Z2780 62),(R u62 Z2780 62)⟩,(R (R Z4139 u20 20) u84 84)⟩,⟨⟨Z680,(R (R (R (R Z5112 u20 20) u84 84) u93 93) u120 120),Z680,Z680⟩,⟨Z1879,Z5666,Z1879,Z1879⟩,⟨Z3071,Z6791,Z3071,Z3071⟩,(R Z4745 u76 76)⟩,⟨⟨Z958,(R (R (R (R Z5187 u20 20) u84 84) u117 117) u120 120),Z958,Z958⟩,⟨(R u44 Z2249 44),(R Z5775 u117 117),(R u44 Z2249 44),(R u44 Z2249 44)⟩,⟨Z3443,(R Z7262 u111 111),Z3443,Z3443⟩,(R Z4840 u76 76)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4958 u109 109),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1427,Z5443,Z1427,Z1427⟩,⟨Z2599,(R Z6089 u111 111),Z2599,Z2599⟩,Z3809⟩,⟨⟨(R u90 Z483 90),Z5037,(R u90 Z483 90),(R u90 Z483 90)⟩,⟨Z1736,(R (R (R Z5562 u93 93) u109 109) u117 117),Z1736,Z1736⟩,⟨(R u63 Z2836 63),(R Z6484 u111 111),(R u63 Z2836 63),(R u63 Z2836 63)⟩,Z4319⟩,⟨⟨(R u7 Z722 7),(R (R (R Z5130 u20 20) u84 84) u109 109),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1949,Z5696,Z1949,Z1949⟩,⟨(R u126 Z3195 126),(R Z6858 u104 104),(R u126 Z3195 126),(R u126 Z3195 126)⟩,(R (R (R Z4763 u20 20) u76 76) u84 84)⟩,⟨⟨Z1078,Z5235,Z1078,Z1078⟩,⟨Z2304,(R Z5799 u120 120),Z2304,Z2304⟩,⟨Z3517,(R (R Z7448 u28 28) u104 104),Z3517,Z3517⟩,(R Z4859 u76 76)⟩⟩,⟨⟨⟨(R (R (R Z191 u67 67) u76 76) u84 84),(R Z4977 u93 93),(R (R (R Z191 u67 67) u76 76) u84 84),(R (R (R Z191 u67 67) u76 76) u84 84)⟩,⟨(R u62 Z1509 62),Z5468,(R u62 Z1509 62),(R u62 Z1509 62)⟩,⟨(R u99 Z2649 99),Z6184,(R u99 Z2649 99),(R u99 Z2649 99)⟩,Z3873⟩,⟨⟨Z548,(R (R Z5062 u20 20) u84 84),Z548,Z548⟩,⟨Z1758,(R Z5595 u120 120),Z1758,Z1758⟩,⟨(R u57 Z2945 57),Z6572,(R u57 Z2945 57),(R u57 Z2945 57)⟩,(R Z4455 u117 117)⟩,⟨⟨(R (R (R Z805 u72 72) u76 76) u79 79),(R (R Z5148 u20 20) u84 84),(R (R (R Z805 u72 72) u76 76) u79 79),(R (R (R Z805 u72 72) u76 76) u79 79)⟩,⟨(R u57 Z2086 57),(R Z5725 u109 109),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R (R Z3315 u120 120) u127 127),(R Z7006 u111 111),(R (R Z3315 u120 120) u127 127),(R (R Z3315 u120 120) u127 127)⟩,(R (R Z4781 u76 76) u120 120)⟩,⟨⟨(R Z1126 u94 94),(R Z5264 u117 117),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R u62 Z2365 62),(R (R Z5829 u109 109) u120 120),(R u62 Z2365 62),(R u62 Z2365 62)⟩,⟨Z3596,(R Z7568 u28 28),Z3596,Z3596⟩,(R (R Z4878 u76 76) u109 109)⟩⟩,⟨⟨⟨(R Z298 u69 69),Z4995,(R Z298 u69 69),(R Z298 u69 69)⟩,⟨(R (R (R (R Z1605 u79 79) u87 87) u93 93) u127 127),(R Z5490 u117 117),(R (R (R (R Z1605 u79 79) u87 87) u93 93) u127 127),(R (R (R (R Z1605 u79 79) u87 87) u93 93) u127 127)⟩,⟨Z2700,(R Z6272 u101 101),Z2700,Z2700⟩,(R Z3999 u76 76)⟩,⟨⟨Z625,(R (R Z5095 u20 20) u84 84),Z625,Z625⟩,⟨(R u44 Z1829 44),(R Z5626 u109 109),(R u44 Z1829 44),(R u44 Z1829 44)⟩,⟨(R u57 Z3020 57),(R (R Z6708 u111 111) u119 119),(R u57 Z3020 57),(R u57 Z3020 57)⟩,(R Z4659 u117 117)⟩,⟨⟨(R u65 Z856 65),(R (R (R Z5167 u20 20) u84 84) u109 109),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R (R Z2183 u108 108) u122 122),(R Z5748 u117 117),(R (R Z2183 u108 108) u122 122),(R (R Z2183 u108 108) u122 122)⟩,⟨Z3375,(R Z7172 u119 119),Z3375,Z3375⟩,(R (R Z4816 u76 76) u93 93)⟩,⟨⟨Z1202,Z5283,Z1202,Z1202⟩,⟨Z2456,Z5878,Z2456,Z2456⟩,⟨Z3675,(R Z7699 u101 101),Z3675,Z3675⟩,(R (R Z4906 u20 20) u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z4911 u20 20) u84 84),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R (R (R Z1229 u72 72) u84 84) u87 87),Z5292,(R (R (R Z1229 u72 72) u84 84) u87 87),(R (R (R Z1229 u72 72) u84 84) u87 87)⟩,⟨(R u44 Z2472 44),Z5960,(R u44 Z2472 44),(R u44 Z2472 44)⟩,⟨Z3707,(R Z7732 u119 119),Z3707,Z3707⟩⟩,⟨⟨(R u7 Z335 7),Z5002,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R (R Z1631 u28 28) u64 64),(R Z5509 u93 93),(R (R Z1631 u28 28) u64 64),(R (R Z1631 u28 28) u64 64)⟩,⟨(R (R Z2717 u84 84) u120 120),Z6300,(R (R Z2717 u84 84) u120 120),(R (R Z2717 u84 84) u120 120)⟩,Z4063⟩,⟨⟨Z652,(R (R Z5100 u20 20) u84 84),Z652,Z652⟩,⟨Z1834,Z5636,Z1834,Z1834⟩,⟨(R u63 (R u57 Z3031 57) 63),Z6739,(R u63 (R u57 Z3031 57) 63),(R u63 (R u57 Z3031 57) 63)⟩,(R (R (R Z4733 u20 20) u76 76) u84 84)⟩,⟨⟨(R u90 Z899 90),(R (R Z5173 u20 20) u84 84),(R u90 Z899 90),(R u90 Z899 90)⟩,⟨Z2189,(R Z5757 u117 117),Z2189,Z2189⟩,⟨Z3385,Z7193,Z3385,Z3385⟩,(R Z4826 u76 76)⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4930,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z1364 u28 28),(R Z5429 u93 93),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u121 Z2548 121),Z6036,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3780,(R (R Z7790 u104 104) u119 119),Z3780,Z3780⟩⟩,⟨⟨(R u65 Z424 65),Z5022,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u1 Z1678 1),(R (R Z5534 u93 93) u109 109),(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨(R u62 Z2789 62),(R Z6412 u28 28),(R u62 Z2789 62),(R u62 Z2789 62)⟩,(R (R Z4181 u20 20) u84 84)⟩,⟨⟨(R Z701 u94 94),(R (R Z5118 u20 20) u84 84),(R Z701 u94 94),(R Z701 u94 94)⟩,⟨(R Z1897 u39 39),Z5674,(R Z1897 u39 39),(R Z1897 u39 39)⟩,⟨Z3115,Z6830,Z3115,Z3115⟩,(R (R (R Z4751 u20 20) u76 76) u84 84)⟩,⟨⟨Z1023,Z5213,Z1023,Z1023⟩,⟨(R u44 Z2254 44),(R (R Z5783 u117 117) u120 120),(R u44 Z2254 44),(R u44 Z2254 44)⟩,⟨Z3454,(R Z7343 u28 28),Z3454,Z3454⟩,(R (R Z4846 u76 76) u120 120)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4966 u93 93),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1450,Z5448,Z1450,Z1450⟩,⟨(R Z2611 u122 122),Z6112,(R Z2611 u122 122),(R Z2611 u122 122)⟩,Z3830⟩,⟨⟨Z493,(R Z5044 u120 120),Z493,Z493⟩,⟨Z1743,(R Z5575 u93 93),Z1743,Z1743⟩,⟨Z2897,Z6500,Z2897,Z2897⟩,(R Z4379 u93 93)⟩,⟨⟨Z764,(R (R (R Z5135 u20 20) u84 84) u120 120),Z764,Z764⟩,⟨(R (R Z1974 u101 101) u104 104),Z5708,(R (R Z1974 u101 101) u104 104),(R (R Z1974 u101 101) u104 104)⟩,⟨(R u126 Z3207 126),Z6923,(R u126 Z3207 126),(R u126 Z3207 126)⟩,(R (R Z4770 u76 76) u93 93)⟩,⟨⟨Z1088,(R Z5244 u120 120),Z1088,Z1088⟩,⟨(R Z2319 u61 61),(R (R Z5811 u117 117) u120 120),(R Z2319 u61 61),(R Z2319 u61 61)⟩,⟨Z3531,(R Z7458 u111 111),Z3531,Z3531⟩,(R (R Z4864 u76 76) u117 117)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4983 u109 109),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1553,Z5474,Z1553,Z1553⟩,⟨Z2668,(R Z6212 u101 101),Z2668,Z2668⟩,Z3878⟩,⟨⟨Z557,(R (R Z5067 u20 20) u84 84),Z557,Z557⟩,⟨Z1763,Z5608,Z1763,Z1763⟩,⟨(R u121 Z2955 121),(R Z6597 u119 119),(R u121 Z2955 121),(R u121 Z2955 121)⟩,(R Z4575 u117 117)⟩,⟨⟨Z811,(R (R (R Z5153 u20 20) u84 84) u117 117),Z811,Z811⟩,⟨(R u121 Z2119 121),Z5732,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3333,Z7044,Z3333,Z3333⟩,(R Z4802 u76 76)⟩,⟨⟨(R u7 Z1137 7),Z5270,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u126 Z2390 126),(R (R Z5847 u117 117) u120 120),(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3616,(R (R Z7594 u28 28) u111 111),Z3616,Z3616⟩,(R Z4884 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R (R Z4916 u20 20) u84 84),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R (R (R Z1234 u72 72) u84 84) u120 120),(R Z5300 u120 120),(R (R (R Z1234 u72 72) u84 84) u120 120),(R (R (R Z1234 u72 72) u84 84) u120 120)⟩,⟨(R (R Z2503 u108 108) u111 111),Z5976,(R (R Z2503 u108 108) u111 111),(R (R Z2503 u108 108) u111 111)⟩,⟨Z3733,(R Z7739 u28 28),Z3733,Z3733⟩⟩,⟨⟨(R u7 Z340 7),Z5007,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1639,(R Z5514 u93 93),Z1639,Z1639⟩,⟨(R Z2741 u61 61),Z6316,(R Z2741 u61 61),(R Z2741 u61 61)⟩,(R Z4091 u109 109)⟩,⟨⟨Z663,(R (R (R Z5105 u20 20) u84 84) u93 93),Z663,Z663⟩,⟨(R u44 Z1838 44),(R Z5655 u109 109),(R u44 Z1838 44),(R u44 Z1838 44)⟩,⟨(R u121 Z3046 121),Z6755,(R u121 Z3046 121),(R u121 Z3046 121)⟩,(R Z4738 u76 76)⟩,⟨⟨(R u90 Z910 90),(R (R Z5178 u20 20) u84 84),(R u90 Z910 90),(R u90 Z910 90)⟩,⟨(R (R Z2238 u108 108) u111 111),(R (R Z5764 u109 109) u117 117),(R (R Z2238 u108 108) u111 111),(R (R Z2238 u108 108) u111 111)⟩,⟨Z3413,Z7246,Z3413,Z3413⟩,(R Z4831 u76 76)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4934 u120 120),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z1388 u89 89),Z5434,(R Z1388 u89 89),(R Z1388 u89 89)⟩,⟨Z2581,Z6052,Z2581,Z2581⟩,⟨Z3787,(R (R (R Z7841 u101 101) u111 111) u119 119),Z3787,Z3787⟩⟩,⟨⟨Z453,Z5027,Z453,Z453⟩,⟨(R u99 (R u65 Z1700 65) 99),(R Z5542 u93 93),(R u99 (R u65 Z1700 65) 99),(R u99 (R u65 Z1700 65) 99)⟩,⟨(R u126 Z2816 126),(R Z6440 u111 111),(R u126 Z2816 126),(R u126 Z2816 126)⟩,(R Z4199 u93 93)⟩,⟨⟨(R u7 Z707 7),(R (R Z5122 u20 20) u84 84),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1927,(R (R Z5684 u109 109) u120 120),Z1927,Z1927⟩,⟨(R (R Z3121 u108 108) u122 122),(R Z6839 u28 28),(R (R Z3121 u108 108) u122 122),(R (R Z3121 u108 108) u122 122)⟩,(R (R (R Z4756 u20 20) u76 76) u84 84)⟩,⟨⟨Z1047,(R Z5226 u93 93),Z1047,Z1047⟩,⟨(R u44 Z2258 44),(R Z5791 u109 109),(R u44 Z2258 44),(R u44 Z2258 44)⟩,⟨Z3470,(R Z7367 u111 111),Z3470,Z3470⟩,(R (R Z4851 u76 76) u109 109)⟩⟩,⟨⟨⟨(R Z162 u20 20),(R Z4970 u93 93),(R Z162 u20 20),(R Z162 u20 20)⟩,⟨Z1464,(R Z5456 u109 109),Z1464,Z1464⟩,⟨Z2626,(R Z6132 u28 28),Z2626,Z2626⟩,Z3859⟩,⟨⟨Z535,(R (R Z5051 u117 117) u120 120),Z535,Z535⟩,⟨Z1750,Z5587,Z1750,Z1750⟩,⟨(R u57 Z2933 57),(R Z6532 u119 119),(R u57 Z2933 57),(R u57 Z2933 57)⟩,(R (R Z4411 u93 93) u120 120)⟩,⟨⟨Z774,(R (R (R Z5140 u20 20) u84 84) u109 109),Z774,Z774⟩,⟨Z2042,(R Z5713 u117 117),Z2042,Z2042⟩,⟨(R u63 Z3231 63),Z6957,(R u63 Z3231 63),(R u63 Z3231 63)⟩,(R Z4774 u76 76)⟩,⟨⟨Z1103,Z5249,Z1103,Z1103⟩,⟨(R u62 Z2351 62),(R (R Z5819 u109 109) u117 117),(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨Z3575,(R Z7481 u104 104),Z3575,Z3575⟩,(R Z4870 u76 76)⟩⟩,⟨⟨⟨Z269,(R Z4987 u117 117),Z269,Z269⟩,⟨(R u63 Z1563 63),(R Z5478 u120 120),(R u63 Z1563 63),(R u63 Z1563 63)⟩,⟨Z2674,Z6236,Z2674,Z2674⟩,Z3882⟩,⟨⟨Z599,(R (R Z5071 u20 20) u84 84),Z599,Z599⟩,⟨(R u103 (R u99 Z1796 99) 103),Z5615,(R u103 (R u99 Z1796 99) 103),(R u103 (R u99 Z1796 99) 103)⟩,⟨(R u121 Z2961 121),(R (R Z6664 u101 101) u111 111),(R u121 Z2961 121),(R u121 Z2961 121)⟩,Z4595⟩,⟨⟨(R u1 Z828 1),(R (R Z5158 u20 20) u84 84),(R u1 Z828 1),(R u1 Z828 1)⟩,⟨Z2136,Z5738,Z2136,Z2136⟩,⟨Z3351,Z7119,Z3351,Z3351⟩,(R Z4806 u76 76)⟩,⟨⟨(R u7 Z1145 7),(R Z5274 u120 120),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u63 Z2404 63),(R (R Z5857 u117 117) u120 120),(R u63 Z2404 63),(R u63 Z2404 63)⟩,⟨Z3620,Z7641,Z3620,Z3620⟩,(R (R Z4890 u76 76) u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4922,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R (R (R u90 (R Z1337 u89 89) 90) u94 94) u122 122),(R (R Z5307 u117 117) u120 120),(R (R (R u90 (R Z1337 u89 89) 90) u94 94) u122 122),(R (R (R u90 (R Z1337 u89 89) 90) u94 94) u122 122)⟩,⟨Z2507,(R Z5992 u28 28),Z2507,Z2507⟩,⟨Z3741,(R (R Z7747 u28 28) u119 119),Z3741,Z3741⟩⟩,⟨⟨(R u7 Z344 7),Z5012,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1651,(R Z5519 u93 93),Z1651,Z1651⟩,⟨Z2772,(R Z6340 u111 111),Z2772,Z2772⟩,(R Z4111 u120 120)⟩,⟨⟨Z677,(R (R (R Z5109 u20 20) u84 84) u93 93),Z677,Z677⟩,⟨Z1860,Z5663,Z1860,Z1860⟩,⟨(R u121 Z3059 121),Z6784,(R u121 Z3059 121),(R u121 Z3059 121)⟩,(R Z4742 u76 76)⟩,⟨⟨(R Z940 u20 20),(R (R (R Z5183 u20 20) u84 84) u117 117),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R u44 Z2246 44),(R Z5770 u117 117),(R u44 Z2246 44),(R u44 Z2246 44)⟩,⟨Z3425,(R Z7255 u28 28),Z3425,Z3425⟩,(R Z4836 u76 76)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4955,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z1393 u89 89),Z5438,(R Z1393 u89 89),(R Z1393 u89 89)⟩,⟨Z2590,Z6068,Z2590,Z2590⟩,Z3805⟩,⟨⟨(R u90 Z472 90),(R (R Z5033 u109 109) u120 120),(R u90 Z472 90),(R u90 Z472 90)⟩,⟨Z1724,(R Z5557 u93 93),Z1724,Z1724⟩,⟨(R u63 Z2827 63),Z6460,(R u63 Z2827 63),(R u63 Z2827 63)⟩,(R Z4239 u117 117)⟩,⟨⟨(R u7 Z716 7),(R (R Z5127 u20 20) u84 84),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1937,Z5693,Z1937,Z1937⟩,⟨(R u62 Z3192 62),(R Z6851 u104 104),(R u62 Z3192 62),(R u62 Z3192 62)⟩,(R (R (R (R Z4760 u20 20) u76 76) u84 84) u109 109)⟩,⟨⟨(R (R (R (R Z1075 u69 69) u87 87) u93 93) u117 117),(R Z5230 u93 93),(R (R (R (R Z1075 u69 69) u87 87) u93 93) u117 117),(R (R (R (R Z1075 u69 69) u87 87) u93 93) u117 117)⟩,⟨(R u44 Z2262 44),Z5796,(R u44 Z2262 44),(R u44 Z2262 44)⟩,⟨Z3501,(R Z7444 u28 28),Z3501,Z3501⟩,(R (R Z4855 u76 76) u117 117)⟩⟩,⟨⟨⟨(R (R (R (R Z188 u67 67) u72 72) u76 76) u84 84),(R Z4974 u93 93),(R (R (R (R Z188 u67 67) u72 72) u76 76) u84 84),(R (R (R (R Z188 u67 67) u72 72) u76 76) u84 84)⟩,⟨(R Z1472 u61 61),Z5464,(R Z1472 u61 61),(R Z1472 u61 61)⟩,⟨(R u99 Z2642 99),Z6172,(R u99 Z2642 99),(R u99 Z2642 99)⟩,Z3864⟩,⟨⟨(R (R (R Z544 u67 67) u76 76) u79 79),(R (R (R Z5059 u20 20) u84 84) u93 93),(R (R (R Z544 u67 67) u76 76) u79 79),(R (R (R Z544 u67 67) u76 76) u79 79)⟩,⟨Z1755,Z5591,Z1755,Z1755⟩,⟨(R u57 Z2939 57),(R (R Z6560 u28 28) u111 111),(R u57 Z2939 57),(R u57 Z2939 57)⟩,(R Z4439 u109 109)⟩,⟨⟨Z780,(R (R (R Z5144 u20 20) u84 84) u117 117),Z780,Z780⟩,⟨(R Z2053 u39 39),Z5719,(R Z2053 u39 39),(R Z2053 u39 39)⟩,⟨(R u126 Z3302 126),Z6990,(R u126 Z3302 126),(R u126 Z3302 126)⟩,(R Z4778 u76 76)⟩,⟨⟨Z1114,(R Z5260 u109 109),Z1114,Z1114⟩,⟨(R u62 Z2360 62),(R (R Z5825 u109 109) u120 120),(R u62 Z2360 62),(R u62 Z2360 62)⟩,⟨Z3593,Z7520,Z3593,Z3593⟩,(R Z4874 u76 76)⟩⟩,⟨⟨⟨(R (R Z294 u69 69) u72 72),Z4992,(R (R Z294 u69 69) u72 72),(R (R Z294 u69 69) u72 72)⟩,⟨(R (R (R Z1602 u79 79) u93 93) u127 127),(R Z5486 u109 109),(R (R (R Z1602 u79 79) u93 93) u127 127),(R (R (R Z1602 u79 79) u93 93) u127 127)⟩,⟨Z2683,Z6252,Z2683,Z2683⟩,Z3886⟩,⟨⟨Z620,(R (R Z5092 u20 20) u84 84),Z620,Z620⟩,⟨(R u103 (R u99 Z1808 99) 103),(R Z5621 u117 117),(R u103 (R u99 Z1808 99) 103),(R u103 (R u99 Z1808 99) 103)⟩,⟨(R u62 (R u57 Z2971 57) 62),(R Z6684 u104 104),(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩,(R Z4627 u109 109)⟩,⟨⟨(R u65 Z847 65),(R (R Z5163 u20 20) u84 84),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z2169,(R Z5744 u120 120),Z2169,Z2169⟩,⟨Z3357,(R Z7142 u111 111),Z3357,Z3357⟩,(R Z4811 u76 76)⟩,⟨⟨Z1182,Z5279,Z1182,Z1182⟩,⟨(R Z2423 u39 39),(R Z5864 u117 117),(R Z2423 u39 39),(R Z2423 u39 39)⟩,⟨Z3663,(R Z7689 u28 28),Z3663,Z3663⟩,(R (R (R Z4898 u76 76) u117 117) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4926,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1341,(R Z5422 u93 93),Z1341,Z1341⟩,⟨(R u121 Z2535 121),(R Z6020 u111 111),(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3763,(R (R Z7768 u28 28) u119 119),Z3763,Z3763⟩⟩,⟨⟨(R u1 Z398 1),(R Z5017 u117 117),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R Z1656 u94 94),(R Z5526 u93 93),(R Z1656 u94 94),(R Z1656 u94 94)⟩,⟨(R u62 Z2781 62),(R Z6392 u111 111),(R u62 Z2781 62),(R u62 Z2781 62)⟩,(R (R Z4145 u20 20) u84 84)⟩,⟨⟨Z683,(R (R (R Z5113 u20 20) u84 84) u93 93),Z683,Z683⟩,⟨Z1888,(R Z5669 u120 120),Z1888,Z1888⟩,⟨(R (R Z3093 u28 28) u64 64),(R Z6808 u28 28),(R (R Z3093 u28 28) u64 64),(R (R Z3093 u28 28) u64 64)⟩,(R Z4746 u76 76)⟩,⟨⟨(R (R (R Z964 u67 67) u84 84) u87 87),(R (R (R Z5188 u20 20) u84 84) u117 117),(R (R (R Z964 u67 67) u84 84) u87 87),(R (R (R Z964 u67 67) u84 84) u87 87)⟩,⟨(R u44 Z2250 44),(R Z5776 u120 120),(R u44 Z2250 44),(R u44 Z2250 44)⟩,⟨Z3446,(R Z7264 u119 119),Z3446,Z3446⟩,(R (R Z4841 u76 76) u109 109)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4959,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u90 Z1433 90),Z5444,(R u90 Z1433 90),(R u90 Z1433 90)⟩,⟨Z2602,(R Z6092 u111 111),Z2602,Z2602⟩,Z3823⟩,⟨⟨Z484,(R Z5038 u117 117),Z484,Z484⟩,⟨Z1738,(R (R (R Z5563 u93 93) u109 109) u120 120),Z1738,Z1738⟩,⟨Z2879,(R Z6492 u119 119),Z2879,Z2879⟩,(R Z4339 u109 109)⟩,⟨⟨(R u7 Z723 7),(R (R Z5131 u20 20) u84 84),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1950,(R Z5699 u120 120),Z1950,Z1950⟩,⟨(R u126 Z3197 126),Z6861,(R u126 Z3197 126),(R u126 Z3197 126)⟩,(R (R (R (R Z4764 u20 20) u76 76) u84 84) u117 117)⟩,⟨⟨Z1079,Z5237,Z1079,Z1079⟩,⟨Z2310,Z5800,Z2310,Z2310⟩,⟨Z3519,(R Z7451 u28 28),Z3519,Z3519⟩,(R (R Z4860 u76 76) u109 109)⟩⟩,⟨⟨⟨(R (R (R (R Z192 u67 67) u72 72) u76 76) u84 84),Z4979,(R (R (R (R Z192 u67 67) u72 72) u76 76) u84 84),(R (R (R (R Z192 u67 67) u72 72) u76 76) u84 84)⟩,⟨(R u62 Z1510 62),(R Z5469 u117 117),(R u62 Z1510 62),(R u62 Z1510 62)⟩,⟨(R u99 Z2655 99),Z6188,(R u99 Z2655 99),(R u99 Z2655 99)⟩,Z3874⟩,⟨⟨(R u44 Z550 44),(R (R Z5063 u20 20) u84 84),(R u44 Z550 44),(R u44 Z550 44)⟩,⟨Z1759,(R Z5600 u109 109),Z1759,Z1759⟩,⟨(R u57 Z2946 57),(R Z6577 u101 101),(R u57 Z2946 57),(R u57 Z2946 57)⟩,(R Z4459 u120 120)⟩,⟨⟨(R (R (R Z806 u72 72) u76 76) u79 79),(R (R (R Z5149 u20 20) u84 84) u109 109),(R (R (R Z806 u72 72) u76 76) u79 79),(R (R (R Z806 u72 72) u76 76) u79 79)⟩,⟨(R u57 Z2089 57),(R Z5727 u109 109),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3318,Z7014,Z3318,Z3318⟩,(R Z4782 u76 76)⟩,⟨⟨(R Z1127 u94 94),(R Z5265 u120 120),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R u62 Z2367 62),(R (R (R Z5832 u109 109) u117 117) u120 120),(R u62 Z2367 62),(R u62 Z2367 62)⟩,⟨Z3610,(R Z7578 u28 28),Z3610,Z3610⟩,(R (R (R Z4879 u76 76) u109 109) u117 117)⟩⟩,⟨⟨⟨(R u7 Z302 7),Z4996,(R u7 Z302 7),(R u7 Z302 7)⟩,⟨Z1606,Z5492,Z1606,Z1606⟩,⟨Z2706,(R Z6276 u104 104),Z2706,Z2706⟩,(R Z4023 u76 76)⟩,⟨⟨(R (R (R Z646 u69 69) u79 79) u93 93),(R (R Z5096 u20 20) u84 84),(R (R (R Z646 u69 69) u79 79) u93 93),(R (R (R Z646 u69 69) u79 79) u93 93)⟩,⟨Z1830,(R (R Z5629 u109 109) u120 120),Z1830,Z1830⟩,⟨(R u57 Z3021 57),(R Z6712 u119 119),(R u57 Z3021 57),(R u57 Z3021 57)⟩,(R Z4663 u120 120)⟩,⟨⟨(R Z859 u89 89),(R (R (R (R Z5168 u20 20) u84 84) u109 109) u117 117),(R Z859 u89 89),(R Z859 u89 89)⟩,⟨(R (R Z2185 u108 108) u122 122),(R Z5750 u120 120),(R (R Z2185 u108 108) u122 122),(R (R Z2185 u108 108) u122 122)⟩,⟨Z3376,Z7173,Z3376,Z3376⟩,(R (R Z4817 u76 76) u93 93)⟩,⟨⟨(R Z1203 u20 20),(R Z5285 u109 109),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨Z2458,Z5898,Z2458,Z2458⟩,⟨Z3677,(R Z7702 u111 111),Z3677,Z3677⟩,(R (R (R Z4907 u20 20) u84 84) u93 93)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R (R Z4913 u20 20) u84 84) u109 109),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R (R (R (R Z1231 u72 72) u84 84) u87 87) u120 120),(R Z5294 u117 117),(R (R (R (R Z1231 u72 72) u84 84) u87 87) u120 120),(R (R (R (R Z1231 u72 72) u84 84) u87 87) u120 120)⟩,⟨(R Z2478 u64 64),Z5964,(R Z2478 u64 64),(R Z2478 u64 64)⟩,⟨Z3708,(R (R Z7735 u28 28) u101 101),Z3708,Z3708⟩⟩,⟨⟨(R u7 Z337 7),Z5003,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R (R Z1632 u28 28) u64 64),(R Z5511 u93 93),(R (R Z1632 u28 28) u64 64),(R (R Z1632 u28 28) u64 64)⟩,⟨(R (R Z2718 u84 84) u120 120),Z6304,(R (R Z2718 u84 84) u120 120),(R (R Z2718 u84 84) u120 120)⟩,Z4071⟩,⟨⟨Z653,(R (R (R Z5102 u20 20) u84 84) u93 93),Z653,Z653⟩,⟨(R u44 Z1835 44),(R Z5639 u117 117),(R u44 Z1835 44),(R u44 Z1835 44)⟩,⟨(R u57 Z3032 57),Z6749,(R u57 Z3032 57),(R u57 Z3032 57)⟩,(R Z4734 u76 76)⟩,⟨⟨(R u90 Z907 90),(R (R (R Z5174 u20 20) u84 84) u117 117),(R u90 Z907 90),(R u90 Z907 90)⟩,⟨(R u44 Z2196 44),Z5759,(R u44 Z2196 44),(R u44 Z2196 44)⟩,⟨Z3386,Z7200,Z3386,Z3386⟩,(R Z4828 u76 76)⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4931,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1372,Z5431,Z1372,Z1372⟩,⟨(R Z2556 u117 117),Z6040,(R Z2556 u117 117),(R Z2556 u117 117)⟩,⟨Z3782,(R Z7794 u111 111),Z3782,Z3782⟩⟩,⟨⟨(R u65 Z428 65),Z5023,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u99 (R u65 Z1689 65) 99),(R Z5536 u93 93),(R u99 (R u65 Z1689 65) 99),(R u99 (R u65 Z1689 65) 99)⟩,⟨(R u62 Z2790 62),Z6416,(R u62 Z2790 62),(R u62 Z2790 62)⟩,(R (R Z4183 u20 20) u84 84)⟩,⟨⟨(R Z702 u94 94),(R (R (R Z5119 u20 20) u84 84) u109 109),(R Z702 u94 94),(R Z702 u94 94)⟩,⟨Z1924,(R Z5677 u120 120),Z1924,Z1924⟩,⟨(R (R Z3118 u108 108) u122 122),Z6831,(R (R Z3118 u108 108) u122 122),(R (R Z3118 u108 108) u122 122)⟩,(R (R (R Z4753 u20 20) u76 76) u84 84)⟩,⟨⟨Z1032,(R Z5222 u93 93),Z1032,Z1032⟩,⟨(R u44 Z2255 44),(R Z5786 u120 120),(R u44 Z2255 44),(R u44 Z2255 44)⟩,⟨Z3456,(R Z7353 u28 28),Z3456,Z3456⟩,(R Z4847 u76 76)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4967 u93 93),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1455,(R Z5450 u117 117),Z1455,Z1455⟩,⟨(R Z2612 u122 122),Z6120,(R Z2612 u122 122),(R Z2612 u122 122)⟩,Z3833⟩,⟨⟨Z503,Z5045,Z503,Z503⟩,⟨Z1744,(R (R Z5577 u93 93) u117 117),Z1744,Z1744⟩,⟨(R Z2899 u64 64),(R Z6512 u101 101),(R Z2899 u64 64),(R Z2899 u64 64)⟩,(R (R Z4391 u93 93) u109 109)⟩,⟨⟨Z770,(R (R Z5136 u20 20) u84 84),Z770,Z770⟩,⟨(R Z1975 u101 101),(R Z5709 u109 109),(R Z1975 u101 101),(R Z1975 u101 101)⟩,⟨(R u126 (R (R Z3210 u94 94) u122 122) 126),(R Z6926 u101 101),(R u126 (R (R Z3210 u94 94) u122 122) 126),(R u126 (R (R Z3210 u94 94) u122 122) 126)⟩,(R Z4771 u76 76)⟩,⟨⟨Z1089,Z5245,Z1089,Z1089⟩,⟨(R Z2320 u61 61),(R Z5814 u120 120),(R Z2320 u61 61),(R Z2320 u61 61)⟩,⟨Z3545,(R Z7460 u119 119),Z3545,Z3545⟩,(R Z4866 u76 76)⟩⟩,⟨⟨⟨Z247,Z4984,Z247,Z247⟩,⟨Z1554,Z5475,Z1554,Z1554⟩,⟨Z2669,(R Z6216 u104 104),Z2669,Z2669⟩,Z3879⟩,⟨⟨(R u44 Z559 44),(R (R Z5068 u20 20) u84 84),(R u44 Z559 44),(R u44 Z559 44)⟩,⟨Z1764,Z5610,Z1764,Z1764⟩,⟨(R u121 Z2956 121),(R Z6600 u119 119),(R u121 Z2956 121),(R u121 Z2956 121)⟩,(R Z4579 u120 120)⟩,⟨⟨(R u1 Z814 1),(R (R (R Z5154 u20 20) u84 84) u120 120),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u121 Z2123 121),(R Z5734 u117 117),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨Z3335,Z7059,Z3335,Z3335⟩,(R Z4803 u76 76)⟩,⟨⟨(R u7 Z1139 7),Z5271,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u126 Z2391 126),(R Z5850 u120 120),(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3617,(R Z7595 u28 28),Z3617,Z3617⟩,(R (R Z4885 u76 76) u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R (R Z4917 u20 20) u84 84) u117 117),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u57 Z1248 57),Z5301,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R (R Z2504 u104 104) u111 111),Z5980,(R (R Z2504 u104 104) u111 111),(R (R Z2504 u104 104) u111 111)⟩,⟨Z3735,(R (R Z7740 u28 28) u119 119),Z3735,Z3735⟩⟩,⟨⟨(R u7 Z341 7),(R Z5008 u117 117),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1640,(R Z5515 u93 93),Z1640,Z1640⟩,⟨(R Z2743 u61 61),(R Z6328 u101 101),(R Z2743 u61 61),(R Z2743 u61 61)⟩,Z4095⟩,⟨⟨Z669,(R (R (R Z5106 u20 20) u84 84) u93 93),Z669,Z669⟩,⟨(R u99 Z1847 99),Z5656,(R u99 Z1847 99),(R u99 Z1847 99)⟩,⟨(R u121 Z3047 121),Z6762,(R u121 Z3047 121),(R u121 Z3047 121)⟩,(R Z4739 u76 76)⟩,⟨⟨(R Z913 u84 84),(R (R (R Z5179 u20 20) u84 84) u117 117),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R u44 Z2243 44),(R (R Z5765 u109 109) u120 120),(R u44 Z2243 44),(R u44 Z2243 44)⟩,⟨Z3417,(R Z7248 u28 28),Z3417,Z3417⟩,(R Z4832 u76 76)⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4935,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z1389 u89 89),(R Z5435 u109 109),(R Z1389 u89 89),(R Z1389 u89 89)⟩,⟨Z2582,Z6056,Z2582,Z2582⟩,⟨Z3789,(R (R Z7842 u101 101) u119 119),Z3789,Z3789⟩⟩,⟨⟨(R Z461 u26 26),(R Z5029 u109 109),(R Z461 u26 26),(R Z461 u26 26)⟩,⟨(R u99 (R u65 Z1701 65) 99),(R (R Z5547 u93 93) u117 117),(R u99 (R u65 Z1701 65) 99),(R u99 (R u65 Z1701 65) 99)⟩,⟨(R u126 Z2818 126),(R Z6448 u119 119),(R u126 Z2818 126),(R u126 Z2818 126)⟩,Z4203⟩,⟨⟨(R u7 Z710 7),(R (R (R Z5123 u20 20) u84 84) u117 117),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1928,(R Z5685 u109 109),Z1928,Z1928⟩,⟨(R (R Z3123 u108 108) u122 122),(R Z6840 u28 28),(R (R Z3123 u108 108) u122 122),(R (R Z3123 u108 108) u122 122)⟩,(R (R (R Z4757 u20 20) u76 76) u84 84)⟩,⟨⟨Z1049,(R (R Z5227 u93 93) u109 109),Z1049,Z1049⟩,⟨(R u44 Z2259 44),(R (R Z5792 u109 109) u117 117),(R u44 Z2259 44),(R u44 Z2259 44)⟩,⟨Z3471,Z7375,Z3471,Z3471⟩,(R Z4852 u76 76)⟩⟩,⟨⟨⟨Z163,(R (R Z4971 u93 93) u109 109),Z163,Z163⟩,⟨(R Z1469 u61 61),Z5457,(R Z1469 u61 61),(R Z1469 u61 61)⟩,⟨Z2631,Z6136,Z2631,Z2631⟩,Z3860⟩,⟨⟨(R (R (R Z540 u67 67) u76 76) u79 79),(R Z5052 u117 117),(R (R (R Z540 u67 67) u76 76) u79 79),(R (R (R Z540 u67 67) u76 76) u79 79)⟩,⟨Z1752,Z5588,Z1752,Z1752⟩,⟨(R u57 Z2935 57),(R Z6533 u28 28),(R u57 Z2935 57),(R u57 Z2935 57)⟩,Z4427⟩,⟨⟨Z775,(R (R Z5141 u20 20) u84 84),Z775,Z775⟩,⟨Z2044,(R Z5714 u120 120),Z2044,Z2044⟩,⟨(R (R u63 (R Z3232 u61 61) 63) u64 64),(R Z6961 u28 28),(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩,(R Z4775 u76 76)⟩,⟨⟨Z1105,Z5251,Z1105,Z1105⟩,⟨(R u62 Z2354 62),(R (R Z5820 u109 109) u120 120),(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨Z3579,(R Z7486 u111 111),Z3579,Z3579⟩,(R Z4871 u76 76)⟩⟩,⟨⟨⟨Z270,(R Z4988 u120 120),Z270,Z270⟩,⟨(R u63 Z1566 63),Z5479,(R u63 Z1566 63),(R u63 Z1566 63)⟩,⟨Z2677,Z6240,Z2677,Z2677⟩,Z3883⟩,⟨⟨Z606,(R (R (R Z5088 u20 20) u84 84) u93 93),Z606,Z606⟩,⟨(R u103 (R u99 Z1797 99) 103),(R Z5617 u109 109),(R u103 (R u99 Z1797 99) 103),(R u103 (R u99 Z1797 99) 103)⟩,⟨(R (R u121 (R Z2964 u89 89) 121) u122 122),(R Z6668 u101 101),(R (R u121 (R Z2964 u89 89) 121) u122 122),(R (R u121 (R Z2964 u89 89) 121) u122 122)⟩,(R Z4621 u109 109)⟩,⟨⟨(R u1 Z830 1),(R (R Z5159 u20 20) u84 84),(R u1 Z830 1),(R u1 Z830 1)⟩,⟨(R u44 Z2147 44),(R Z5739 u117 117),(R u44 Z2147 44),(R u44 Z2147 44)⟩,⟨Z3352,Z7126,Z3352,Z3352⟩,(R Z4807 u76 76)⟩,⟨⟨(R u7 Z1146 7),Z5275,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u63 Z2407 63),(R Z5858 u117 117),(R u63 Z2407 63),(R u63 Z2407 63)⟩,⟨Z3635,(R Z7650 u28 28),Z3635,Z3635⟩,(R (R Z4891 u76 76) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4923 u93 93),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R (R u90 (R Z1338 u89 89) 90) u122 122),(R Z5308 u117 117),(R (R u90 (R Z1338 u89 89) 90) u122 122),(R (R u90 (R Z1338 u89 89) 90) u122 122)⟩,⟨(R u57 Z2509 57),Z5996,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3754,(R (R Z7761 u28 28) u104 104),Z3754,Z3754⟩⟩,⟨⟨Z387,(R Z5013 u109 109),Z387,Z387⟩,⟨Z1652,(R Z5522 u93 93),Z1652,Z1652⟩,⟨(R u62 Z2774 62),(R Z6348 u119 119),(R u62 Z2774 62),(R u62 Z2774 62)⟩,(R (R Z4131 u20 20) u84 84)⟩,⟨⟨Z678,(R (R (R Z5110 u20 20) u84 84) u93 93),Z678,Z678⟩,⟨(R (R Z1870 u104 104) u108 108),(R Z5664 u109 109),(R (R Z1870 u104 104) u108 108),(R (R Z1870 u104 104) u108 108)⟩,⟨(R u121 Z3060 121),(R Z6788 u104 104),(R u121 Z3060 121),(R u121 Z3060 121)⟩,(R (R Z4743 u76 76) u109 109)⟩,⟨⟨(R Z942 u20 20),(R (R (R Z5184 u20 20) u84 84) u120 120),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨(R u44 Z2247 44),Z5772,(R u44 Z2247 44),(R u44 Z2247 44)⟩,⟨Z3427,(R (R Z7256 u28 28) u119 119),Z3427,Z3427⟩,(R Z4838 u76 76)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4956,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u90 Z1421 90),(R Z5439 u117 117),(R u90 Z1421 90),(R u90 Z1421 90)⟩,⟨Z2596,(R Z6080 u101 101),Z2596,Z2596⟩,Z3806⟩,⟨⟨Z473,(R Z5034 u109 109),Z473,Z473⟩,⟨Z1726,(R (R Z5559 u93 93) u109 109),Z1726,Z1726⟩,⟨(R u63 Z2830 63),(R Z6472 u101 101),(R u63 Z2830 63),(R u63 Z2830 63)⟩,(R Z4243 u120 120)⟩,⟨⟨(R u7 Z719 7),(R (R Z5128 u20 20) u84 84),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1945,(R Z5694 u117 117),Z1945,Z1945⟩,⟨(R u62 Z3193 62),(R Z6853 u111 111),(R u62 Z3193 62),(R u62 Z3193 62)⟩,(R (R (R Z4761 u20 20) u76 76) u84 84)⟩,⟨⟨Z1076,(R (R Z5231 u93 93) u117 117),Z1076,Z1076⟩,⟨Z2297,Z5797,Z2297,Z2297⟩,⟨Z3503,(R Z7445 u28 28),Z3503,Z3503⟩,(R (R Z4856 u76 76) u120 120)⟩⟩,⟨⟨⟨(R (R (R Z189 u67 67) u72 72) u76 76),(R (R Z4975 u93 93) u117 117),(R (R (R Z189 u67 67) u72 72) u76 76),(R (R (R Z189 u67 67) u72 72) u76 76)⟩,⟨(R Z1473 u61 61),(R Z5465 u109 109),(R Z1473 u61 61),(R Z1473 u61 61)⟩,⟨Z2643,Z6176,Z2643,Z2643⟩,Z3866⟩,⟨⟨(R (R Z545 u67 67) u79 79),(R (R Z5060 u20 20) u84 84),(R (R Z545 u67 67) u79 79),(R (R Z545 u67 67) u79 79)⟩,⟨Z1756,Z5592,Z1756,Z1756⟩,⟨(R u57 Z2940 57),(R Z6564 u28 28),(R u57 Z2940 57),(R u57 Z2940 57)⟩,Z4443⟩,⟨⟨Z783,(R (R (R Z5145 u20 20) u84 84) u120 120),Z783,Z783⟩,⟨(R Z2055 u39 39),(R Z5721 u117 117),(R Z2055 u39 39),(R Z2055 u39 39)⟩,⟨(R u126 Z3303 126),(R (R Z6995 u28 28) u101 101),(R u126 Z3303 126),(R u126 Z3303 126)⟩,(R Z4779 u76 76)⟩,⟨⟨(R Z1123 u94 94),Z5261,(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R u62 Z2362 62),(R Z5826 u109 109),(R u62 Z2362 62),(R u62 Z2362 62)⟩,⟨Z3594,(R Z7536 u111 111),Z3594,Z3594⟩,(R (R Z4876 u76 76) u109 109)⟩⟩,⟨⟨⟨(R (R Z295 u69 69) u72 72),Z4993,(R (R Z295 u69 69) u72 72),(R (R Z295 u69 69) u72 72)⟩,⟨(R (R (R (R Z1603 u79 79) u87 87) u93 93) u127 127),Z5488,(R (R (R (R Z1603 u79 79) u87 87) u93 93) u127 127),(R (R (R (R Z1603 u79 79) u87 87) u93 93) u127 127)⟩,⟨Z2694,(R Z6256 u28 28),Z2694,Z2694⟩,(R (R (R Z3979 u20 20) u76 76) u84 84)⟩,⟨⟨Z621,(R (R Z5093 u20 20) u84 84),Z621,Z621⟩,⟨(R u99 (R Z1815 u67 67) 99),(R Z5622 u120 120),(R u99 (R Z1815 u67 67) 99),(R u99 (R Z1815 u67 67) 99)⟩,⟨Z3018,(R (R Z6688 u104 104) u119 119),Z3018,Z3018⟩,(R (R Z4635 u109 109) u117 117)⟩,⟨⟨(R u65 Z849 65),(R (R (R Z5165 u20 20) u84 84) u109 109),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z2171,Z5745,Z2171,Z2171⟩,⟨Z3359,(R Z7144 u119 119),Z3359,Z3359⟩,(R (R Z4813 u76 76) u93 93)⟩,⟨⟨Z1191,(R Z5281 u117 117),Z1191,Z1191⟩,⟨Z2454,(R Z5866 u120 120),Z2454,Z2454⟩,⟨Z3670,(R (R Z7692 u28 28) u104 104),Z3670,Z3670⟩,(R (R Z4901 u76 76) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4927,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1352,(R (R Z5423 u93 93) u109 109),Z1352,Z1352⟩,⟨(R u121 Z2541 121),Z6024,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3775,(R Z7773 u111 111),Z3775,Z3775⟩⟩,⟨⟨(R u65 Z415 65),(R Z5018 u120 120),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R Z1658 u94 94),(R (R Z5528 u93 93) u117 117),(R Z1658 u94 94),(R Z1658 u94 94)⟩,⟨(R u62 Z2783 62),(R Z6400 u119 119),(R u62 Z2783 62),(R u62 Z2783 62)⟩,(R (R (R Z4159 u20 20) u84 84) u109 109)⟩,⟨⟨Z689,(R (R Z5115 u20 20) u84 84),Z689,Z689⟩,⟨(R Z1893 u39 39),Z5670,(R Z1893 u39 39),(R Z1893 u39 39)⟩,⟨Z3102,Z6810,Z3102,Z3102⟩,(R (R Z4747 u76 76) u117 117)⟩,⟨⟨(R (R (R Z966 u67 67) u84 84) u87 87),(R (R (R Z5190 u20 20) u84 84) u120 120),(R (R (R Z966 u67 67) u84 84) u87 87),(R (R (R Z966 u67 67) u84 84) u87 87)⟩,⟨(R u44 Z2251 44),Z5777,(R u44 Z2251 44),(R u44 Z2251 44)⟩,⟨Z3447,(R Z7292 u119 119),Z3447,Z3447⟩,(R Z4842 u76 76)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4960,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R (R Z1445 u76 76) u84 84),Z5445,(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,⟨(R Z2607 u122 122),(R Z6100 u119 119),(R Z2607 u122 122),(R Z2607 u122 122)⟩,Z3826⟩,⟨⟨(R u90 Z485 90),(R Z5039 u120 120),(R u90 Z485 90),(R u90 Z485 90)⟩,⟨Z1739,(R (R Z5568 u93 93) u117 117),Z1739,Z1739⟩,⟨Z2882,(R Z6493 u28 28),Z2882,Z2882⟩,Z4343⟩,⟨⟨(R u7 Z725 7),(R (R Z5132 u20 20) u84 84),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1968,Z5700,Z1968,Z1968⟩,⟨(R u126 Z3198 126),(R Z6876 u104 104),(R u126 Z3198 126),(R u126 Z3198 126)⟩,(R (R (R (R Z4765 u20 20) u76 76) u84 84) u120 120)⟩,⟨⟨Z1081,Z5238,Z1081,Z1081⟩,⟨Z2313,(R Z5803 u117 117),Z2313,Z2313⟩,⟨Z3522,(R (R Z7452 u28 28) u119 119),Z3522,Z3522⟩,(R Z4861 u76 76)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4980,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u62 Z1515 62),(R Z5470 u120 120),(R u62 Z1515 62),(R u62 Z1515 62)⟩,⟨(R Z2661 u119 119),Z6192,(R Z2661 u119 119),(R Z2661 u119 119)⟩,Z3875⟩,⟨⟨Z551,(R (R Z5064 u20 20) u84 84),Z551,Z551⟩,⟨Z1760,Z5601,Z1760,Z1760⟩,⟨(R u57 Z2947 57),(R Z6580 u101 101),(R u57 Z2947 57),(R u57 Z2947 57)⟩,(R Z4523 u109 109)⟩,⟨⟨(R (R Z808 u72 72) u79 79),(R (R Z5150 u20 20) u84 84),(R (R Z808 u72 72) u79 79),(R (R Z808 u72 72) u79 79)⟩,⟨(R u57 Z2095 57),(R (R Z5728 u109 109) u117 117),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3319,(R (R Z7035 u111 111) u119 119),Z3319,Z3319⟩,(R (R Z4799 u76 76) u93 93)⟩,⟨⟨(R Z1128 u94 94),Z5266,(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R u62 Z2368 62),(R (R Z5833 u109 109) u117 117),(R u62 Z2368 62),(R u62 Z2368 62)⟩,⟨Z3613,(R Z7589 u28 28),Z3613,Z3613⟩,(R (R (R Z4880 u76 76) u109 109) u120 120)⟩⟩,⟨⟨⟨(R u7 Z304 7),(R Z4998 u117 117),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1608,(R Z5495 u117 117),Z1608,Z1608⟩,⟨(R (R Z2714 u84 84) u120 120),(R Z6284 u111 111),(R (R Z2714 u84 84) u120 120),(R (R Z2714 u84 84) u120 120)⟩,(R (R Z4033 u76 76) u117 117)⟩,⟨⟨(R (R (R (R Z649 u69 69) u79 79) u93 93) u109 109),(R (R Z5097 u20 20) u84 84),(R (R (R (R Z649 u69 69) u79 79) u93 93) u109 109),(R (R (R (R Z649 u69 69) u79 79) u93 93) u109 109)⟩,⟨Z1831,Z5632,Z1831,Z1831⟩,⟨(R u57 Z3022 57),Z6731,(R u57 Z3022 57),(R u57 Z3022 57)⟩,(R Z4679 u117 117)⟩,⟨⟨Z864,(R (R (R (R Z5169 u20 20) u84 84) u109 109) u120 120),Z864,Z864⟩,⟨(R (R Z2186 u108 108) u122 122),(R Z5753 u109 109),(R (R Z2186 u108 108) u122 122),(R (R Z2186 u108 108) u122 122)⟩,⟨Z3378,Z7179,Z3378,Z3378⟩,(R (R Z4819 u76 76) u93 93)⟩,⟨⟨(R Z1205 u20 20),(R Z5286 u109 109),(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨(R u44 Z2459 44),Z5918,(R u44 Z2459 44),(R u44 Z2459 44)⟩,⟨Z3689,Z7703,Z3689,Z3689⟩,(R (R Z4908 u20 20) u84 84)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p25403 ok25403)
