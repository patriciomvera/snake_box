import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1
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
private def s38889 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3244399) (lf 1130525565012131902) (lf 90117)) (node (lf 8338730055520019054755) (lf 1117019160485757030) (lf 7453367395972985421850) (lf 8338730055520019054755)) (node (lf 58829979639883) (lf 94566456573996) (lf 58829979639883) (lf 58829979639883)) (node (lf 136355549880488) (lf 15033204832) (lf 136355549880488) (lf 136355549880488))) (node (node (lf 221195) (lf 819747500218302504) (lf 7674539163777948139528) (lf 221195)) (node (lf 94569476931722) (lf 112160655638556) (lf 8191264187117543702566) (lf 94569476931722)) (node (lf 123709085573325) (lf 98964503035956) (lf 123709085573325) (lf 123709085573325)) (node (lf 2056371) (lf 1117010363385938006) (lf 2056371) (lf 2056371))) (node (node (lf 12013723795) (lf 918834388870463542) (lf 7453160222693544607756) (lf 12013723795)) (node (lf 93696104730988573316399126) (lf 954855485616898088) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 1777753) (lf 1035933474257109050) (lf 1777753) (lf 1777753)) (node (lf 3416479) (lf 137999716098084) (lf 3416479) (lf 3416479))) (node (node (lf 10403070090) (lf 1106026) (lf 7305631311597431685142) (lf 10403070090)) (node (lf 96114251522628260181950494) (lf 1080956278002286632) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 1013431976714764496) (lf 954868680830386240) (lf 1013431976714764496) (lf 1013431976714764496)) (node (lf 3440955) (lf 1130517865746268182) (lf 3440955) (lf 3440955)))) (node (node (node (lf 1204359) (lf 3424633) (lf 1130534361910591562) (lf 1204359)) (node (lf 810742502000967812) (lf 7084306414808068325404) (lf 7453250305681208459296) (lf 810742502000967812)) (node (lf 44535388872717) (lf 98963160514612) (lf 44535388872717) (lf 44535388872717)) (node (lf 69826572574823) (lf 136355548954736) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 95118293049477) (lf 810742500255236140) (lf 6272640657369000624136) (lf 95118293049477)) (node (lf 1062944631225090188) (lf 8486457122796149047324) (lf 7969903260431649685546) (lf 1062944631225090188)) (node (lf 6107619411) (lf 100062672142390) (lf 6107619411) (lf 6107619411)) (node (lf 8121147447) (lf 131948912345178) (lf 8121147447) (lf 8121147447))) (node (node (lf 810733704834072708) (lf 112159514787898) (lf 7453232280287582666764) (lf 810733704834072708)) (node (lf 8120705079) (lf 864783495888109608) (lf 8120705079) (lf 8120705079)) (node (lf 1117015867454570708) (lf 112156226453562) (lf 1117015867454570708) (lf 1117015867454570708)) (node (lf 3260687) (lf 1130496974085505032) (lf 3260687) (lf 3260687))) (node (node (lf 121506572181645) (lf 112159515033676) (lf 8191102048734865047574) (lf 121506572181645)) (node (lf 5033746499) (lf 8855256905078282829868) (lf 5033746499) (lf 5033746499)) (node (lf 13134604255219358924836) (lf 8855446067257749012544) (lf 13134604255219358924836) (lf 13134604255219358924836)) (node (lf 3195211) (lf 1130525562596212762) (lf 3195211) (lf 3195211)))) (node (node (node (lf 4630618117) (lf 3441023) (lf 6272523563778688778248) (lf 4630618117)) (node (lf 1035927981128999046) (lf 774704904525938716) (lf 7010510435711887654948) (lf 1035927981128999046)) (node (lf 8707854107422429315212) (lf 12080414772) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 62129856913489) (lf 8486466160781729382484) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 1187975) (lf 94567328989228) (lf 7453340364479616499720) (lf 1187975)) (node (lf 16174817425) (lf 1080949679992946716) (lf 8781695118660283990078) (lf 16174817425)) (node (lf 119311307415701) (lf 131953610063926) (lf 119311307415701) (lf 119311307415701)) (node (lf 136905775456473) (lf 8855473106447699329120) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 2214780949) (lf 12886007872) (lf 7010438369321756573716) (lf 2214780949)) (node (lf 34638710399003) (lf 918826691416653864) (lf 34638710399003) (lf 34638710399003)) (node (lf 14832803997) (lf 7114276922) (lf 14832803997) (lf 14832803997)) (node (lf 3490077) (lf 720652914045222924) (lf 3490077) (lf 3490077))) (node (node (lf 1318945) (lf 117657073336406) (lf 7674728322658879438870) (lf 1318945)) (node (lf 55531042021443) (lf 864785693166534700) (lf 55531042021443) (lf 55531042021443)) (node (lf 128108608413863) (lf 117661435084876) (lf 128108608413863) (lf 128108608413863)) (node (lf 3408215) (lf 1130507971080994852) (lf 3408215) (lf 3408215)))) (node (node (node (lf 319495) (lf 85771235835932) (lf 5682272789415183171592) (lf 319495)) (node (lf 128104447402121) (lf 100066027552796) (lf 7453250308979743342630) (lf 128104447402121)) (node (lf 16040730831) (lf 963869282344288308) (lf 16040730831) (lf 16040730831)) (node (lf 974931) (lf 1080980466318524500) (lf 974931) (lf 974931))) (node (node (lf 10805715081) (lf 963869285632622644) (lf 8781559980984648679432) (lf 10805715081)) (node (lf 1482805) (lf 7527082322370501181480) (lf 8781650096957661364312) (lf 1482805)) (node (lf 103367511405016791359471638) (lf 100062672486454) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 69826975227967) (lf 131949851967588) (lf 69826975227967) (lf 69826975227967))) (node (node (lf 729121) (lf 14228185172) (lf 7969759133148945661972) (lf 729121)) (node (lf 4362575901) (lf 92365688356904) (lf 4362575901) (lf 4362575901)) (node (lf 123160269340878) (lf 1117024657037197370) (lf 123160269340878) (lf 123160269340878)) (node (lf 3260715) (lf 1130496974890811412) (lf 3260715) (lf 3260715))) (node (node (lf 123158188531856) (lf 1117015862219309152) (lf 8191075029336124031002) (lf 123158188531856)) (node (lf 12027736546106338197510) (lf 8265060173910305767468) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 66528037642343) (lf 136353669906516) (lf 66528037642343) (lf 66528037642343)) (node (lf 3375461) (lf 855777395541000234) (lf 3375461) (lf 3375461))))) (node (node (node (node (lf 286731) (lf 3375473) (lf 1130525565414785092) (lf 286731)) (node (lf 55528894308389) (lf 131948912394251) (lf 7969903251635556663322) (lf 55528894308389)) (node (lf 99740291233317385788735498) (lf 7084369478396991160372) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 58830516477995) (lf 15435874404) (lf 58830516477995) (lf 58830516477995))) (node (node (lf 1269899) (lf 11275395112) (lf 7305631303900850290696) (lf 1269899)) (node (lf 1417261) (lf 123155772080156) (lf 8191327237512327004198) (lf 1417261)) (node (lf 123709085556881) (lf 1080962874132480052) (lf 123709085556881) (lf 123709085556881)) (node (lf 9224480056518695862450) (lf 1117010363385987158) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 3557007381) (lf 1035927979182309430) (lf 6051225687487578062860) (lf 3557007381)) (node (lf 135802505322647) (lf 1116985074618155048) (lf 135802505322647) (lf 135802505322647)) (node (lf 6510288983) (lf 105561572507706) (lf 6510288983) (lf 6510288983)) (node (lf 3178761) (lf 138001997799494) (lf 3178761) (lf 3178761))) (node (node (lf 33537319477275) (lf 16107044875) (lf 8191075027137100775446) (lf 33537319477275)) (node (lf 12886466742) (lf 7527082324569524437036) (lf 12886466742) (lf 12886466742)) (node (lf 1859683) (lf 954868682575216704) (lf 1859683) (lf 1859683)) (node (lf 3277119) (lf 1130534358420930582) (lf 3277119) (lf 3277119)))) (node (node (node (lf 1335435) (lf 3187075) (lf 1130531064315183192) (lf 1335435)) (node (lf 56628540137507) (lf 756690505345335324) (lf 8560172043696106668064) (lf 56628540137507)) (node (lf 130306155323595) (lf 105565196386356) (lf 130306155323595) (lf 130306155323595)) (node (lf 69826438324303) (lf 9150539935839179931724) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 7526974222789667537028) (lf 11543085067) (lf 7453232278088559411208) (lf 7526974222789667537028)) (node (lf 4228243495) (lf 954848891365916700) (lf 7453367415764194721854) (lf 4228243495)) (node (lf 14430134467) (lf 105565330604086) (lf 14430134467) (lf 14430134467)) (node (lf 7986798679) (lf 1080990361923141722) (lf 7986798679) (lf 7986798679))) (node (node (lf 954862087519248516) (lf 123154631229498) (lf 7674611223571009454092) (lf 954862087519248516)) (node (lf 4362510377) (lf 11275026472) (lf 4362510377) (lf 4362510377)) (node (lf 52232909905995) (lf 1117004865827602490) (lf 52232909905995) (lf 52232909905995)) (node (lf 3227927) (lf 909801899371872264) (lf 3227927) (lf 3227927))) (node (node (lf 990878240020267148) (lf 963886877818667092) (lf 7674611229068567592982) (lf 990878240020267148)) (node (lf 6644392003) (lf 94564040261676) (lf 6644392003) (lf 6644392003)) (node (lf 57731273252903) (lf 105560230625344) (lf 57731273252903) (lf 57731273252903)) (node (lf 3490125) (lf 1130494776672829472) (lf 3490125) (lf 3490125)))) (node (node (node (lf 11074084997) (lf 1105931) (lf 7674476113383164837896) (lf 11074084997)) (node (lf 22542605918217) (lf 774704906270769180) (lf 8781397866791225835556) (lf 22542605918217)) (node (lf 5436465223) (lf 136351522422836) (lf 5436465223) (lf 5436465223)) (node (lf 16175194349) (lf 1117009263874228308) (lf 16175194349) (lf 16175194349))) (node (node (lf 113259362467974) (lf 94567329153068) (lf 8781505937789120135176) (lf 113259362467974)) (node (lf 131954281644176) (lf 1116978477951549468) (lf 8560199086184591867974) (lf 131954281644176)) (node (lf 9002984002601856041108) (lf 918834385582129206) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 136905574121688) (lf 1117015860944126048) (lf 136905574121688) (lf 136905574121688))) (node (node (lf 2214780937) (lf 954868683447631936) (lf 6051225691885624573972) (lf 2214780937)) (node (lf 34638576050203) (lf 954855487093506088) (lf 34638576050203) (lf 34638576050203)) (node (lf 69825498701915) (lf 1080987063388209210) (lf 69825498701915) (lf 69825498701915)) (node (lf 3178789) (lf 1130494775330652172) (lf 3178789) (lf 3178789))) (node (node (lf 53328528777233) (lf 126452897726554) (lf 7674755344256643710998) (lf 53328528777233)) (node (lf 11953940561512599404548) (lf 9150449846254446313516) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 131407143297191) (lf 126457528238156) (lf 131407143297191) (lf 131407143297191)) (node (lf 3391835) (lf 1130525563267301412) (lf 3391835) (lf 3391835)))) (node (node (node (lf 1368199) (lf 85771235917852) (lf 6272568599774962565128) (lf 1368199)) (node (lf 15637749897) (lf 918820090991296540) (lf 8781415882289246978086) (lf 15637749897)) (node (lf 14966972615) (lf 8855401024664405458996) (lf 14966972615) (lf 14966972615)) (node (lf 811059) (lf 1080980467258097748) (lf 811059) (lf 811059))) (node (node (lf 14027071633) (lf 98965107064884) (lf 8560262102494514708488) (lf 14027071633)) (node (lf 99517816152213) (lf 8264952085320225423400) (lf 99517816152213) (lf 99517816152213)) (node (lf 122610110881943) (lf 1080963973644107830) (lf 122610110881943) (lf 122610110881943)) (node (lf 14093884496544902529086) (lf 126452293779558) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 50029859676187) (lf 14362435670) (lf 7674755343157132083220) (lf 50029859676187)) (node (lf 1564735) (lf 1008898682219397160) (lf 1564735) (lf 1564735)) (node (lf 53332689952801) (lf 116561118134336) (lf 53332689952801) (lf 53332689952801)) (node (lf 3457325) (lf 1130517865612050452) (lf 3457325) (lf 3457325))) (node (node (lf 2886000675) (lf 126452897726564) (lf 7305658335394219212826) (lf 2886000675)) (node (lf 118211393151171) (lf 9150539918246993887276) (lf 118211393151171) (lf 118211393151171)) (node (lf 62129454227497) (lf 14362116182) (lf 62129454227497) (lf 62129454227497)) (node (lf 3506533) (lf 1130514568553513002) (lf 3506533) (lf 3506533))))) (node (node (node (node (lf 548899) (lf 3482023) (lf 1130522267014070342) (lf 548899)) (node (lf 99517145063587) (lf 9329164394) (lf 8781695098869074690074) (lf 99517145063587)) (node (lf 927853687049044106) (lf 9150404814656219037748) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 13355992207350703931434) (lf 1032292) (lf 13355992207350703931434) (lf 13355992207350703931434))) (node (node (lf 24740152582149) (lf 92368305602600) (lf 8191075019440519381000) (lf 24740152582149)) (node (lf 11068316684945203691532) (lf 136349911810076) (lf 7305766430581369323562) (lf 11068316684945203691532)) (node (lf 1080978823360118928) (lf 1080962875072053300) (lf 1080978823360118928) (lf 1080978823360118928)) (node (lf 958517) (lf 123152013983834) (lf 958517) (lf 958517))) (node (node (lf 83418980840616371454885892) (lf 1080963975456096310) (lf 8781343810401557757964) (lf 83418980840616371454885892)) (node (lf 1107986125593821334) (lf 7822284270745919422504) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 8120901717) (lf 737338) (lf 8120901717) (lf 8120901717)) (node (lf 3178765) (lf 138004682154094) (lf 3178765) (lf 3178765))) (node (node (lf 10478020865789331144716) (lf 1106046) (lf 7010501420816051503126) (lf 10478020865789331144716)) (node (lf 4362592289) (lf 810742497637990444) (lf 4362592289) (lf 4362592289)) (node (lf 15504007363) (lf 8855401031261475225664) (lf 15504007363) (lf 15504007363)) (node (lf 3547567) (lf 765696606900404250) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1597603) (lf 3416479) (lf 1071984262515638376) (lf 1597603)) (node (lf 88859811120685952419553286) (lf 8855193845887406506012) (lf 7969903254934091546656) (lf 88859811120685952419553286)) (node (lf 130306155323589) (lf 8855301945472603127860) (lf 130306155323589) (lf 130306155323589)) (node (lf 110621361574202983892762670) (lf 1035940071327170636) (lf 110621361574202983892762670) (lf 110621361574202983892762670))) (node (node (lf 139275) (lf 954857688331354156) (lf 7010528434717234380808) (lf 139275)) (node (lf 11611218065) (lf 1008892085552283676) (lf 7674755366246876266558) (lf 11611218065)) (node (lf 12544308436063486623812) (lf 112162400469046) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 16712130775) (lf 136347495776346) (lf 16712130775) (lf 16712130775))) (node (node (lf 5838921751) (lf 7114014727) (lf 7453340366678639755276) (lf 5838921751)) (node (lf 8120606761) (lf 11275157544) (lf 8120606761) (lf 8120606761)) (node (lf 12765696389844703002698) (lf 116554944118842) (lf 12765696389844703002698) (lf 12765696389844703002698)) (node (lf 3195163) (lf 1130517864806744072) (lf 3195163) (lf 3195163))) (node (node (lf 4228128799) (lf 1117009265149542484) (lf 7453340372176197894166) (lf 4228128799)) (node (lf 15235326147) (lf 94565114003500) (lf 15235326147) (lf 15235326147)) (node (lf 108203214782563847118798918) (lf 8855473088855513284672) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3342673) (lf 1130514567882424352) (lf 3342673) (lf 3342673)))) (node (node (node (lf 13221601413) (lf 810733704162213916) (lf 6124985639985762959368) (lf 13221601413)) (node (lf 2751766537) (lf 7822230220953321111580) (lf 8781505953182282924068) (lf 2751766537)) (node (lf 6375989323) (lf 7896161325630509187124) (lf 6375989323) (lf 6375989323)) (node (lf 132507057856721) (lf 116555346903124) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 5435957261) (lf 98965375107124) (lf 8781532959386884407304) (lf 5435957261)) (node (lf 3959873587) (lf 94569274638376) (lf 8781695123058330501190) (lf 3959873587)) (node (lf 48934106488855) (lf 918834387998048310) (lf 48934106488855) (lf 48934106488855)) (node (lf 1007707) (lf 126450951569508) (lf 1007707) (lf 1007707))) (node (node (lf 5972877321) (lf 105559827677195) (lf 6051252713483388846100) (lf 5972877321)) (node (lf 94905178124558541550600218) (lf 963862685274521640) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 105784551419033653416149022) (lf 8456536122) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3211559) (lf 1130514566540247052) (lf 3211559) (lf 3211559))) (node (node (lf 87046201075363972919820304) (lf 131950724382810) (lf 8781623039076013375510) (lf 87046201075363972919820304)) (node (lf 954875284410613892) (lf 11543461932) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 8781695141208057757862) (lf 13691240524) (lf 8781695141208057757862) (lf 8781695141208057757862)) (node (lf 3162463) (lf 1130512369261789222) (lf 3162463) (lf 3162463)))) (node (node (node (lf 9740061023700435124228) (lf 1080949681536499740) (lf 7674521149379438624776) (lf 9740061023700435124228)) (node (lf 58827831877675) (lf 85769020981276) (lf 8191210143922015158310) (lf 58827831877675)) (node (lf 1712209) (lf 98964502954036) (lf 1712209) (lf 1712209)) (node (lf 2007267) (lf 117654858448982) (lf 2007267) (lf 2007267))) (node (node (lf 1812127763) (lf 1116991672963498036) (lf 6051198665889813790732) (lf 1812127763)) (node (lf 134152566636692) (lf 8855247895680004816936) (lf 134152566636692) (lf 134152566636692)) (node (lf 118211661586583) (lf 1116992771602710582) (lf 118211661586583) (lf 118211661586583)) (node (lf 3187075) (lf 1117024657037197418) (lf 3187075) (lf 3187075))) (node (node (lf 50031738740763) (lf 15033171979) (lf 7010456384819777716246) (lf 50031738740763)) (node (lf 69823350956063) (lf 1035920280117870632) (lf 69823350956063) (lf 69823350956063)) (node (lf 123710025212065) (lf 12885721152) (lf 123710025212065) (lf 123710025212065)) (node (lf 3424565) (lf 1130491477466808342) (lf 3424565) (lf 3424565))) (node (node (lf 11476967587) (lf 131948912345099) (lf 8560036932408750424090) (lf 11476967587)) (node (lf 963883583311200390) (lf 1008900881242652716) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 132506789404841) (lf 14362329174) (lf 132506789404841) (lf 132506789404841)) (node (lf 3424615) (lf 1130531061228175402) (lf 3424615) (lf 3424615))))) (node (node (node (node (lf 1204357) (lf 3424627) (lf 1130517869235929162) (lf 1204357)) (node (lf 99517413499013) (lf 136348771008632) (lf 7453223284083444187168) (lf 99517413499013)) (node (lf 1679437) (lf 963869282075623476) (lf 1679437) (lf 1679437)) (node (lf 131957301805228) (lf 15436071014) (lf 131957301805228) (lf 131957301805228))) (node (node (lf 81000834017446539126980612) (lf 92368305733672) (lf 7453223270889304653832) (lf 81000834017446539126980612)) (node (lf 11611185293) (lf 8486421093999130017820) (lf 7453367404769078444074) (lf 11611185293)) (node (lf 1728595) (lf 963870381587251254) (lf 1728595) (lf 1728595)) (node (lf 2023543) (lf 1117015860944044122) (lf 2023543) (lf 2023543))) (node (node (lf 99516339626117) (lf 100064887291958) (lf 7453205258689818394636) (lf 99516339626117)) (node (lf 450613) (lf 864783494143279144) (lf 450613) (lf 450613)) (node (lf 136904298930391) (lf 868410) (lf 136904298930391) (lf 136904298930391)) (node (lf 3326221) (lf 1130488177992351752) (lf 3326221) (lf 3326221))) (node (node (lf 86322065875085) (lf 1008918476045942860) (lf 7305658333195195957270) (lf 86322065875085)) (node (lf 12953567392) (lf 810742499382820908) (lf 12953567392) (lf 12953567392)) (node (lf 57731139018789) (lf 1116998268757950528) (lf 57731139018789) (lf 57731139018789)) (node (lf 3227975) (lf 1130512368456482842) (lf 3227975) (lf 3227975)))) (node (node (node (lf 2483101701) (lf 3539325) (lf 5682227753418909384712) (lf 2483101701)) (node (lf 127005875298467) (lf 6715389547731715719196) (lf 8191327234213792120864) (lf 127005875298467)) (node (lf 8707854109071898132676) (lf 116560312827956) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 16108085454) (lf 1035940072937799756) (lf 16108085454) (lf 16108085454))) (node (node (lf 647179) (lf 1008900883859898412) (lf 7674611221371986198536) (lf 647179)) (node (lf 16174653585) (lf 85769021325340) (lf 8781587032269226901566) (lf 16174653585)) (node (lf 119311307530389) (lf 123157516910646) (lf 119311307530389) (lf 119311307530389)) (node (lf 16577650871) (lf 1035951066443448416) (lf 16577650871) (lf 16577650871))) (node (node (lf 117657878806662) (lf 131950724382778) (lf 8781695091172493295628) (lf 117657878806662)) (node (lf 991297) (lf 7896125290236420390952) (lf 991297) (lf 991297)) (node (lf 15101305045) (lf 1008923970718318650) (lf 15101305045) (lf 15101305045)) (node (lf 3326235) (lf 1130534357481406472) (lf 3326235) (lf 3326235))) (node (node (lf 6375596059) (lf 1008923973604081750) (lf 8560145016600784257046) (lf 6375596059)) (node (lf 14161633475) (lf 105564659515436) (lf 14161633475) (lf 14161633475)) (node (lf 131407277777095) (lf 105561572851776) (lf 131407277777095) (lf 131407277777095)) (node (lf 3473749) (lf 1130531060557086752) (lf 3473749) (lf 3473749)))) (node (node (node (lf 7231862348606289805445) (lf 10470121500) (lf 7674512142180183867400) (lf 7231862348606289805445)) (node (lf 92919941079177) (lf 810733701947621404) (lf 8781587017975575740452) (lf 92919941079177)) (node (lf 7449862223) (lf 954862084163272756) (lf 7449862223) (lf 7449862223)) (node (lf 1085498367919587536) (lf 1035944469642133588) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 9731940489) (lf 12080734260) (lf 7674755336560062316552) (lf 9731940489)) (node (lf 12148170899) (lf 774711503340535848) (lf 8191327260602071187536) (lf 12148170899)) (node (lf 52232641372183) (lf 1035927976699183158) (lf 52232641372183) (lf 52232641372183)) (node (lf 2056413) (lf 131948912394340) (lf 2056413) (lf 2056413))) (node (node (lf 172041) (lf 1116998270033264704) (lf 7453223277486374420500) (lf 172041)) (node (lf 4094124077) (lf 8855401018067335692328) (lf 4094124077) (lf 4094124077)) (node (lf 123710025162959) (lf 126452293746746) (lf 123710025162959) (lf 123710025162959)) (node (lf 3326247) (lf 675621316220600340) (lf 3326247) (lf 3326247))) (node (node (lf 123708011454609) (lf 9329164378) (lf 6051252716781923729434) (lf 123708011454609)) (node (lf 116561924366468) (lf 11543593004) (lf 116561924366468) (lf 116561924366468)) (node (lf 1908841) (lf 14227898452) (lf 1908841) (lf 1908841)) (node (lf 3408225) (lf 1130522264866586662) (lf 3408225) (lf 3408225)))) (node (node (node (lf 92368171745412) (lf 85771236130844) (lf 5903651732698609958920) (lf 92368171745412)) (node (lf 90067113590792198824411146) (lf 105563585773596) (lf 7453376409769309945894) (lf 90067113590792198824411146)) (node (lf 12396644407632502292496) (lf 1035926877187637300) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 2023635) (lf 1008923970986836054) (lf 2023635) (lf 2023635))) (node (node (lf 10403094675) (lf 100064886734902) (lf 7674512144379207122956) (lf 10403094675)) (node (lf 3691307031) (lf 100066832859176) (lf 3691307031) (lf 3691307031)) (node (lf 9076798002144061571222) (lf 963875879145439290) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 3260675) (lf 137997837049864) (lf 3260675) (lf 3260675))) (node (node (lf 85232590957989897477251082) (lf 1138788) (lf 8781343815899115896854) (lf 85232590957989897477251082)) (node (lf 69823216705567) (lf 9150620980841263448104) (lf 69823216705567) (lf 69823216705567)) (node (lf 123709890961617) (lf 136352327729216) (lf 123709890961617) (lf 123709890961617)) (node (lf 3227961) (lf 1130507970141470742) (lf 3227961) (lf 3227961))) (node (node (lf 12013854883) (lf 8456536075) (lf 7305766421785276301338) (lf 12013854883)) (node (lf 8486466157489704943750) (lf 1035922479409578028) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1117024664621465768) (lf 868442) (lf 1117024664621465768) (lf 1117024664621465768)) (node (lf 3457387) (lf 1130512370872401982) (lf 3457387) (lf 3457387)))))) (node (node (node (node (node (lf 155653) (lf 3285391) (lf 1130531062570352702) (lf 155653)) (node (lf 1351717) (lf 126452897923174) (lf 7453376403172240179226) (lf 1351717)) (node (lf 58829979607107) (lf 9150666019036560490540) (lf 58829979607107) (lf 58829979607107)) (node (lf 61030076801099) (lf 15033253984) (lf 61030076801099) (lf 61030076801099))) (node (node (lf 352267) (lf 819747500486737960) (lf 6051252706886319079432) (lf 352267)) (node (lf 11544125578) (lf 116558702215196) (lf 8560199068592405823526) (lf 11544125578)) (node (lf 132505178595533) (lf 1035926877456089140) (lf 132505178595533) (lf 132505178595533)) (node (lf 1859795) (lf 117656200708182) (lf 1859795) (lf 1859795))) (node (node (lf 14161207443) (lf 963870384875814966) (lf 7674521151578461880332) (lf 14161207443)) (node (lf 105015642841255) (lf 92365017006120) (lf 105015642841255) (lf 105015642841255)) (node (lf 53332287348821) (lf 105560230330426) (lf 53332287348821) (lf 53332287348821)) (node (lf 3482023) (lf 137999850315814) (lf 3482023) (lf 3482023))) (node (node (lf 1286173) (lf 868363) (lf 7453205264187376533526) (lf 1286173)) (node (lf 12886466742) (lf 1116985075021316136) (lf 12886466742) (lf 12886466742)) (node (lf 1013431976714764448) (lf 8486457142587358347328) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 3506491) (lf 1130522263792844822) (lf 3506491) (lf 3506491)))) (node (node (node (lf 1335431) (lf 3449251) (lf 1130525566220091472) (lf 1335431)) (node (lf 810742502202318980) (lf 92369446043676) (lf 7969849211738563002400) (lf 810742502202318980)) (node (lf 1495239061920104460) (lf 1080962874132086836) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 69826572574799) (lf 16107159664) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 112710479093893) (lf 94567328596012) (lf 7010510420318724866056) (lf 112710479093893)) (node (lf 3154468903) (lf 954848890023739420) (lf 8191264189316566958122) (lf 3154468903)) (node (lf 14430150867) (lf 1080963973643714614) (lf 14430150867) (lf 14430150867)) (node (lf 8523800679) (lf 136347495727194) (lf 8523800679) (lf 8523800679))) (node (node (lf 954848892909928580) (lf 116557561364538) (lf 7010528436916257636364) (lf 954848892909928580)) (node (lf 450601) (lf 112161460944936) (lf 450601) (lf 450601)) (node (lf 136354006221012) (lf 1008918473160097850) (lf 136354006221012) (lf 136354006221012)) (node (lf 3293455) (lf 1130507969201946632) (lf 3293455) (lf 3293455))) (node (node (lf 720662262378037388) (lf 1080976068271767563) (lf 8781397859094644441110) (lf 720662262378037388)) (node (lf 5570617411) (lf 11543199788) (lf 5570617411) (lf 5570617411)) (node (lf 1892455) (lf 9150593972437638709312) (lf 1892455) (lf 1892455)) (node (lf 3244363) (lf 1130531060154433562) (lf 3244363) (lf 3244363)))) (node (node (node (lf 2483200005) (lf 3473791) (lf 7010393326728413020168) (lf 2483200005)) (node (lf 1035927981061849222) (lf 774704904928591900) (lf 7453232293481722200100) (lf 1035927981061849222)) (node (lf 8707854109071898083468) (lf 126455917625396) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 1657386792662138960) (lf 8855401042256591503444) (lf 1657386792662138960) (lf 1657386792662138960))) (node (node (lf 1695889) (lf 1080958476085461003) (lf 7674701293364533772296) (lf 1695889)) (node (lf 105564660367504) (lf 1116978477548781596) (lf 7969930296323065118788) (lf 105564660367504)) (node (lf 121510330671253) (lf 136351656640566) (lf 121510330671253) (lf 121510330671253)) (node (lf 136905708437736) (lf 9150621011627589025888) (lf 136905708437736) (lf 136905708437736))) (node (node (lf 1543675913) (lf 12885426187) (lf 7453160227091591118868) (lf 1543675913)) (node (lf 33539064422427) (lf 7896161319033439420456) (lf 33539064422427) (lf 33539064422427)) (node (lf 14832738461) (lf 131948912263226) (lf 14832738461) (lf 14832738461)) (node (lf 3522845) (lf 720652914447876108) (lf 3522845) (lf 3522845))) (node (node (lf 6509830175) (lf 123151745499147) (lf 8191237156723686408214) (lf 6509830175)) (node (lf 55531042086981) (lf 8486367059599694495788) (lf 55531042086981) (lf 55531042086981)) (node (lf 131407143526599) (lf 13690945612) (lf 131407143526599) (lf 131407143526599)) (node (lf 3424599) (lf 1130512369127571492) (lf 3424599) (lf 3424599)))) (node (node (node (lf 581639) (lf 1008892087766876188) (lf 5903633718300100444168) (lf 581639)) (node (lf 11342749833) (lf 819740901202378780) (lf 7674611237864660615206) (lf 11342749833)) (node (lf 13893198023) (lf 8265105214304626065460) (lf 13893198023) (lf 13893198023)) (node (lf 1007715) (lf 1117009263874359380) (lf 1007715) (lf 1007715))) (node (node (lf 1187977) (lf 98965375369268) (lf 8191291192222633558024) (lf 1187977)) (node (lf 3557187621) (lf 7822230227550390878248) (lf 8781695132953935151192) (lf 3557187621)) (node (lf 119311441748167) (lf 1035927976967716918) (lf 119311441748167) (lf 119311441748167)) (node (lf 69826975096895) (lf 136347898544228) (lf 69826975096895) (lf 69826975096895))) (node (node (lf 729097) (lf 14227767307) (lf 7453340371076686266388) (lf 729097)) (node (lf 4094074925) (lf 92366091010088) (lf 4094074925) (lf 4094074925)) (node (lf 14967029966) (lf 131949851967546) (lf 14967029966) (lf 14967029966)) (node (lf 3309867) (lf 1130507970007253012) (lf 3309867) (lf 3309867))) (node (node (lf 1335331) (lf 123154363039840) (lf 7453223280784909303834) (lf 1335331)) (node (lf 12027736550504384708614) (lf 9150503889449974857772) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 62129454243881) (lf 14228111444) (lf 62129454243881) (lf 62129454243881)) (node (lf 3391845) (lf 1130507971483648042) (lf 3391845) (lf 3391845))))) (node (node (node (node (lf 548875) (lf 3408241) (lf 1130534361507938372) (lf 548875)) (node (lf 55528894341157) (lf 131950724382826) (lf 8191264180520473935898) (lf 55528894341157)) (node (lf 113813212455107) (lf 100067638165556) (lf 113813212455107) (lf 113813212455107)) (node (lf 13355992209000575549514) (lf 868452) (lf 13355992209000575549514) (lf 13355992209000575549514))) (node (node (lf 1400971) (lf 11275427880) (lf 7453205256490795139080) (lf 1400971)) (node (lf 33538124898341) (lf 10469802012) (lf 8560262118987189125158) (lf 33538124898341)) (node (lf 132505178579089) (lf 1116991671688314932) (lf 132505178579089) (lf 132505178579089)) (node (lf 991349) (lf 9150666042126304673878) (lf 991349) (lf 991349))) (node (node (lf 5704491029) (lf 100064618692662) (lf 6125012663782550487052) (lf 5704491029)) (node (lf 855784546461073558) (lf 92367432925224) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 8120901719) (lf 13690830906) (lf 8120901719) (lf 8120901719)) (node (lf 3211529) (lf 138002266234954) (lf 3211529) (lf 3211529))) (node (node (lf 15944730714125) (lf 16107266160) (lf 8560009908611962896406) (lf 15944730714125)) (node (lf 1564854) (lf 7822230229749414133804) (lf 1564854) (lf 1564854)) (node (lf 6913040483) (lf 963875880085143616) (lf 6913040483) (lf 6913040483)) (node (lf 3309887) (lf 1130491477735243802) (lf 3309887) (lf 3309887)))) (node (node (node (lf 1597579) (lf 3219847) (lf 1130534362850115672) (lf 1597579)) (node (lf 56628540203047) (lf 8264898035527627112476) (lf 7453376406470775062560) (lf 56628540203047)) (node (lf 114912724082829) (lf 7822284277342989189172) (lf 114912724082829) (lf 114912724082829)) (node (lf 69826438324271) (lf 963882476483821644) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 7527046280383705464964) (lf 11543863340) (lf 7674593206973476683784) (lf 7527046280383705464964)) (node (lf 7449468967) (lf 1035913683048022044) (lf 8781532989073698357310) (lf 7449468967)) (node (lf 14430134419) (lf 864791190053584950) (lf 14430134419) (lf 14430134419)) (node (lf 7986798647) (lf 1117019159478976602) (lf 7986798647) (lf 7986798647))) (node (node (lf 1237015) (lf 9328951354) (lf 8191120057635816423436) (lf 1237015)) (node (lf 532533) (lf 123156577386536) (lf 532533) (lf 532533)) (node (lf 52232909905947) (lf 112158642372666) (lf 52232909905947) (lf 52232909905947)) (node (lf 3277079) (lf 1103492968507588616) (lf 3277079) (lf 3277079))) (node (node (lf 990879889489035404) (lf 116557561413716) (lf 8191120063133374562326) (lf 990879889489035404)) (node (lf 13356277955) (lf 1008900880973905964) (lf 13356277955) (lf 13356277955)) (node (lf 56631493189671) (lf 1080969471202197568) (lf 56631493189671) (lf 56631493189671)) (node (lf 3178833) (lf 1130496975696117792) (lf 3178833) (lf 3178833)))) (node (node (node (lf 13221568645) (lf 756690508633669660) (lf 5534689829625983565832) (lf 13221568645)) (node (lf 2751782921) (lf 7084360458003596869660) (lf 7453250307880231714852) (lf 2751782921)) (node (lf 6376005711) (lf 12080627764) (lf 6376005711) (lf 6376005711)) (node (lf 132507192074449) (lf 1008922871475208276) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 1187857) (lf 819754097288069172) (lf 7453367386077380771848) (lf 1187857)) (node (lf 131954281611408) (lf 6641602578033813061672) (lf 8781560015069509140550) (lf 131954281611408)) (node (lf 9003002017000365523092) (lf 8486421108292781178934) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 2056315) (lf 9150666047623862812768) (lf 2056315) (lf 2056315))) (node (node (lf 270359) (lf 963875882702389312) (lf 6125012668180596998164) (lf 270359)) (node (lf 32439015923739) (lf 8855392010868080934952) (lf 32439015923739) (lf 32439015923739)) (node (lf 69825498701911) (lf 123153758814266) (lf 69825498701911) (lf 69825498701911)) (node (lf 3195173) (lf 1130496974353940492) (lf 3195173) (lf 3195173))) (node (node (lf 53330676293661) (lf 126453166162010) (lf 8191291199919214952470) (lf 53330676293661)) (node (lf 117111747289283) (lf 112161729380396) (lf 117111747289283) (lf 117111747289283)) (node (lf 135805189808295) (lf 13691076684) (lf 135805189808295) (lf 135805189808295)) (node (lf 3440987) (lf 1130534359360454692) (lf 3440987) (lf 3440987)))) (node (node (node (lf 1630343) (lf 1035913685262712860) (lf 7010438362724686807048) (lf 1630343)) (node (lf 1044928033423917192) (lf 85767947239452) (lf 7305766428382346068006) (lf 1044928033423917192)) (node (lf 16040714439) (lf 963869284760207412) (lf 16040714439) (lf 16040714439)) (node (lf 679987) (lf 1117009264277127252) (lf 679987) (lf 679987))) (node (node (lf 1712273) (lf 98965375500340) (lf 8781623031379431981064) (lf 1712273)) (node (lf 134152566751396) (lf 810740298614734888) (lf 134152566751396) (lf 134152566751396)) (node (lf 135804250415303) (lf 1116992771199942710) (lf 135804250415303) (lf 135804250415303)) (node (lf 14093884496544902398014) (lf 9150666050922397696102) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 50029725442067) (lf 1106010) (lf 5903651740395191353366) (lf 50029725442067)) (node (lf 35738356244535) (lf 1008898682622050344) (lf 35738356244535) (lf 35738356244535)) (node (lf 1585320401457315920) (lf 117660629778496) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3522861) (lf 1130525562193559572) (lf 3522861) (lf 3522861))) (node (node (lf 3422904355) (lf 7114358795) (lf 7453232287984164061210) (lf 3422904355)) (node (lf 127007486173379) (lf 9150548925446248644652) (lf 127007486173379) (lf 127007486173379)) (node (lf 66527500738601) (lf 14362165334) (lf 66527500738601) (lf 66527500738601)) (node (lf 3539301) (lf 1130517867088445482) (lf 3539301) (lf 3539301))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3506545) (lf 1130525565549002822) (lf 77978150488493595035746308)) (node (lf 99517413499043) (lf 1117024658043895920) (lf 6125057710773940551712) (lf 99517413499043)) (node (lf 113263389532298) (lf 12080070708) (lf 113263389532298) (lf 113263389532298)) (node (lf 16175177933) (lf 15435907174) (lf 16175177933) (lf 16175177933))) (node (node (lf 42334217805837) (lf 92368305684520) (lf 8560009900915381501960) (lf 42334217805837)) (node (lf 1351112876580175884) (lf 10470015004) (lf 7453340383171314171946) (lf 1351112876580175884)) (node (lf 8855446076609906966672) (lf 1116991672091082804) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 2040053) (lf 1035951066443415642) (lf 2040053) (lf 2040053))) (node (node (lf 99516339626131) (lf 1116992772206690358) (lf 6051252709085342334988) (lf 99516339626131)) (node (lf 1107989974220062870) (lf 7896071247040891846696) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 8120967257) (lf 15033172026) (lf 8120967257) (lf 8120967257)) (node (lf 3195149) (lf 1130480481410842632) (lf 3195149) (lf 3195149))) (node (node (lf 10478020867438799912972) (lf 1032203) (lf 7674584207470803320854) (lf 10478020867438799912972)) (node (lf 4362575905) (lf 8486313016404165951532) (lf 4362575905) (lf 4362575905)) (node (lf 15504007331) (lf 9150548936441364922432) (lf 15504007331) (lf 15504007331)) (node (lf 3178821) (lf 1130496975293464602) (lf 3178821) (lf 3178821)))) (node (node (node (lf 7158066364012550996100) (lf 3441021) (lf 1130534363923857512) (lf 7158066364012550996100)) (node (lf 88859811120685952352403462) (lf 9150341751067296202780) (lf 8191264183819008819232) (lf 88859811120685952352403462)) (node (lf 121510062301325) (lf 9150449850652492824628) (lf 121510062301325) (lf 121510062301325)) (node (lf 132507192058063) (lf 1117004865827799116) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 253969) (lf 963864887586111532) (lf 7231889363602151653384) (lf 253969)) (node (lf 16174653609) (lf 9150593952646429409308) (lf 7969903271426765963326) (lf 16174653609)) (node (lf 12544308436063486623764) (lf 116560447045686) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 16712130743) (lf 8456585306) (lf 16712130743) (lf 16712130743))) (node (node (lf 84023517546408279781031942) (lf 9060565050) (lf 8781505939988143390732) (lf 84023517546408279781031942)) (node (lf 991285) (lf 131952670539816) (lf 991285) (lf 991285)) (node (lf 12765696389844703002650) (lf 116555346772026) (lf 12765696389844703002650) (lf 12765696389844703002650)) (node (lf 3244315) (lf 1130522262853320712) (lf 3244315) (lf 3244315))) (node (node (lf 6375612447) (lf 116557561708628) (lf 7674701301061115166742) (lf 6375612447)) (node (lf 13624729795) (lf 1080958476085575724) (lf 13624729795) (lf 13624729795)) (node (lf 108203214782563847118798886) (lf 9150620994035402981440) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3375445) (lf 1130517866417356832) (lf 3375445) (lf 3375445)))) (node (node (node (lf 11074183301) (lf 819740897712504843) (lf 7010429355525432049672) (lf 11074183301)) (node (lf 57727112224777) (lf 7896017197248293535772) (lf 7674737337554715590692) (lf 57727112224777)) (node (lf 7449731147) (lf 954862083089530932) (lf 7449731147) (lf 7449731147)) (node (lf 16175177961) (lf 1080980466318475348) (lf 16175177961) (lf 16175177961))) (node (node (lf 2214731785) (lf 864790093830291508) (lf 7453376393276635529224) (lf 2214731785)) (node (lf 3691405331) (lf 774711500924616744) (lf 8191327257303536304202) (lf 3691405331)) (node (lf 52232641470535) (lf 954863183674900534) (lf 52232641470535) (lf 52232641470535)) (node (lf 1007675) (lf 1080990361923141732) (lf 1007675) (lf 1007675))) (node (node (lf 729111) (lf 105562445217856) (lf 6272613642368306118676) (lf 729111)) (node (lf 94905178115550791936065562) (lf 8265105207707556298792) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 105785658228184424664121374) (lf 126450951569466) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 3227943) (lf 1130517865075179532) (lf 3227943) (lf 3227943))) (node (node (lf 106113677893777) (lf 136347495645195) (lf 8560289131788860375062) (lf 106113677893777)) (node (lf 112163408068740) (lf 123156845821996) (lf 112163408068740) (lf 112163408068740)) (node (lf 9076843046387410583718) (lf 117661971955796) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3211615) (lf 1103492970520854566) (lf 3211615) (lf 3211615)))) (node (node (node (lf 756683911430455428) (lf 1080949681804935196) (lf 7969669054559328321544) (lf 756683911430455428)) (node (lf 32438747488291) (lf 1080949679992553500) (lf 8560145025396877279270) (lf 32438747488291)) (node (lf 62128917192783) (lf 1008905279289163828) (lf 62128917192783) (lf 62128917192783)) (node (lf 2007219) (lf 1080981565830021206) (lf 2007219) (lf 2007219))) (node (node (lf 3422773267) (lf 98965107228724) (lf 6272559594774731063308) (lf 3422773267)) (node (lf 1499191) (lf 9150395800859894513704) (lf 1499191) (lf 1499191)) (node (lf 122609976533143) (lf 12885426234) (lf 122609976533143) (lf 122609976533143)) (node (lf 3195139) (lf 131949851967594) (lf 3195139) (lf 3195139))) (node (node (lf 50031738707987) (lf 15033524320) (lf 7453178242589612261398) (lf 50031738707987)) (node (lf 34638576148511) (lf 92366091092008) (lf 34638576148511) (lf 34638576148511)) (node (lf 123710025179345) (lf 126456722931776) (lf 123710025179345) (lf 123710025179345)) (node (lf 3473717) (lf 1130493676490096662) (lf 3473717) (lf 3473717))) (node (node (lf 12013838499) (lf 131950724382820) (lf 7010528444612839030810) (lf 12013838499)) (node (lf 1035941177349128326) (lf 8855446056262632734764) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 136904835915945) (lf 15033172058) (lf 136904835915945) (lf 136904835915945)) (node (lf 3359083) (lf 1071950177655177258) (lf 3359083) (lf 3359083))))) (node (node (node (node (lf 1335429) (lf 3252619) (lf 1130522267282505802) (lf 1335429)) (node (lf 810742502202319010) (lf 6346436651858344083484) (lf 7674584212968361459744) (lf 810742502202319010)) (node (lf 44535388921925) (lf 98962086772788) (lf 44535388921925) (lf 44535388921925)) (node (lf 1957999) (lf 16107044970) (lf 1957999) (lf 1957999))) (node (node (lf 81000834017453136398098442) (lf 1080956278874701864) (lf 7674584199774221926408) (lf 81000834017453136398098442)) (node (lf 15906218149) (lf 918820093004709916) (lf 7453376411968333201450) (lf 15906218149)) (node (lf 5839167571) (lf 100061598400566) (lf 5839167571) (lf 5839167571)) (node (lf 8523817079) (lf 123153758814298) (lf 8523817079) (lf 8523817079))) (node (node (lf 117108525670533) (lf 105562444922938) (lf 6272631652368769122316) (lf 117108525670533)) (node (lf 8120623157) (lf 864783494545932328) (lf 8120623157) (lf 8120623157)) (node (lf 136904298930389) (lf 16107044922) (lf 136904298930389) (lf 136904298930389)) (node (lf 3162383) (lf 1130491476527284232) (lf 3162383) (lf 3162383))) (node (node (lf 88521223348365) (lf 112156897542155) (lf 7453232285785140805654) (lf 88521223348365)) (node (lf 1597507) (lf 819749694074175532) (lf 1597507) (lf 1597507)) (node (lf 13134604255219359170628) (lf 105561572720704) (lf 13134604255219359170628) (lf 13134604255219359170628)) (node (lf 3293511) (lf 1130514567479771162) (lf 3293511) (lf 3293511)))) (node (node (node (lf 4630585349) (lf 3359103) (lf 5903588682303826657288) (lf 4630585349)) (node (lf 819747502366670982) (lf 94568469331996) (lf 8560262115688654241824) (lf 819747502366670982)) (node (lf 8117504253868195217548) (lf 117659824472116) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 131957436235982) (lf 1117004866230616140) (lf 131957436235982) (lf 131957436235982))) (node (node (lf 385055) (lf 94564711235595) (lf 8560054936911655288840) (lf 385055)) (node (lf 12953395345) (lf 85770363502620) (lf 8191327250706466537534) (lf 12953395345)) (node (lf 117112149942421) (lf 12214632502) (lf 117112149942421) (lf 117112149942421)) (node (lf 1117028512710705334) (lf 1080987063388242016) (lf 1117028512710705334) (lf 1117028512710705334))) (node (node (lf 963870385950048390) (lf 136348770959418) (lf 5682272796012252938260) (lf 963870385950048390)) (node (lf 991273) (lf 918826689671823400) (lf 991273) (lf 991273)) (node (lf 15101305037) (lf 117656200593466) (lf 15101305037) (lf 15101305037)) (node (lf 3375389) (lf 1130484879725854732) (lf 3375389) (lf 3375389))) (node (node (lf 4228112407) (lf 117657073172566) (lf 8781505945485701529622) (lf 4228112407)) (node (lf 15235375299) (lf 7527136367765052981292) (lf 15235375299) (lf 15235375299)) (node (lf 131407277777063) (lf 9150666030031676768320) (lf 131407277777063) (lf 131407277777063)) (node (lf 3490133) (lf 1130534359092019232) (lf 3490133) (lf 3490133)))) (node (node (node (lf 1105927) (lf 918820095219302428) (lf 7969660047360073564168) (lf 1105927)) (node (lf 128104447402149) (lf 8855247889082935050268) (lf 8781695104366632828964) (lf 128104447402149)) (node (lf 14027448523) (lf 8855392017465150701620) (lf 14027448523) (lf 14027448523)) (node (lf 974965) (lf 8855473099850629562452) (lf 974965) (lf 974965))) (node (node (lf 10805715085) (lf 918833289358835764) (lf 7969903241739952013320) (lf 10805715085)) (node (lf 12282388643) (lf 810740295796162600) (lf 8781650092559614853200) (lf 12282388643)) (node (lf 65427317907479) (lf 100062672404534) (lf 65427317907479) (lf 65427317907479)) (node (lf 1941725) (lf 136347495776356) (lf 1941725) (lf 1941725))) (node (node (lf 729109) (lf 105562445430848) (lf 8191093040436098662420) (lf 729109)) (node (lf 4094124061) (lf 9150548923247225389096) (lf 4094124061) (lf 4094124061)) (node (lf 123160269340878) (lf 131948912394298) (lf 123160269340878) (lf 123160269340878)) (node (lf 3162411) (lf 1130485979774369812) (lf 3162411) (lf 3162411))) (node (node (lf 105563922071696) (lf 123152013983755) (lf 6125039693076896153626) (lf 105563922071696)) (node (lf 1630279) (lf 131952938975276) (lf 1630279) (lf 1630279)) (node (lf 62129454243941) (lf 126458065109076) (lf 62129454243941) (lf 62129454243941)) (node (lf 3440993) (lf 1130525563401519142) (lf 3440993) (lf 3440993)))) (node (node (node (lf 92368641532038) (lf 774711504212951080) (lf 6125012661583527231496) (lf 92368641532038)) (node (lf 90068884478223274941366282) (lf 864776897476165660) (lf 8191246172719034187814) (lf 90068884478223274941366282)) (node (lf 12396716465226540220432) (lf 98963160858676) (lf 12396716465226540220432) (lf 12396716465226540220432)) (node (lf 2023603) (lf 8486511197877514797142) (lf 2023603) (lf 2023603))) (node (node (lf 12013707411) (lf 864791193341919286) (lf 5682272791614206427148) (lf 12013707411)) (node (lf 34638307680295) (lf 819747498272145448) (lf 34638307680295) (lf 34638307680295)) (node (lf 9076770979996205891734) (lf 105559156588602) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 3293443) (lf 137998105485324) (lf 3293443) (lf 3293443))) (node (node (lf 85232590957989897410068490) (lf 15436144742) (lf 6051252714582900473878) (lf 85232590957989897410068490)) (node (lf 96111964126363120197550110) (lf 1116985074618548264) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 123709890961569) (lf 12885934144) (lf 123709890961569) (lf 123709890961569)) (node (lf 3277113) (lf 891795197846405142) (lf 3277113) (lf 3277113))) (node (node (lf 15235080355) (lf 9329164388) (lf 7453340374375221149722) (lf 15235080355)) (node (lf 1663051) (lf 9150620983040286703660) (lf 1663051) (lf 1663051)) (node (lf 131957033582760) (lf 16107044954) (lf 131957033582760) (lf 131957033582760)) (node (lf 3506539) (lf 1130514569895690302) (lf 3506539) (lf 3506539)))))) (node (node (node (node (node (lf 286725) (lf 3309935) (lf 1130534361105285182) (lf 286725)) (node (lf 29140078370853) (lf 126452293746699) (lf 8781541976481743814682) (lf 29140078370853)) (node (lf 99739700883462732043010058) (lf 1116987274044571692) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 61030076801067) (lf 136354475212896) (lf 61030076801067) (lf 61030076801067))) (node (node (lf 614411) (lf 92368305340456) (lf 6125039683181291503624) (lf 614411)) (node (lf 94569476931722) (lf 117658213859356) (lf 8781559997477323096102) (lf 94569476931722)) (node (lf 132506252353743) (lf 9150620987438333214772) (lf 132506252353743) (lf 132506252353743)) (node (lf 1859763) (lf 9150621006130030886998) (lf 1859763) (lf 1859763))) (node (node (lf 12013756563) (lf 100064886997046) (lf 8559964867118130970636) (lf 12013756563)) (node (lf 105015642841239) (lf 92366090747944) (lf 105015642841239) (lf 105015642841239)) (node (lf 66526426882133) (lf 1080969471201902650) (lf 66526426882133) (lf 66526426882133)) (node (lf 3514795) (lf 138000118751274) (lf 3514795) (lf 3514795))) (node (node (lf 18143888236565) (lf 1138794) (lf 7674566193072293806102) (lf 18143888236565)) (node (lf 12886466742) (lf 7084360466799689891884) (lf 12886466742) (lf 12886466742)) (node (lf 1013431976714698912) (lf 954868681233039424) (lf 1013431976714698912) (lf 1013431976714698912)) (node (lf 3211583) (lf 1130525562327777302) (lf 3211583) (lf 3211583)))) (node (node (node (lf 1597575) (lf 3473785) (lf 1130531063778312272) (lf 1597575)) (node (lf 1368103) (lf 7527028272577902870556) (lf 8191210140623480274976) (lf 1368103)) (node (lf 1495237412451287052) (lf 1116991671687921716) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 69826572574767) (lf 16644030584) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 112711552966797) (lf 864785695783780396) (lf 7231871349203642138632) (lf 112711552966797)) (node (lf 4228243499) (lf 8855392004271011168284) (lf 8560262121186212380714) (lf 4228243499)) (node (lf 14295916739) (lf 1116992771199549494) (lf 14295916739) (lf 14295916739)) (node (lf 8523800663) (lf 8456536154) (lf 8523800663) (lf 8523800663))) (node (node (lf 954862087519248530) (lf 9328869434) (lf 7305676342096147333132) (lf 954862087519248530)) (node (lf 8120623145) (lf 116559507521576) (lf 8120623145) (lf 8120623145)) (node (lf 136354476007638) (lf 1035940071326974010) (lf 136354476007638) (lf 136354476007638)) (node (lf 3326223) (lf 1130511267736879112) (lf 3326223) (lf 3326223))) (node (node (lf 990879889489084564) (lf 1117004867103031372) (lf 7010528442413815775254) (lf 990879889489084564)) (node (lf 6644359235) (lf 918828887084318764) (lf 6644359235) (lf 6644359235)) (node (lf 61029942616135) (lf 1008911878103760960) (lf 61029942616135) (lf 61029942616135)) (node (lf 3342667) (lf 1130534358689366042) (lf 3342667) (lf 3342667)))) (node (node (node (lf 9463472261) (lf 3506559) (lf 7231754255613330292744) (lf 9463472261)) (node (lf 1384489) (lf 8855211860285916020764) (lf 7674593222366639472676) (lf 1384489)) (node (lf 1695823) (lf 12080463924) (lf 1695823) (lf 1695823)) (node (lf 202317723713640) (lf 9150548947436481200212) (lf 202317723713640) (lf 202317723713640))) (node (node (lf 1695883) (lf 1080958477897957420) (lf 7969849198544423469064) (lf 1695883)) (node (lf 131954281644200) (lf 85770363551772) (lf 8560262135479863541828) (lf 131954281644200)) (node (lf 9003002018649834406084) (lf 12214845494) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 136905708437720) (lf 1035951068054077536) (lf 136905708437720) (lf 136905708437720))) (node (node (lf 188437) (lf 12886040640) (lf 7969669061156398088212) (lf 188437)) (node (lf 34638576115755) (lf 954855486019764264) (lf 34638576115755) (lf 34638576115755)) (node (lf 1826911) (lf 136347495645242) (lf 1826911) (lf 1826911)) (node (lf 3178785) (lf 1130491476795719692) (lf 3178785) (lf 3178785))) (node (node (lf 4362346525) (lf 123154631229530) (lf 8781532967083465801750) (lf 4362346525)) (node (lf 55531042021381) (lf 864785693569187884) (lf 55531042021381) (lf 55531042021381)) (node (lf 127008828350631) (lf 123158993305676) (lf 127008828350631) (lf 127008828350631)) (node (lf 3490135) (lf 1130514568150859812) (lf 3490135) (lf 3490135)))) (node (node (node (lf 1122439) (lf 85770967482396) (lf 6051207670890045292552) (lf 1122439)) (node (lf 15637749925) (lf 864776894657544220) (lf 8191120071929467584550) (lf 15637749925)) (node (lf 14966972619) (lf 963869283015376948) (lf 14966972619) (lf 14966972619)) (node (lf 1007699) (lf 116556689129556) (lf 1007699) (lf 1007699))) (node (node (lf 14026940553) (lf 98965375451188) (lf 8781587002582412951560) (lf 14026940553)) (node (lf 3557072917) (lf 7896017203845363302440) (lf 3557072917) (lf 3557072917)) (node (lf 119311441748119) (lf 8855473083357955145782) (lf 119311441748119) (lf 119311441748119)) (node (lf 69826438225983) (lf 1080990361923174502) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 1269787) (lf 14228217940) (lf 7453367392674450538516) (lf 1269787)) (node (lf 4094074909) (lf 1116985074618417192) (lf 4094074909) (lf 4094074909)) (node (lf 1843297) (lf 136347898544186) (lf 1843297) (lf 1843297)) (node (lf 3375405) (lf 1130512368053829652) (lf 3375405) (lf 3375405))) (node (node (lf 2617548835) (lf 123153758814219) (lf 6272640667264605274138) (lf 2617548835)) (node (lf 12027736550504854511622) (lf 8265096202707324796972) (lf 12027736550504854511622) (lf 12027736550504854511622)) (node (lf 66527500754985) (lf 14362034262) (lf 66527500754985) (lf 66527500754985)) (node (lf 3424613) (lf 1130511270018580522) (lf 3424613) (lf 3424613))))) (node (node (node (node (lf 286739) (lf 3441009) (lf 1130514570432561222) (lf 286739)) (node (lf 88253503491431971867082756) (lf 136347495776267) (lf 8560199061995336056858) (lf 88253503491431971867082756)) (node (lf 113263389532354) (lf 819754094939258932) (lf 113263389532354) (lf 113263389532354)) (node (lf 13355992209000575549482) (lf 16107044964) (lf 13355992209000575549482) (lf 13355992209000575549482))) (node (node (lf 1663115) (lf 918826692289069096) (lf 7674566185375712411656) (lf 1663115)) (node (lf 24741897609229) (lf 10469851164) (lf 8781650069469870669862) (lf 24741897609229)) (node (lf 1080987069898670284) (lf 98964503085108) (lf 1080987069898670284) (lf 1080987069898670284)) (node (lf 958565) (lf 1080981566769725526) (lf 958565) (lf 958565))) (node (node (lf 5704687637) (lf 100064887128118) (lf 6272586616372495335436) (lf 5704687637)) (node (lf 1107989974220161190) (lf 105564391079976) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 66526963769429) (lf 14227767354) (lf 66526963769429) (lf 66526963769429)) (node (lf 3227913) (lf 138002668888144) (lf 3227913) (lf 3227913))) (node (node (lf 18143888187405) (lf 16644104312) (lf 8781370837496880168982) (lf 18143888187405)) (node (lf 1581121) (lf 7896017206044386557996) (lf 1581121) (lf 1581121)) (node (lf 7181475939) (lf 8486466149786613104704) (lf 7181475939) (lf 7181475939)) (node (lf 3350935) (lf 1130493676758532122) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1335443) (lf 3375485) (lf 1130531064717836382) (lf 1335443)) (node (lf 88858040197222780681601030) (lf 756690506016423964) (lf 8560181050895361425440) (lf 88858040197222780681601030)) (node (lf 112713566560397) (lf 8265006135112823734324) (lf 112713566560397) (lf 112713566560397)) (node (lf 110620845065368920025317422) (lf 1117004865827717196) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 7527046286980976582794) (lf 918828887084204043) (lf 8191102041038283653128) (lf 7527046286980976582794)) (node (lf 7449600047) (lf 85769021243420) (lf 7453376422963449479230) (lf 7449600047)) (node (lf 963886882651390098) (lf 864791191127326774) (lf 963886882651390098) (lf 963886882651390098)) (node (lf 7986667575) (lf 126452293746778) (lf 7986667575) (lf 7986667575))) (node (node (lf 3691175955) (lf 126452897726522) (lf 8560054939110678544396) (lf 3691175955)) (node (lf 8120705077) (lf 11275108392) (lf 8120705077) (lf 8120705077)) (node (lf 52232909840411) (lf 963886874261880890) (lf 52232909840411) (lf 52232909840411)) (node (lf 3293463) (lf 909801899774525448) (lf 3293463) (lf 3293463))) (node (node (lf 2214846491) (lf 1008922871206674443) (lf 8781415873493153955862) (lf 2214846491)) (node (lf 13624713411) (lf 94564711350316) (lf 13624713411) (lf 13624713411)) (node (lf 65428391780423) (lf 1116998268758032448) (lf 65428391780423) (lf 65428391780423)) (node (lf 3211601) (lf 1130507970812559392) (lf 3211601) (lf 3211601)))) (node (node (node (lf 10000375941) (lf 774704900767711243) (lf 5682263782215928414216) (lf 10000375941)) (node (lf 7046766631) (lf 98966515908636) (lf 7305766427282834440228) (lf 7046766631)) (node (lf 7449747535) (lf 7896125296833490157620) (lf 7449747535) (lf 7449747535)) (node (lf 16175194345) (lf 1008922871877861460) (lf 16175194345) (lf 16175194345))) (node (node (lf 1140957193) (lf 98959939239943) (lf 7674728314962298044424) (lf 1140957193)) (node (lf 1466419) (lf 774711498777133096) (lf 8191291226307494019142) (lf 1466419)) (node (lf 9003002018649834291348) (lf 918834386655871030) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 1040507) (lf 1080987064327864416) (lf 1040507) (lf 1040507))) (node (node (lf 5972959255) (lf 105559156588555) (lf 6272586620770541846548) (lf 5972959255)) (node (lf 94905178124558541550665770) (lf 9150539916047970631720) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 69825498701903) (lf 7114358842) (lf 69825498701903) (lf 69825498701903)) (node (lf 3227941) (lf 1130507969470382092) (lf 3227941) (lf 3227941))) (node (node (lf 6509830161) (lf 7114276871) (lf 8191327228716233981974) (lf 6509830161)) (node (lf 117111747289221) (lf 116559775957036) (lf 117111747289221) (lf 117111747289221)) (node (lf 9076870068535266394310) (lf 131955086458956) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3473755) (lf 1130496976098770982) (lf 3473755) (lf 3473755)))) (node (node (node (lf 1122313) (lf 1035913685531148316) (lf 7305586267904576503816) (lf 1122313)) (node (lf 1400875) (lf 1008892084880883740) (lf 7453340380972290916390) (lf 1400875)) (node (lf 16040845519) (lf 1008905279020679220) (lf 16040845519) (lf 16040845519)) (node (lf 111830139851395718072385586) (lf 117654455795798) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 1204243) (lf 1080962875944468532) (lf 8781650052977196253192) (lf 1204243)) (node (lf 134152566751380) (lf 8486313014205142695976) (lf 134152566751380) (lf 134152566751380)) (node (lf 119311441649815) (lf 100064014712886) (lf 119311441649815) (lf 119311441649815)) (node (lf 14093884496544365527102) (lf 1080990362862747750) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 50031738724379) (lf 1138778) (lf 6051225692985136201750) (lf 50031738724379)) (node (lf 69823350956091) (lf 8855446054063609479208) (lf 69823350956091) (lf 69823350956091)) (node (lf 1585320401457315872) (lf 12885639232) (lf 1585320401457315872) (lf 1585320401457315872)) (node (lf 3375413) (lf 1130534358286712852) (lf 3375413) (lf 3375413))) (node (node (lf 6644129827) (lf 9329000548) (lf 7674593216869081333786) (lf 6644129827)) (node (lf 127008023044291) (lf 1008900880974168108) (lf 127008023044291) (lf 127008023044291)) (node (lf 66528037642281) (lf 131955757547606) (lf 66528037642281) (lf 66528037642281)) (node (lf 3359079) (lf 1130522265135022122) (lf 3359079) (lf 3359079))))) (node (node (node (node (lf 1106053) (lf 3359091) (lf 1130531063107223622) (lf 1106053)) (node (lf 99517413531813) (lf 1117024658312331376) (lf 7231862355198526914592) (lf 99517413531813)) (node (lf 112163810721930) (lf 918833285130829876) (lf 112163810721930) (lf 112163810721930)) (node (lf 16175177901) (lf 131956831289446) (lf 16175177901) (lf 16175177901))) (node (node (lf 80999653353768227677749252) (lf 1035920282600914984) (lf 8781370829800298774536) (lf 80999653353768227677749252)) (node (lf 11611234469) (lf 8265060165114212745244) (lf 8560145027595900534826) (lf 11611234469)) (node (lf 1080987069898670224) (lf 12214288438) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 2007253) (lf 123152416637018) (lf 2007253) (lf 2007253))) (node (node (lf 117108525670547) (lf 1116992772475125814) (lf 6125039685380314759180) (lf 117108525670547)) (node (lf 9076653868811560468630) (lf 864783493472190504) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 123709622509781) (lf 819258) (lf 123709622509781) (lf 123709622509781)) (node (lf 3244301) (lf 1130484879457419272) (lf 3244301) (lf 3244301))) (node (node (lf 88521223397525) (lf 1138814) (lf 7010510428015306260502) (lf 88521223397525)) (node (lf 1441187619047702560) (lf 8855247897879028072492) (lf 1441187619047702560) (lf 1441187619047702560)) (node (lf 126459072495778) (lf 1035933474257322048) (lf 126459072495778) (lf 126459072495778)) (node (lf 3162439) (lf 1130507970409906202) (lf 3162439) (lf 3162439)))) (node (node (node (lf 1089541) (lf 3473789) (lf 5460866824533992112136) (lf 1089541)) (node (lf 100616656707747) (lf 756690507761254428) (lf 8560199065293870940192) (lf 100616656707747)) (node (lf 130306155323533) (lf 864790092957876276) (lf 130306155323533) (lf 130306155323533)) (node (lf 16108085478) (lf 112158642569292) (lf 16108085478) (lf 16108085478))) (node (node (lf 385041) (lf 94567328858156) (lf 7305676339897124077576) (lf 385041)) (node (lf 12953428113) (lf 1008892086894460956) (lf 8191264200311683235902) (lf 12953428113)) (node (lf 12544308434414017740820) (lf 117659958689846) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 16577781975) (lf 131949851967578) (lf 16577781975) (lf 16577781975))) (node (node (lf 118209782145171) (lf 7114014731) (lf 7674755338759085572108) (lf 118209782145171)) (node (lf 532521) (lf 136350717116456) (lf 532521) (lf 532521)) (node (lf 12765696389844702937114) (lf 1117009263874179130) (lf 12765696389844702937114) (lf 12765696389844702937114)) (node (lf 3277083) (lf 1130525561388253192) (lf 3277083) (lf 3277083))) (node (node (lf 2080595991) (lf 117656804606038) (lf 7969849206241004863510) (lf 2080595991)) (node (lf 14161600707) (lf 1116987273641410604) (lf 14161600707) (lf 14161600707)) (node (lf 131407277777123) (lf 1080969471202246720) (lf 131407277777123) (lf 131407277777123)) (node (lf 3391829) (lf 1130522264463933472) (lf 3391829) (lf 3391829)))) (node (node (node (lf 13221666949) (lf 85771235573788) (lf 7305577260705321746440) (lf 13221666949)) (node (lf 7046766601) (lf 810733701544968220) (lf 8781541981979301953572) (lf 7046766601)) (node (lf 6375989319) (lf 954862083760619572) (lf 6375989319) (lf 6375989319)) (node (lf 16175177937) (lf 1117009263874310228) (lf 16175177937) (lf 16175177937))) (node (node (lf 5435957257) (lf 12080701492) (lf 8191246156226359771144) (lf 5435957257)) (node (lf 12282405043) (lf 8264916056523206393896) (lf 8560262138778398425162) (lf 12282405043)) (node (lf 52232641470487) (lf 963870381855916086) (lf 52232641470487) (lf 52232641470487)) (node (lf 208915397509180) (lf 1117019159478976612) (lf 208915397509180) (lf 208915397509180))) (node (node (lf 2214764553) (lf 1035933476740448320) (lf 7453205263087864905748) (lf 2214764553)) (node (lf 4362575931) (lf 963862685945610280) (lf 4362575931) (lf 4362575931)) (node (lf 105785658228184424395685918) (lf 1080990361923141690) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (node (lf 3260711) (lf 1130525561656688652) (lf 3260711) (lf 3260711))) (node (node (lf 123705863938193) (lf 136348770959450) (lf 8781650060673777647638) (lf 123705863938193)) (node (lf 116561454579844) (lf 11543543852) (lf 116561454579844) (lf 116561454579844)) (node (lf 9076870068535266164902) (lf 14227816532) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3277151) (lf 1130514568285077542) (lf 3277151) (lf 3277151)))) (node (node (node (lf 79174032212100) (lf 1116978477548142603) (lf 8191029983444245594120) (lf 79174032212100)) (node (lf 58827831894059) (lf 1116978477548388380) (lf 8781505954281794551846) (lf 58827831894059)) (node (lf 62128917192781) (lf 8855446060660679245876) (lf 62128917192781) (lf 62128917192781)) (node (lf 2056439) (lf 1117010363385856086) (lf 2056439) (lf 2056439))) (node (node (lf 5570256915) (lf 98965375664180) (lf 7231790286609372577804) (lf 5570256915)) (node (lf 4228309031) (lf 810740300359565352) (lf 4228309031) (lf 4228309031)) (node (lf 9076798002144061571270) (lf 918839882200645690) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 3227907) (lf 136347898544234) (lf 3227907) (lf 3227907))) (node (node (lf 85231410240267290920763402) (lf 1106020) (lf 7674539171474529533974) (lf 85231410240267290920763402)) (node (lf 69823216705591) (lf 1116985074618499112) (lf 69823216705591) (lf 69823216705591)) (node (lf 123710025179297) (lf 12885770304) (lf 123710025179297) (lf 123710025179297)) (node (lf 3522869) (lf 1130494776001740822) (lf 3522869) (lf 3522869))) (node (node (lf 15235063971) (lf 136348502524004) (lf 7453250302382673575962) (lf 15235063971)) (node (lf 1035945575395639430) (lf 94565114347564) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 136905372803241) (lf 819290) (lf 136905372803241) (lf 136905372803241)) (node (lf 3391851) (lf 1130534359763107882) (lf 3391851) (lf 3391851))))) (node (node (node (node (lf 1597573) (lf 3375481) (lf 1130525565817438282) (lf 1597573)) (node (lf 774711505958748292) (lf 6641584557038233780252) (lf 6272640670563140157472) (lf 774711505958748292)) (node (lf 44535388921869) (lf 1008905279020417076) (lf 44535388921869) (lf 44535388921869)) (node (lf 62129856929895) (lf 16643981418) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 95118293082253) (lf 1116985075893731368) (lf 8191093033839028895752) (lf 95118293082253)) (node (lf 15906218125) (lf 9150503880653881835548) (lf 8781541985277836836906) (lf 15906218125)) (node (lf 6107603027) (lf 1008906378532044854) (lf 6107603027) (lf 6107603027)) (node (lf 8121147495) (lf 126450683117658) (lf 8121147495) (lf 8121147495))) (node (node (lf 117110136348821) (lf 1105978) (lf 7453223273088327909388) (lf 117110136348821)) (node (lf 4362526761) (lf 8855301938875533361192) (lf 4362526761) (lf 4362526761)) (node (lf 1117015867454570708) (lf 16643981370) (lf 1117015867454570708) (lf 1117015867454570708)) (node (lf 3211535) (lf 1130493675550572552) (lf 3211535) (lf 3211535))) (node (node (lf 121506840682645) (lf 112159514984524) (lf 7674593214670058078230) (lf 121506840682645)) (node (lf 4765294659) (lf 100067101294636) (lf 4765294659) (lf 4765294659)) (node (lf 13134604255219359170596) (lf 8486511185782886891584) (lf 13134604255219359170596) (lf 13134604255219359170596)) (node (lf 3342663) (lf 1130517866014703642) (lf 3342663) (lf 3342663)))) (node (node (node (lf 1409392645) (lf 3383707) (lf 6051162634893771505672) (lf 1409392645)) (node (lf 1035920284480454790) (lf 7822194192156302082076) (lf 8781695102167609573408) (lf 1035920284480454790)) (node (lf 8707800064226900869260) (lf 12080332852) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 16040902862) (lf 8265105231896812109908) (lf 16040902862) (lf 16040902862))) (node (node (lf 81605370723245044590002182) (lf 94567328940076) (lf 8781415865796572561416) (lf 81605370723245044590002182)) (node (lf 16174817449) (lf 1035913683316555804) (lf 8781623061066245931070) (lf 16174817449)) (node (lf 121510599237829) (lf 126456051843126) (lf 121510599237829) (lf 121510599237829)) (node (lf 2039929) (lf 1117015860944076896) (lf 2039929) (lf 2039929))) (node (node (lf 117659959222406) (lf 9060728890) (lf 5903633724897170210836) (lf 117659959222406)) (node (lf 11511308769138041061416) (lf 918826690074476584) (lf 11511308769138041061416) (lf 11511308769138041061416)) (node (lf 15101304989) (lf 123151745499194) (lf 15101304989) (lf 15101304989)) (node (lf 3391773) (lf 1130485979237498892) (lf 3391773) (lf 3391773))) (node (node (lf 6375596055) (lf 1117010364392734806) (lf 7305793441184017317910) (lf 6375596055)) (node (lf 8338874188302428700867) (lf 7822284272944942678060) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 135805324288199) (lf 1080969472141819968) (lf 135805324288199) (lf 135805324288199)) (node (lf 3539285) (lf 1130494776941264932) (lf 3539285) (lf 3539285)))) (node (node (node (lf 73735) (lf 954848892238331932) (lf 8191020976244990836744) (lf 73735)) (node (lf 11342766217) (lf 810733703289798684) (lf 7010528451209908797478) (lf 11342766217)) (node (lf 14027448519) (lf 9150539922645040398388) (lf 14027448519) (lf 14027448519)) (node (lf 1007735) (lf 9150621005030519259220) (lf 1007735) (lf 1007735))) (node (node (lf 1187981) (lf 954862086377865268) (lf 8191264170624869285896) (lf 1187981)) (node (lf 12282388627) (lf 7084360464600666636328) (lf 8781695128555888640080) (lf 12282388627)) (node (lf 103367511432038939215151174) (lf 100064014581814) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 137455329968348) (lf 8456585316) (lf 137455329968348) (lf 137455329968348))) (node (node (lf 270345) (lf 13690830859) (lf 7453232284685629177876) (lf 270345)) (node (lf 4362575925) (lf 963862687690440744) (lf 4362575925) (lf 4362575925)) (node (lf 15034212566) (lf 136347495776314) (lf 15034212566) (lf 15034212566)) (node (lf 3195179) (lf 1130488178797658132) (lf 3195179) (lf 3195179))) (node (node (lf 123156108116112) (lf 123154631311456) (lf 6272613645666841002010) (lf 123156108116112)) (node (lf 56630687883331) (lf 136350985551916) (lf 56630687883331) (lf 56630687883331)) (node (lf 66527500755045) (lf 14227947604) (lf 66527500755045) (lf 66527500755045)) (node (lf 3490145) (lf 1130531060959739942) (lf 3490145) (lf 3490145)))) (node (node (node (lf 1138699) (lf 810740300963545128) (lf 7305604282303086018568) (lf 1138699)) (node (lf 90068884532267570048622602) (lf 9150449837458353291292) (lf 7674755353052736733222) (lf 90068884532267570048622602)) (node (lf 101553901350691461298487312) (lf 1080962874132430900) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 2056419) (lf 8855446079352376918102) (lf 2056419) (lf 2056419))) (node (node (lf 14161191059) (lf 12214919222) (lf 5903633720499123699724) (lf 14161191059)) (node (lf 34638307581975) (lf 864783491727310888) (lf 34638307581975) (lf 34638307581975)) (node (lf 9076798002144061472918) (lf 1008911876090232890) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 3318163) (lf 137999045009434) (lf 3318163) (lf 3318163))) (node (node (lf 10470252682) (lf 15435874315) (lf 6125039690877872898070) (lf 10470252682)) (node (lf 96114251527134608856825886) (lf 92367433318440) (lf 96114251527134608856825886) (lf 96114251527134608856825886)) (node (lf 123709890896033) (lf 9150503900445091135552) (lf 123709890896033) (lf 123709890896033)) (node (lf 3359035) (lf 1130512368188047382) (lf 3359035) (lf 3359035))) (node (node (lf 12013887651) (lf 126453166194790) (lf 8191210137324945391642) (lf 12013887651)) (node (lf 50032947060803) (lf 1080958476085968940) (lf 50032947060803) (lf 50032947060803)) (node (lf 136355080093864) (lf 16643981402) (lf 136355080093864) (lf 136355080093864)) (node (lf 3539307) (lf 1130517868430622782) (lf 3539307) (lf 3539307)))))) (node (node (node (node (node (lf 548869) (lf 3342703) (lf 1130512371275055172) (lf 548869)) (node (lf 55528357437477) (lf 126453166358630) (lf 7674755346455666966554) (lf 55528357437477)) (node (lf 99740291179273090748661770) (lf 819754092120686644) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 61030076604459) (lf 15033417824) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 1155211) (lf 864783496760524840) (lf 7010483398720960593928) (lf 1155211)) (node (lf 11476942986) (lf 10469720092) (lf 8191291208715307974694) (lf 11476942986)) (node (lf 132506252353741) (lf 1035926878798266420) (lf 132506252353741) (lf 132506252353741)) (node (lf 1728691) (lf 1035945570495938646) (lf 1728691) (lf 1728691))) (node (node (lf 1220629) (lf 1035927978913873974) (lf 5903651734897633214476) (lf 1220629)) (node (lf 105015642742935) (lf 1080956277062320168) (lf 105015642742935) (lf 105015642742935)) (node (lf 5973401685) (lf 1116998268757737530) (lf 5973401685) (lf 5973401685)) (node (lf 3383707) (lf 138001460928574) (lf 3383707) (lf 3383707))) (node (node (lf 18143888236557) (lf 16107233392) (lf 7969714098252183502870) (lf 18143888236557)) (node (lf 1573055) (lf 98967589650476) (lf 1573055) (lf 1573055)) (node (lf 1013430876934635680) (lf 9150539929242110165056) (lf 1013430876934635680) (lf 1013430876934635680)) (node (lf 3244351) (lf 1130531059885998102) (lf 3244351) (lf 3244351)))) (node (node (node (lf 1204363) (lf 3506553) (lf 1130534362313244752) (lf 1204363)) (node (lf 30239724199971) (lf 7822176177757792567324) (lf 8560145022098342395936) (lf 30239724199971)) (node (lf 114912724082885) (lf 98964502691892) (lf 114912724082885) (lf 114912724082885)) (node (lf 69826438324327) (lf 954875277900152908) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 6346382602072256233604) (lf 11543085063) (lf 7305658325498614562824) (lf 6346382602072256233604)) (node (lf 7449468971) (lf 9150539909450900865052) (lf 8781695107665167712298) (lf 7449468971)) (node (lf 14295916691) (lf 100064014319670) (lf 14295916691) (lf 14295916691)) (node (lf 8523800631) (lf 126450951569498) (lf 8523800631) (lf 8523800631))) (node (node (lf 954862087049461892) (lf 123151745236999) (lf 7453250294686092181516) (lf 954862087049461892)) (node (lf 991287) (lf 117659019165736) (lf 991287) (lf 991287)) (node (lf 136354476007636) (lf 112157300195386) (lf 136354476007636) (lf 136354476007636)) (node (lf 3227925) (lf 1130512367248523272) (lf 3227925) (lf 3227925))) (node (node (lf 990879889489084556) (lf 112159515197516) (lf 7453250300183650320406) (lf 990879889489084556)) (node (lf 5570650179) (lf 954857684640153644) (lf 5570650179) (lf 5570650179)) (node (lf 61029942616103) (lf 1035933474257403968) (lf 61029942616103) (lf 61029942616103)) (node (lf 3457357) (lf 1130493677161185312) (lf 3457357) (lf 3457357)))) (node (node (node (lf 10000343173) (lf 9328607239) (lf 7453115184498247565320) (lf 10000343173)) (node (lf 2751782949) (lf 9150359765465805717532) (lf 8191102056431446442020) (lf 2751782949)) (node (lf 5436465227) (lf 131953475846196) (lf 5436465227) (lf 5436465227)) (node (lf 202317723664464) (lf 963886876946251860) (lf 202317723664464) (lf 202317723664464))) (node (node (lf 1695879) (lf 1116987274916986924) (lf 8191210127429340741640) (lf 1695879)) (node (lf 131952939434128) (lf 9150666010240467468316) (lf 8781695121958818873412) (lf 131952939434128)) (node (lf 9003002018649834406036) (lf 7896125297933001785398) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 1121531563521933528) (lf 1080987063388291168) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 5972877333) (lf 918839886428602432) (lf 8781325800401094754324) (lf 5972877333)) (node (lf 34638576115739) (lf 954855486690852904) (lf 34638576115739) (lf 34638576115739)) (node (lf 53332690034775) (lf 8456454202) (lf 53332690034775) (lf 53332690034775)) (node (lf 3326241) (lf 1130493675819008012) (lf 3326241) (lf 3326241))) (node (node (lf 6509830173) (lf 9328951386) (lf 8191246163922941165590) (lf 6509830173)) (node (lf 11953868503918561476612) (lf 8855301941074556616748) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 135805726941383) (lf 13691027532) (lf 135805726941383) (lf 135805726941383)) (node (lf 3359067) (lf 1130517866685792292) (lf 3359067) (lf 3359067)))) (node (node (node (lf 1237127) (lf 85768618082315) (lf 6124994647185017716744) (lf 1237127)) (node (lf 128104447385737) (lf 10469457948) (lf 8560054953404329705510) (lf 128104447385737)) (node (lf 16040714443) (lf 8486466143189543338036) (lf 16040714443) (lf 16040714443)) (node (lf 811091) (lf 9150666041026793046100) (lf 811091) (lf 811091))) (node (node (lf 1319057) (lf 1035926879670681652) (lf 8191327221019652587528) (lf 1319057)) (node (lf 93091568025196665124454420) (lf 810740297943646248) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 122610110881991) (lf 1035927978309894198) (lf 122610110881991) (lf 122610110881991)) (node (lf 14093884496544902529118) (lf 1117019159479009382) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 32437673631771) (lf 14362402902) (lf 7674728321559367811092) (lf 32437673631771)) (node (lf 4094009373) (lf 92367433187368) (lf 4094009373) (lf 4094009373)) (node (lf 53332690018385) (lf 112163071557696) (lf 53332690018385) (lf 53332690018385)) (node (lf 3440941) (lf 1130514567077117972) (lf 3440941) (lf 3440941))) (node (node (lf 2885984291) (lf 123154631475296) (lf 7010510430214329516058) (lf 2885984291)) (node (lf 98531217821735768159698950) (lf 954857685714108460) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 66528037642341) (lf 123159664394326) (lf 66528037642341) (lf 66528037642341)) (node (lf 3457381) (lf 1130512369530224682) (lf 3457381) (lf 3457381))))) (node (node (node (node (lf 548883) (lf 3457393) (lf 1130517868967493702) (lf 548883)) (node (lf 88255274414891845003001860) (lf 136348770959466) (lf 8781559990880253329434) (lf 88255274414891845003001860)) (node (lf 927853687049044106) (lf 819754095341912116) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 13355992209000575352874) (lf 16643981412) (lf 13355992209000575352874) (lf 13355992209000575352874))) (node (node (lf 1155085) (lf 963862688562855976) (lf 7969714090555602108424) (lf 1155085)) (node (lf 1351112876580225060) (lf 131951865233436) (lf 8781695105466144456742) (lf 1351112876580225060)) (node (lf 1008921229322190992) (lf 9150666023434607001652) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 958549) (lf 1117010363788755030) (lf 958549) (lf 958549))) (node (node (lf 46732801187861) (lf 1080963975187660854) (lf 7453178237092054122508) (lf 46732801187861)) (node (lf 1107989974220161174) (lf 7527136365566029725736) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 6510288981) (lf 14362001466) (lf 6510288981) (lf 6510288981)) (node (lf 3326217) (lf 138003608412254) (lf 3326217) (lf 3326217))) (node (node (lf 10478020867438799962132) (lf 16644137080) (lf 6125057705276382412822) (lf 10478020867438799962132)) (node (lf 4362592317) (lf 8264952087519248678956) (lf 4362592317) (lf 4362592317)) (node (lf 7181492323) (lf 963875880487796800) (lf 7181492323) (lf 7181492323)) (node (lf 3408193) (lf 1130494776270176282) (lf 3408193) (lf 3408193)))) (node (node (node (lf 1597587) (lf 3391869) (lf 1130534363252768862) (lf 1597587)) (node (lf 88859811084653856798556166) (lf 756690506419077148) (lf 7674755349754201849888) (lf 88859811084653856798556166)) (node (lf 130305886871693) (lf 864790091213045812) (lf 130305886871693) (lf 130305886871693)) (node (lf 110621361578709332299202606) (lf 112158642487372) (lf 110621361578709332299202606) (lf 110621361578709332299202606))) (node (node (lf 7527046286980775231620) (lf 918828891312324652) (lf 8781397851398063046664) (lf 7527046286980775231620)) (node (lf 12953428137) (lf 85770363420700) (lf 8191246185913173721150) (lf 12953428137)) (node (lf 1744981) (lf 9150449851752004452406) (lf 1744981) (lf 1744981)) (node (lf 16712130791) (lf 131948912394330) (lf 16712130791) (lf 16712130791))) (node (node (lf 3691241495) (lf 126453166161978) (lf 8781415867995595816972) (lf 3691241495)) (node (lf 434217) (lf 126455112319016) (lf 434217) (lf 434217)) (node (lf 50033349713947) (lf 1008922871206674490) (lf 50033349713947) (lf 50033349713947)) (node (lf 3162395) (lf 1130514566271811592) (lf 3162395) (lf 3162395))) (node (node (lf 2214846487) (lf 116557561544788) (lf 7231979443291280621590) (lf 2214846487)) (node (lf 14161584323) (lf 1035922479140782124) (lf 14161584323) (lf 14161584323)) (node (lf 61029808136231) (lf 1035933474525855808) (lf 61029808136231) (lf 61029808136231)) (node (lf 3244369) (lf 1130512368859136032) (lf 3244369) (lf 3244369)))) (node (node (node (lf 11074117765) (lf 774704907143184412) (lf 5903624711100845686792) (lf 11074117765)) (node (lf 57727112241161) (lf 7527082315773431414812) (lf 7453340379872779288612) (lf 57727112241161)) (node (lf 5302214727) (lf 8486421107193269551156) (lf 5302214727) (lf 5302214727)) (node (lf 16175194321) (lf 9150593983432754987092) (lf 16175194321) (lf 16175194321))) (node (node (lf 2214731789) (lf 98959939239947) (lf 7969876220142187741192) (lf 2214731789)) (node (lf 3959857203) (lf 7084324435803647606824) (lf 8781650087062056714310) (lf 3959857203)) (node (lf 1761367) (lf 9150503894947532996662) (lf 1761367) (lf 1761367)) (node (lf 1007723) (lf 1117015861346893920) (lf 1007723) (lf 1007723))) (node (node (lf 188425) (lf 105562445135936) (lf 7453178241490100633620) (lf 188425)) (node (lf 94905178124558541550665754) (lf 954855488435683368) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 69825364451415) (lf 136347495727162) (lf 69825364451415) (lf 69825364451415)) (node (lf 3162407) (lf 1130512367516958732) (lf 3162407) (lf 3162407))) (node (node (lf 6510092321) (lf 9329000538) (lf 8560262110191096102934) (lf 6510092321)) (node (lf 116561924366530) (lf 117659287601196) (lf 116561924366530) (lf 116561924366530)) (node (lf 9076870068535266394278) (lf 136353133035596) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3490139) (lf 1130507971215212582) (lf 3490139) (lf 3490139)))) (node (node (node (lf 2751602697) (lf 85771235967004) (lf 7453160220494521352200) (lf 2751602697)) (node (lf 58827026571307) (lf 85768618328092) (lf 7969849215037097885734) (lf 58827026571307)) (node (lf 8781650092566125297862) (lf 1080962874132348980) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 2056437) (lf 1035945568885227606) (lf 2056437) (lf 2056437))) (node (node (lf 1812111379) (lf 1116991672695062580) (lf 8781695088973470040072) (lf 1812111379)) (node (lf 1098977826827436180) (lf 810740299017388072) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 135804250415255) (lf 1080963974583681078) (lf 135804250415255) (lf 135804250415255)) (node (lf 3162371) (lf 1117019159881777254) (lf 3162371) (lf 3162371))) (node (node (lf 50029859659795) (lf 15033491552) (lf 6125012669280108625942) (lf 50029859659795)) (node (lf 69823350956087) (lf 9150593959243499175976) (lf 69823350956087) (lf 69823350956087)) (node (lf 1585320401054597152) (lf 123158187999296) (lf 1585320401054597152) (lf 1585320401054597152)) (node (lf 3391797) (lf 1130488178931875862) (lf 3391797) (lf 3391797))) (node (node (lf 11208532131) (lf 131950455947364) (lf 8191102050933888303130) (lf 11208532131)) (node (lf 127008023109831) (lf 1116987273641672748) (lf 127008023109831) (lf 127008023109831)) (node (lf 136905372803303) (lf 136353804124246) (lf 136905372803303) (lf 136905372803303)) (node (lf 3408231) (lf 1130525563669954602) (lf 3408231) (lf 3408231))))) (node (node (node (node (lf 1138821) (lf 3391859) (lf 1130534361642156102) (lf 1138821)) (node (lf 99517145063557) (lf 136348502573176) (lf 7305649331493499338784) (lf 99517145063557)) (node (lf 113263322349706) (lf 954862082686664756) (lf 113263322349706) (lf 113263322349706)) (node (lf 15906480301) (lf 136354877866086) (lf 15906480301) (lf 15906480301))) (node (node (lf 81000833945388945089052676) (lf 92368037298216) (lf 7231862342004387381256) (lf 81000833945388945089052676)) (node (lf 11611234445) (lf 918820092602056732) (lf 8781505956480817807402) (lf 11611234445)) (node (lf 1080987069898653840) (lf 918834384642457654) (lf 1080987069898653840) (lf 1080987069898653840)) (node (lf 2007221) (lf 1080987063388209242) (lf 2007221) (lf 2007221))) (node (node (lf 117110136283283) (lf 100064618856502) (lf 6272613637970259607564) (lf 117110136283283)) (node (lf 4362526773) (lf 8265006128515753967656) (lf 4362526773) (lf 4362526773)) (node (lf 136903762043093) (lf 15435874362) (lf 136903762043093) (lf 136903762043093)) (node (lf 3293453) (lf 1130485978969063432) (lf 3293453) (lf 3293453))) (node (node (lf 88521223397517) (lf 112159514902604) (lf 7231871356900223533078) (lf 88521223397517)) (node (lf 12953575585) (lf 9150395803058917769260) (lf 12953575585) (lf 12953575585)) (node (lf 57731139264581) (lf 1080969471202115648) (lf 57731139264581) (lf 57731139264581)) (node (lf 3211591) (lf 1130511268944838682) (lf 3211591) (lf 3211591)))) (node (node (node (lf 872488965) (lf 3506557) (lf 5534653800828964536328) (lf 872488965)) (node (lf 127005875314855) (lf 6641602571436743295004) (lf 8781559994178788212768) (lf 127005875314855)) (node (lf 130305886822541) (lf 112162266251316) (lf 130305886822541) (lf 130305886822541)) (node (lf 131957436235982) (lf 9150621000632472748108) (lf 131957436235982) (lf 131957436235982))) (node (node (lf 647185) (lf 1008900880973791243) (lf 7453250292487068925960) (lf 647185)) (node (lf 16174817453) (lf 1035913683048103964) (lf 8560199081786545356862) (lf 16174817453)) (node (lf 12544308436063486509076) (lf 12214550582) (lf 12544308436063486509076) (lf 12544308436063486509076)) (node (lf 16577781943) (lf 136347898544218) (lf 16577781943) (lf 16577781943))) (node (node (lf 100065692762246) (lf 9329000506) (lf 7969903243938975268876) (lf 100065692762246)) (node (lf 8120705065) (lf 11275321384) (lf 8120705065) (lf 8120705065)) (node (lf 12765696388194831515674) (lf 117653784674362) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 3293467) (lf 1130531058946473992) (lf 3293467) (lf 3293467))) (node (node (lf 4228112411) (lf 117657073041494) (lf 8191210135125922136086) (lf 4228112411)) (node (lf 15235342531) (lf 94566456180780) (lf 15235342531) (lf 15235342531)) (node (lf 128108608643239) (lf 1116998268758081600) (lf 128108608643239) (lf 128108608643239)) (node (lf 3424597) (lf 1130525562998865952) (lf 3424597) (lf 3424597)))) (node (node (node (lf 13221798021) (lf 10470088732) (lf 7453151213295266594824) (lf 13221798021)) (node (lf 11342766245) (lf 8486313007608072929308) (lf 7674755351953225105444) (lf 11342766245)) (node (lf 7449731143) (lf 8486457135990288580660) (lf 7449731143) (lf 7449731143)) (node (lf 16175145169) (lf 116556689080404) (lf 16175145169) (lf 16175145169))) (node (node (lf 5436088337) (lf 12080021515) (lf 8781541966586139164680) (lf 5436088337)) (node (lf 12148170915) (lf 9150359772062875484200) (lf 8781695125257353756746) (lf 12148170915)) (node (lf 65427317907527) (lf 963870384271835190) (lf 65427317907527) (lf 65427317907527)) (node (lf 2056429) (lf 126452293746788) (lf 2056429) (lf 2056429))) (node (node (lf 270357) (lf 105562445267008) (lf 8191075026037589147668) (lf 270357)) (node (lf 4094124085) (lf 8486466136592473571368) (lf 4094124085) (lf 4094124085)) (node (lf 105785658223678075989245982) (lf 1117019159478976570) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (node (lf 3309863) (lf 1130534357749841932) (lf 3309863) (lf 3309863))) (node (node (lf 123708011454621) (lf 9060728922) (lf 8781695096670051434518) (lf 123708011454621)) (node (lf 954875284410613892) (lf 126455380754476) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 9076870067985174806694) (lf 123159530176596) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3318163) (lf 1130517866820010022) (lf 3318163) (lf 3318163)))) (node (node (node (lf 756683911430455428) (lf 1116978478823964700) (lf 8781325793804024987656) (lf 756683911430455428)) (node (lf 58827831861283) (lf 85770363158556) (lf 8191237165519779430438) (lf 58827831861283)) (node (lf 62128917192721) (lf 1008905281033994292) (lf 62128917192721) (lf 62128917192721)) (node (lf 2023651) (lf 117656200626262) (lf 2023651) (lf 2023651))) (node (node (lf 10134659219) (lf 100059450884103) (lf 7453151215494289850380) (lf 10134659219)) (node (lf 4228309015) (lf 7084369471799921393704) (lf 4228309015) (lf 4228309015)) (node (lf 8191327264458147414166) (lf 954868679756480570) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 3252619) (lf 1117024657439916144) (lf 3252619) (lf 3252619))) (node (node (lf 85232590831888008332066826) (lf 819211) (lf 8191048005539336503318) (lf 85232590831888008332066826)) (node (lf 69823216705583) (lf 92367433269288) (lf 69823216705583) (lf 69823216705583)) (node (lf 123710025113761) (lf 131954281152576) (lf 123710025113761) (lf 123710025113761)) (node (lf 3359031) (lf 1130496975025029142) (lf 3359031) (lf 3359031))) (node (node (lf 11476983971) (lf 136348770959460) (lf 8781415875692177211418) (lf 11476983971)) (node (lf 1035945575865442438) (lf 1116987273641754668) (lf 1035945575865442438) (lf 1035945575865442438)) (node (lf 136355549880550) (lf 15435874394) (lf 136355549880550) (lf 136355549880550)) (node (lf 3441003) (lf 1130511271360757822) (lf 3441003) (lf 3441003))))) (node (node (node (node (lf 1138823) (lf 3408249) (lf 1130531063375659082) (lf 1138823)) (node (lf 810740302977712260) (lf 756690503197851676) (lf 7453232291282698944544) (lf 810740302977712260)) (node (lf 42336231399437) (lf 98962757861428) (lf 42336231399437) (lf 42336231399437)) (node (lf 69826572574827) (lf 1032298) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 112710479126669) (lf 92368305897512) (lf 8781388844198808289288) (lf 112710479126669)) (node (lf 130303739076749) (lf 954848889621086236) (lf 7674755355251759988778) (lf 130303739076749)) (node (lf 5704933395) (lf 1035927976698921014) (lf 5704933395) (lf 5704933395)) (node (lf 8121147479) (lf 7114358874) (lf 8121147479) (lf 8121147479))) (node (node (lf 117110136283269) (lf 1138746) (lf 6272640659568023879692) (lf 117110136283269)) (node (lf 532535) (lf 9150449844055423057960) (lf 532535) (lf 532535)) (node (lf 123159866687700) (lf 1032250) (lf 123159866687700) (lf 123159866687700)) (node (lf 3244303) (lf 1130494775062216712) (lf 3244303) (lf 3244303))) (node (node (lf 121506840682637) (lf 112157300195339) (lf 7969741119849947774998) (lf 121506840682637)) (node (lf 5033730115) (lf 819749697295401004) (lf 5033730115) (lf 5033730115)) (node (lf 13134604253569890156580) (lf 1008911876761583680) (lf 13134604253569890156580) (lf 13134604253569890156580)) (node (lf 3162443) (lf 1130522264061280282) (lf 3162443) (lf 3162443)))) (node (node (node (lf 2483134469) (lf 3408255) (lf 6124949611188743929864) (lf 2483134469)) (node (lf 8486322021408760414342) (lf 774704903854850076) (lf 6272640672762163413028) (lf 8486322021408760414342)) (node (lf 8707854109071898132620) (lf 123157382692916) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 1974385) (lf 963886875201421396) (lf 1974385) (lf 1974385))) (node (node (lf 1187979) (lf 1035922481624170540) (lf 7305766411889671651336) (lf 1187979)) (node (lf 16174620817) (lf 9150620974244193681436) (lf 8781650082664010203198) (lf 16174620817)) (node (lf 121510599237781) (lf 12214681654) (lf 121510599237781) (lf 121510599237781)) (node (lf 13872496543863466164312) (lf 123153758847072) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 963870385950048390) (lf 9329164346) (lf 6124994653782087483412) (lf 963870385950048390)) (node (lf 34638710399019) (lf 9150503887250951602216) (lf 34638710399019) (lf 34638710399019)) (node (lf 14832804045) (lf 126450683035706) (lf 14832804045) (lf 14832804045)) (node (lf 3440925) (lf 1130488178260787212) (lf 3440925) (lf 3440925))) (node (node (lf 6375858207) (lf 117656804900950) (lf 7453367393773962166294) (lf 6375858207)) (node (lf 1613893) (lf 8265006130714777223212) (lf 1613893) (lf 1613893)) (node (lf 135805324288167) (lf 1116998269160849472) (lf 135805324288167) (lf 135805324288167)) (node (lf 3359063) (lf 1130496975964553252) (lf 3359063) (lf 3359063)))) (node (node (node (lf 188423) (lf 963856091493089308) (lf 8781316786604770230280) (lf 188423)) (node (lf 15637749927) (lf 819740897981153308) (lf 7305676356389798494246) (lf 15637749927)) (node (lf 14966989007) (lf 954862085505450036) (lf 14966989007) (lf 14966989007)) (node (lf 974947) (lf 1035944470984310868) (lf 974947) (lf 974947))) (node (node (lf 14026940557) (lf 963869285364187188) (lf 8560199052099731406856) (lf 14026940557)) (node (lf 819754100241744018) (lf 98967321215016) (lf 8560289168072744091736) (lf 819754100241744018)) (node (lf 103367511432038939215151126) (lf 1008906379203444790) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 69826975227999) (lf 1117024657037197412) (lf 69826975227999) (lf 69826975227999))) (node (node (lf 5972959241) (lf 13691347020) (lf 7453250299084138692628) (lf 5972959241)) (node (lf 4362575917) (lf 1008898681950912552) (lf 4362575917) (lf 4362575917)) (node (lf 15034212558) (lf 8456585274) (lf 15034212558) (lf 15034212558)) (node (lf 3244331) (lf 1130491477332590612) (lf 3244331) (lf 3244331))) (node (node (lf 123158188531868) (lf 1117015860944044043) (lf 7453205266386399789082) (lf 123158188531868)) (node (lf 12027664488512300269574) (lf 11543756844) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 57731273498665) (lf 131955623329876) (lf 57731273498665) (lf 57731273498665)) (node (lf 3514795) (lf 1130534359494672422) (lf 3514795) (lf 3514795)))) (node (node (node (lf 106507) (lf 810740301231980584) (lf 7453178234893030866952) (lf 106507)) (node (lf 90068884532267569981440010) (lf 864776898818342940) (lf 7969903258232626429990) (lf 90068884532267569981440010)) (node (lf 12396716473473078771728) (lf 1116991671688265780) (lf 12396716473473078771728) (lf 12396716473473078771728)) (node (lf 2056403) (lf 9150593984532266614870) (lf 2056403) (lf 2056403))) (node (node (lf 10403111059) (lf 12214951990) (lf 7231799293808627335180) (lf 10403111059)) (node (lf 65425170161703) (lf 11274764328) (lf 65425170161703) (lf 65425170161703)) (node (lf 9076798001593970114710) (lf 105559827677242) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3350935) (lf 137999447662624) (lf 3350935) (lf 3350935))) (node (node (lf 85772310036618) (lf 15436177510) (lf 7010483406417541988374) (lf 85772310036618)) (node (lf 96114251527134608588390430) (lf 9150666016837537234984) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 123709622460577) (lf 954868680159297600) (lf 123709622460577) (lf 123709622460577)) (node (lf 3391803) (lf 1130514567211335702) (lf 3391803) (lf 3391803))) (node (node (lf 15235113123) (lf 1080990363466727526) (lf 8781505947684724785178) (lf 15235113123)) (node (lf 58829979623499) (lf 1116987273641803820) (lf 58829979623499) (lf 58829979623499)) (node (lf 1117024664621465768) (lf 1032282) (lf 1117024664621465768) (lf 1117024664621465768)) (node (lf 3211631) (lf 1130522266477199422) (lf 3211631) (lf 3211631)))))))
set_option maxRecDepth 524288 in
private def p38889 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x403a6d7cdaf1b6218846dc543783ca08baa1ac1af036a3e2aa19c18302ed50c66768ce90c42338aa17c6810cea4ecaa16cfd50b5e4032a15c82b0e2550a67c78f9b0b5e4ce47cc5427a8024c52977c66d0daa4bbc40a54258dd6508e36a92ef1075508697387e0a83f403c9ee9022a757167433693ab0fc15076995859c906720cc36a541b8c4218747595419809e029a9d1d3a31e95505ea009404a82b0bcc1c55413810601840f493e904f61d44a08c82b0eb9503e22e80c8a79f4f3c3a9540d80c24fa29eec46927b9502e0d68187017a025ca04c71b10521c42a03c051015550160438045014d500e6ac861f1aa55006033807527ff1b64022804703511bc601b93cb00e208bc38480110de21e541f053a188b64e829fec45308ae403237ed3fd27d21d5c9e586fd1e5e1e6c9f353fd9f1e3f5430383a11aa63a9c1f0817127f71e7437fc0bd0dfe1c929e5c74f0eae1bc437e87090f364f2a37bc6f727f31c7c05e53f7817a1c6c38f86f10dee1c243cc93cba79601c29fac0bd07c21c7c9f9c81b0f314fc63ab87d70f354fbe03080631fa14fb62328562a7d7078c14353e983d208ba9f3c3a107c14f960338074a743021c9d053e380ca4e8a9f0c3a109b20f9a9efd377005a0a1a9eec4f30ac54f6e0239312a7b34ce480953d781c24f5a981c04926054f5e0248076a7ab011c0394ca3811a116c0644ba199462e841388ce89b6336f46da86271b614f4e0348076a7a31ca49e7c81b0e3d4f2e00383e0a78302040418f92a77f189c5c95399a7323dda9d7c08703364e329ccc1451ec107de0fb8286a5ff0e2c14a9397275d0a569e08fcb1fbe091c9cc93c11f963f7c0f28061052a021c9df92ff052e3fd404182a327960e2c179822d0ea6206c9da871f0192111405e53cba5fe0a549cb8fbb01a6035c79c9027008a4f2a9e6c2af00ed4f2e1c382af0aed4f261798384a78f065c9db53c590521d3a9e1c06500e50a5697f86d7052a022c9e14295a5fe1b5c14a93c385424f069cb8fbb02ae05747b68f3900a64c1214ad2ff052a0a1c00d802d03ee3f7c1c393771f964bfc9cb86810cde0abc17582471eae3eec36c8fa5034e061c50e82e502423db29cac08b27294efe97f82b5070d4e560f88286a5ff4e5c9ca442d88324ce4216842b202e402c813806308920e749d6902f08ca157c2b18565099e4bfa9dec8290f294eb62248063037202f438d871f0de21bdc3d5879908f2151c1ef53a590561c729cad3a91fea0e2c9d683071fbe0a8c0f4806105e63eec9ca93b50106055c0b0815d1eda40ac79c804701ee04e4274902f2716038c9d28073017a09149cfd39f0e454eee36c80870112069c437827110a94e967dd93b5019e034c9d253ada75a3eea9dcc04500ed4ede044817ca71f4e3c0c380871ead4ed6340867500ce01a49d9c31107154ec607b8136a75f3eec18393ad82963e229d5c83d10294ea60458282a74f035c81353a59eae3ce49d1c04500e94e862158412a64b0234992539f845a4e7637e8756a73720fc3fac8310fe9088e3ab80bd0dfa1c8a10dc21b0036088a9ccd3951f764e5e1cb8386a72b06b40d78fa51f124e460449390a72707a4116539181fe06029c7c183030a061c7b68f57271b0134053538b88aa11449c4d017267240829c3c069270b07bc11d407980ca01e29c1c6750cde1b0a9c0c06903de08f2407c6450e071c0c407537f809601da974c69b0dd24ba435f537d8cfa19d411b85cea6f7036403b537981c201ca9bbc089030107ee34a85170d8907e60fc81fb0d111c163828826a6eb1a5436e5373838e15b29b8c16d031d4dbe34d9352a6db1afc345936b8e02207a3b7c8310edd4d9e34b93668e0f1c1c9b4c82d0da94d9e16a82eca6cb1acc9a75363839e4d862b6935f8fb21c06380882f0da94d569aa856ca6bb07cc019535b8ada1a3c24d87db0f6e12ca9abc6930946145c9ab53598d4e1baa9abc11d098d1dde41e8776a6ab1ed441887d8a6a71b343755351893a12ca9a7c6930d89206640c866c8e7f1cfc3dbc8230f6d4d3634985ef0d5e1b0a9a5c83d0f8d4d2607382c2a68f075c2c353458f661efe41e87be8ee3208c3b85343858203229a0c02d005e165299fc543013e07540d3533d8262137a24bc67d0ce24bd2246c48d0186125a140c08b03e20a0299dc53b03b94ce604684630766105a99bc69705d54cd607b8120a6670484016821ea663030c0ee532f818a031c019532d8d1a1684995c6d50fca208c41941f383e607d4344532980d6118c1f85327811a3cd4992c465082d4c8e358855ca64301940748074a63f03840ed531d88da032298dc53b087d4c6633b868309f14c5e35786c6a62b03840ee531381c24c460328074a61f20a43e8530d81ee048a985c53b08854c2630b86dc8d931a4c36453078c0217ec35786c4a60b0194071826300ed4c0e032826700ed4c0607382c8a5ff0f7c23c92fd8f2a13f641487aa89ef13f433c84f6a5f715f436e52f99e5e14b479a457183ba15c436e440f811a0eb4207457780ca039403b44278aee117c2af440f884e116c20752f788ba0fc297ac5430db94bce36883ff25e314c436a87c725df20f441652ed903e1f8e41887e2a5d714ec36e52e9903a4b9e41e883aa57f12942538032a55f4afc95785af24e14b963688547094214c235fc68b0d7d) (ReplayFast.packedGroup 6 0x1b147b78181003203e47ad815926263c5a362c2e117ea1db45b18b7d0cde19d4365939106560ccc5fe8b1b16f61ecc362883d17f21f1c5a4810d093a3d7429980f7024a15240eb8b6a97fb1a443b68b630cde19d41998b7b0d8a14045fc8b49021a4d425fcc76d16c62df428d851716d61574a414bf58eda226436c8bf51f164e44a2b937702fa3dc47af80190356225c9bd81431e352fd60a5876d112e055c0ae893527222e7e7ae8f19008e51aa49acf6f28ae3d6a3e2c7c50fbe21123dac8310f6920be1878afa8efb01849c9822d27d63e4a3b6c76d0d0219d43be882f126a4e441c5838706220abc15e823717fa18d4a3a8bf8926b1db43be838b0eda20bc3be866f0cea24d415782bd27522ff47c98b9f04be08dc3618fa317f217845ff4b9f9f1e0a8ca0985a30c4218d414a49358eda0e1c3be482f8efa300415783868efb1df43408675105e3e545cf82b3055e24d45fa836d1de60c3412f82371f463ba42ed8edc97eb1df44178f95173e0abc49a82b30d0219d45fa823706192fd631a8daf1f492e7e4178f950efa1a0433a8c0106da0dd45e28b9f057a2ff4186825f046e3e8c5fc85db17e924d649a836b06ea36e249acced06da32b2417d39101121df43408675061e20bc1578c01173e0dd4a438180905f1a0433a830f0efa24d41598c01173e2f141b6882f1ef124d63408675061e1df43378935195a36d46dc83751ef20be47e7825f0d86400c6db85e71b5124d63408675061e1df449a836d06d633b249ac6810cea0c3c3378f79105e24d413286c32006338467585e719d124d6337868105d60cac607482f8cde1a0433a82f9062e0c847e7825704be0bac645477d8cde1a0433a8d5f17620abc68183870efa4e441878ca106de3de417c83171f9e308412b82ea905b173c2e9846b0c711df64178f948edb1a0433a876d1abe20b43be939107160e1c18882bd046e356c6a9863528e91df6416828927521db449a89311f261df47c782a303d209fc1c5875f05e6206c3a993928efb19bc34082571f1a0bac3be8c20905b1db44168f95126e0a243378681105e0a0c7c98c8328fa3e34175828d1842523479f4c83851224dc7ca882f05063e4c340867519425224641482f9abe19bc340867506de3284186825704be0bac3618c21065a3572416c6810cea4e441878ca1126e19bc0c080f905da0c64610477d841635323b6c66f0d0219d4a3d877d107a1d943b6882f105a4e441c5945706220bb4044817d071608dc1c3945727220d6436c939704ae0af40d58635011e4bfca378c89291e082c76886211db1523e167869106b23dcc0a282e6a8df323476e820b052520b6a3d877d107a20b41ac946ea9171a942a586eaa8df3bf4a37482f905e3e549bb882f1f2a4e44a43cf7901f205147b153999ff6114c8024ba181122e82645c6c319152e86142802d26ed20be4178289174202249c88181050603e49cc547b86b21b2ca3d8369105e0d4c16882cf1742334e9c880890cde1a0433a830f181e0bb407c818097430a249d48f92905f0da4417948719a60db464182890cde1a0433a825704ca0c343618fa3195a33ac15e8ba10bce3382641c2890cde1a0433a8f8d051a3cfc175948b061a08dc12f86c31f46523463d8c830bba322aa46c28904160b946d48f5d275e0e62a45ccad181e0e6417293af1eb9334e6768cd306d21a0433a948984ae0c32a43c82f06ea334ca3ec25719bf0bd47c74cd38d023e3499b8c8d04163b72417c681105e0dd4669933706323232669c0890cde1a0433a82650d86060477a80f905da0ccc646482fa7220da41ac947d06da20bc9c880890cde1a0433a830f04ca1b0c0c08ceb01f20bb41998c0e905f4e44a3e80890db219bc34086750d9619fc18782eb181e336c6568691073207040c0817d01f2075c66f85490daa20b4417883d10621f1c3ec85330ada127428084c719a551f63408675061e33b2a3dc3590cde1a04365834f06a20b3ca3d8c8d05da0baca2b8f9504c651e478c547ba8f651f46448f19290a3cfc14682631f19521602280d92621520e2a48fa0a8fb0a247ca8f2327223de4a418f4d01b25014a3e81971ec605047d65483851a098c7e0547ba8f652067ca808927223de40c080f902863d8aa3fc1491ef151f604480f9033205faa3dcc8928f30e1c1cb947782ba3e2a644c3872722515c33786810cea0af41c582ed062208dc6448635190651d631092fea8e70b441ba834ea75f036c9d74f3b8292050c7af93c71e7551c61a787078e0e1df2a37c6cb0da94dbe230864b0c7120ee41e883b26dd51b67c986071f3551ae0718076a8d3012403c52f9a5f23c62a33c0f127a1519633e86750c7a18e42f885d2a8c711840645461a7de09147e68fe7046208b42d481e51fe2099c7df545f88da157aa2ec3a10025516e0238078a8b30364a02545781f24ddaa2ad45528ae3cec0c28f3ea8af06340c38f5ca8ab3d7c7c5818b1e8950d6a1a8f6f035a3dc2a29cfab035a06bc7c993911eed514605e93a50eb9513e0a48f7ca89b3fa499c8fe6a89707a42d78232a89301849c982310b5e3f9aa23c0bd279e4e4aa22c81b0ea5510e40d870ca883181c7ea543f88a6115c7ea93391fa14f4602f80bd27a204caa1ec83d0ef940562d385af202950ee2bf81e0a8730be46714db1811a4ce42098f4f0856)) (q (ReplayFast.packedGroup 6 0x18e2325c4610cfa19d404581f70c7218f432585d2aa0b115429680810db21b5ca829509811a119c2098417075a541c22153ad810203549d6550781ba0322a82c05d1f623fa4069808b03ee540e1438fd503e20aa47e29501817a092401c94ff8e3e510c03854fd8c721724327900ea9f70d24a7cc6071a3153de81784d91f1153d633f867507b613fc7f18f771fde3fd426c86e51ced53ce7aa93a1204553c67ab93a1204d527e8008ffd1e9a14b4a4f54ef9fde3d2c7f5852d27423fa2a76c64f1fd51b7e36f92eea9d70d240bd54e9a02e3ebc9fe844d030e36c2a73cf791efe4fdca5a54e58e42200c3ea871d10561e847f1944d1f563fbc7fa84050dca10642a985650ad2123c7f5546b8dca51aaa71cfbb200a4e3c1a4828902f6003413c549b9fc63eac7f78ff50dca526aa70c725017952ee1a486cb0c0e14b42978d5f04fa09fc78786e106ce52eaa6fcf850a5a3dfaa6ed02f0a5a4e22a6dcf8908a63dfaa6acb6b1fce1724a6a54d9a9b20a941538ff90b924012a6ccb6b1fc63f9c2e49418a9af206c37a54d5a89a114c7fa54cba832532aa69cfb102923dfaa27d44f1f5d534631c85c90c9e404c225900ea99f3fe480093390a5a3feaa66d44d0a5a3fbaa65cfe3054e4012a51d4a31f55532620b94b3075a3fdaa63c15d29552e7e9e094c71a8e05ec0788b9ea98f36bc1a48f771fde1b9426c8556a98b097c32c54c39f5606147b054c1883211e2a5fc4d725dd52f612082c305e60e341bd4f3b80ba02f439088030f121c7c40d87990e3a20ac3ae871b10521c2401d839d07c201c42d18245047a09040f182f304f23cec1bd54b180ba006c01a94b0a97707b40f592ee9a7719fc2a2867507b613fc6a38d3b0a5a13647bf54b9900252dea368fa4a96b181c2044aaf8dca14b45575419854a5062a59c71f10361e6438d88290e120e6c018805d007601c41f093a5848a4e92a58c071048a08f2a57c7af0f62206c3c687990e4a0f8405e839b07420a9420b8fe8a95b4f047c98f9d054a13f62b484fca957053c7b854a986ce4bba9fbc2a50692003c008817b080609fa26dc05d27ed135637280f10a5a180c0bd8557068e136c26a92eea94f4ce480e54a589b24f42a51c1491eed4ff69fe9017089e4082a50c71b0179527e9d08ffaa93b4f047c981e90445526e0e38552a9330d2469e5497a6723fe2a4ac1870ad228aaa49d49305560ab47e754939fbe0aa480253d9a7b24072a48c4d709a64bbaa47cfe31fd21b942968eaca90f0d0c1a586df290d523617f82fb25dd52263038d408447088c1175487874e0ea49775483888e02f2a3ec6071fc5205e41888170cd951ee0f48349051209e27c1cf8306d60dbc6a34cab9956366c1ba8cfaa8f30d241bd5475899e15942ae546f9fea4e547e545c98b9218f2a35c607203950661568ff4a76305247dd53a58b4608f29c5c56908fd4d4622c938a9f6b4f3c1184f9f9f7219347dd4f8399ba0db464d4f5f90061e227aecfab272a3e9a7adc2990cae0b1a79dc38d1dd30a241614edd802602f49d286f29db3193431a4daf9b5e3e92718c79907bd36e627685d69b6b019c27481389b5f0d247fa4737836e020439b4da98f1a1e7214bc087052e0a0a39bc37b02ea1e2c3eb873699db502405e4ce99056338638e80bc89fb02f423f84fd0e352dae04581f695f72dac57d482d8cfa19d44164cd3869209e2656ce9d07fe38c2644c6330cfa19d436b8c8882fb022436c82c301ba05f4645d37701f206aa400c14727221f24340867510024e5c1874c898b9a117432c4c83907e1dfe418877e91d3200c3b04801828e18c69c880890db2515c0be81ab011e3cec7ad81551ee1051e4748f5d028e0914a2d8f1928f21f243408675061e1f243408675061a051c4748f5d01ee019c7ca805d048a094412a81631f1a3e8c7cf813903de133c27484ed047a3e847cc85a30b7611541f28fa50f320ab4372881b100218c262cc3351ae91d8e3d887198f1a1c6238bc7630fae1c5a610c03700723cfc607cf8d1803037414c82c297f3021c06e829928311bfe37f87b095472a8c62c810b14b12a8e084810d154523a60838bf9028e0cbc0a3824511d205640ab8f191f16038403d4bf98cde1a041764bf583820e6237dc7d70df52e7e7c286e51f112df600c8045035605fa5b5cb6b1ee2057c78b4b6b82a2053478d4afb9f063ed40a48f3295df019c9d8490b87420f7a44bc64f0c711c1638287ba8f931f244858147048a19bc3408897181e0bac176805328ae4e147c7824b260a3c6244bc32f028d20be2e082408f930c8c0a346eb907e1b1641887c8828f19bc340876d1132051c58d86eb030203e43628afb062e0bb457746c58d8a04ac340867518020c3a0a3c1470dd71b143b68897029e05145cf4147905e1b145fa81c10eda2d8c5be889711321b2c0c0817d003203e40eb81d316d601cc2a486eb0ada05440a38f148dd715243ec87dd10621f7c3e488450a661984375482f8d8a04ac3b68b0516fa1a0433a836906ea20ba410c82310411b165fa876d160a2d8c5be88970cde1a0433a86c515de0bb4175805317f230043e3837515f6334c18780f726f204e478c81631f3e13a47d0854916d6075c28a930c98034e5c5fa4bfd8e4602f25fcc76d160a2df458d836d070e1f1e7ca93911ef11b165fa876d1132) (q (ReplayFast.packedGroup 6 0xe041af86052919545602e808b03ee0a1c7ea80230062078c0f882ab1f8a092411185a307e650b2417c52d203203540a4902126a206e4040805d018e030c23783db02de3fa415380bd0e3e1c8440d88030ea61e2441794cf04e70e2c17995131faa0c1c139551380ba092c9c9482f8a5a4084153901903721b5c1a486e506fa0e041c682f32a26545432c825f105d54566b18641203e097c1655513869206e415386e5070214b4689c2f51fa905be06380c5029214b481093510372020402e81f7050e3f5401681e303e20aac7e280bd04921c7c40d8753045a0bcc09b838b29be0bf47fd41499a260524046933908ce104c20b901308320e6c0b79023280f02342338417004a54520b7c44901aa18e431e863f0b4611ec97e951082934dbc689902302de40247f78149036e06b4a039000829318f42d18d13203a111c06a808100ba544c800838b02924f9c80985c90b723f6c81682a303d254661278222a7cf111c02e93e6aa2718f42d1844701aa020402e82a5017a1c7438f882b10361cc43ae87990ea64fdca8890130b9216e47ed951d2059544602e83e0a01318e40458283050e008c0b9c2b9019105be689901d20460314235901307424024800816f1fde05cca80c1ad280f4e5c7db4173870e0e2c689901d0742111c0b9805d02920f842d18635057a1934816825515fd052680e844701aa020402e879910361c7c05e82a31fb64e5c1838fb70292537a0b7c38b05e60e1c81180d5010201740fb82871fb6078c0f88fc9049200e4038870910521bbc009816f02d62892804cd1308d6404c1d080c3018a111c06a8173010201740db94ff1fde0a9405e871b0e3a1c7c414882b10361eac3ae879907c2168c31a863f08f610641ff841b083a09f48048f550512501aa7fc05d03ee0a1c7ed81f1055254047e453ad8826105c20c839b2759511ea7f80bc9a731eac23d4d13a6de05cc36c86d71a72511c0468413082e00941d680c90886036c2c28d1f0a92344aa23cd390c7205cca23852d0db23fec80c8387272e34ec2c28fb12a1715a4494550582923ec269dd3b5268534e60b994472a0a14b40dc80810db219d433f846b08ce40347fd951309fe537c69d84d90a9234e49cb8584aa0b14b4a8286392a160234a8884171fc600949a18386aa173fec7f483870116542615b8282aa0b059436c80c508ce3fec7f4838703ee0a0c1438fd503e23f141248297272e0abc7a88fb1034e061c50f5447a6de1b6436b9505011a119ca238412aa0b541415295090a5a06e40b9808100ba537c80c80f101aa112c05e871b0e3a1c7c414882b10361c243d587310eba1e643a981752a1618e431e863f0b46546c80685c91faa0bf40f48232aa17406422580d5018a031c061846b201a4e94a858278aa0b14b40dc80812a1a54140468467004a105aa84d36f00ce05cc36c86d72a0a0a94a849518aa3f0eb406e8442aa3314b40dc808100ba406406a844b017a1c6c38f882910361eac3cc87532a3218e431e863f0b46546c80685c90b723f5480f951d849e4fa2a8dc44b01aa017423f854707c95466040852d203203540dc805d089602f438f881b0f321c74415875d0e621c6c41487ab0e12019c06280c308d640349d282792a1605d4076800f07be545e2678138a74b01740f18011000a07a41f08071274a3f52a85c1830db21b5c144950b014e02b40288438aa17406422586d90dae10fc7a880931a56152423c538d8306030c0628185030e3d9c9c68f50aa0b14b40dc80812a1a5444a26950b2a09543680c844b2a05541e0468413082e122ca2ec025019105ce9b786d702e6023423384130db2511e20b83ad08860094a83417382e609ce0a794de82e705cc0b6817100ce09cca2e900107160c1c7ed936f04960e2c179838700ba408c06a8a252a2e4072512d0230102111c5128fef0546511a512d02307f6059436c86d701160a0c14b9397055e3d5421f81a7083a2892a2ec08106923fbc04581f72a220a1c7ed901d03c607c41548fc9049200e4a2e936f2045517602e80d5088e088c05e85a30e3a18f4415846b0de65174809427384e64dbe230889684e7019ca868273299e0e1c296817101024dbca899517811a119c06482c10c71544e80c844b2a314dbe033950d0a5a05b4a89427380ce5434296817302da05c4040805d07b61154a8b951b08e211849b7949f1ff6033401b808d0826105c20c839b012e1c54389881b10561bd438e801304e602f29b7c4610cfa19d49b7838b0c7a0c1c2e9551b82da14b4033950d07b6545c36b808102e214b422a9519011a119c20986d9082e0eb422180672a0d546602e8ffb203203541c582f3060e3f54151939f83d2092c9cf80bcaa2f019ca8984610c963fa4a8ac08d082618e424580c8aa27019c36c86d72a12543e0b286d90dae3fa47fd9019011607dc14183871faa092c14b82b7272e0abc0d3843f14621614515847514495436296817101020d24a8694cd011607dc14381e303e25444806950f08ba225aa88c08b050e00c42338416aa1f017480690191faa3f1423580d508960aa4124863d0b46088aa86c3490a5a05c41ed95052a1603a4230864b1fd20234064550b88aa14b404086d90dae540c04684670826105c1d6844301b60322a81c05d1fd2406404581f701aa540aa82c3db2a0a11c4230864b29da) (ReplayFast.packedGroup 6 0xdf6045871d10561bcc38d88290e2205bc040805d052e0a0c1438f550512078c01b8273a97e02541fe816b82d6004a0b7c14902de10b4139837d293e05249a88081037210b40b7827306fa4014153805d017a1c7c40d87990e3620a43d5948d074a24f4a4693390db254a46af8d4b1ab3023402e86f70c3a4e1237bc08d00ba1bda1d2d48d010206e4153852b02da0d2c1a183a5127b3ff40ae94b2874b017405e871b10521d1499c893d00ba02f438d88290e8a1eac38f881b0f32356404683a51ac64e1623f847b0a8e10641ef839b0829358e30e8e1e874b017405e871b10521d1438f881b0f321b2ca2483a507ca0e34783854703a24e5c77f4d59a91a1524a948ffd070e52cc1c681d086fb06e4040834906fa033406a8d5929e10df6152826d06f935663728d1e8def54441f2839b0a8e530420a437da6a2017405e87230fae201439088030f1201a499c86d7291a1bdc3728d5f07020df4179838d1ab2168c30e8241298a358a6acc0690cfa19d436b862f1ab218fc2e6952304be03749c282a105891bdea46935100ba02f439088030f121c7c40d87990e3620a43d5870900d24ce480b90270dee0e041be82f3071a51242d18243048207bc1228fcb007201c2a24c05d017a1c7c40d87990e3620a43d5808d2a22546c26d839b0c7e091420b80c3059509ce0b782732892527e06980cd01aa527ca59d48d272e3ecaa24c14926a202040dc842d04e64014153805d017a1c7c40d87530f321c6c41487ab0cea05bc99c867d0bae1b64a4694492a5252cc6ac8d5f0c3a54ac6a5cff9272e3ebc2c28d4aaa5716bc9c58fcf272e3ea2a59c08103720a9c02e80bd0a5605b41a5834329665482a94d3390dee549e7fc939702ba3ebaa24d449201d52ce38d88290e8a52cc49ecff9127a4e5c2b48faeaa433f3c9cb950782ba3ea2a59c71f10361d4c3cc82a700ba1b2c0f485af074a08cca0a8f06a91b0234a465449854e01747eb8ffd03d216bc1c582f3046524f67fc8387272e0e340e88fae84e7052433a816f267219f42eb842d037202041a482a504e61b946ac8d5f0c3a358ca4a893d01aa512249ec6e526a2017405e871b0e4220a440187ab0f120e041be838d1279525622d9506927b1b946af8675267219f42eb8d590c3a358c49e808d0db21b5ca4a8413082e0324a83951ea92b1b9433a93390cfa175c6ac93510186116ca5985af292a3f5aa59c2f51fa152566af861d0b5e11fc9c5856503c23ea2139c273019a0354a7842739fbe0a949a8805d017a1c6c38f87211052206c40187ab0f321e2499c9017011a4d4413986f7204e523622d80eb28bb517420b46f780ba02342a7854907be11e41cd8419082910b621686f71f7b2dac7f1838b060e4e5ca5146f78dee0524216900502de02340b286d9105e0a0c143803103e2105c22d948d29260aac1c38fbd1fae0abc14b93971e9216140d38fa904a25252a46c08d050e00c420a841903e20a0c144933926a206e4040805d017a1c6c4148711291951267eb85af201d4eb630f8621280605b455e5005a5fe401237bc42d02de4ce40a493510372020402e8ff51f9a3f8c155882f0dee1d4c155838b05e6092ca24442d82de02340a493510372020402e882f085a01a45b594cd283202f49d6840f08b63f94a598416a75b2daca0c808d0a563faca7780c3275953be5b58ff50dca347c5b58feb26a202040dc805d283202f439088030f121c7c40d87990e3620a43d58ff50dca3c14365834706820e942d185a51fe201a4046825f048208f4179803106fe10541c68419059618fc23d482f811a032c06680d529de0a1c01180c908b60a5c7a9442d82920da4a49816f267202349a881b90102017405e871b10521c44216882f05060a1c144803103e2105420c948d852e5234a5fc037013152367a48f4f1e8e16bc12484da905f1b940a49351010206e41b4949300ba02f438f881b0f3219d40b793390cfa175c29586cb299a3c147e685af1ab20d1c1a083a580ba54441f283a5297d10b604680811fea0a0c1438289006207c420a8fcb083210b401c80991ead09ce17a838082df20bc0a4852d204214ac9a881b9010201740b78fe9054e09cca938ffb071654a405e871d0e3e1c84415881b10061d743a987892a425232a94c0d3272e3ec2a93cfe906921b9449f893d01d60322139c1490a5a40840b78fe9054e20bc9a881b90102017433e86750186117413980bd01a603347d88f51272e3fec1a486e51abe5474a938d630c3a35642e6825f058e2c2c14c82511f89549e22e900d0cae322480f85a51ab109ce0a4852d204205bc7f482a7105e1c7c40d87532a4a09cc7fd55258e461f5c402872110061e2481082a726a206e41a486e506fa0e3422e951d201a030c81095230c7e195c31785a5203d548e6af867d0cea0b2c6b1825f0c3a17346ac551da04219f433a951c82df0524296902126a206e4040952302de5452a91c0cd052e3d42a8ec5d7285a3562417c52d203203540a490210a564d440dc808100ba20bca8a8fe9054e02f438e871f0e4220ac40d88030eba1d4c3c4948d00d254747fd838b2a430c1c9cb950529bd547681083490dca24fc06480e72a27406436c85851f62352e2b48d4aa91b0a9c7ea948d1ff60e2c1799512a91b3f540f482a71e1606e404086cb06921b9413c827f06fa)))) (q (q (ReplayFast.packedGroup 6 0x158c273952982a2406a1d1c1ed03ee0a9404081b700ba02f438d88290f5605241398563099e40aca808fd907460df4a8cd00d27ba3dfaa80c55f0aca4e92815c2730ac6405c78084e702a240aa9d2d4fd0c7218fc23f43a3829207dc1528081036e017405e871d10561d741a48fd903d209fc1ff83a2a5e3507c7c04f01a02e4f747c4437d836e02041be43a384e6017405e871b10521eac1b486810cea0e8c2d6901700d64f747a383151f120bf447c45ad80ba18e431e864f0c9a168ca8c9024874709cc2af856508f109ce234846d202d07b60fb82a5010206dc02e80bd0e3e206c3cc871d10561e843ae8731069205242a286cb04e607ac78581ed0ac6133c1ef875d0e6202040078011074605d413c836725e107b60fb82a5010206dc02e80bd0e3a20ac398875d0f4209cc0f585ad00d21c7c40d87990e3620a438483490292117c80c93a504f20a240618069010206dc02e80bd0e42200c3c4871f10361e6438e882b0e621c6c41487ab0e1207b4a8885a30b4a52f412f901e83db030c040805d000e003c0388175048a060c9c682c71f6218fca94933083d70d2415281b701021b2c29793f70c0e101c13f893704fa357c20c800d03ce07b40f582890dc205d40c1836701264bbc77d8f01009e02ba2d6c27307b607dc1528081036e017405e871d10561d7439885ad1faa50b40f4824b044516b630d867507b619f42eb8349054a06dc04086cb0a5e181c13f8d5304fa00340f481ed03d616b40ba8f03295109ce0fb82a5010206dc02e80bd0e3620a43d581492a0209cc810846d0c724dbc2af863f203254a62b2847e84e701a40fb82a5010206dc02e80bd0e3e206c3cc871d10561d74398871b10521eac384834902924fdc13993e7270a0f7c2d1841907fe107426794b1126e09f42b18289018611b40558f56aa030f6c0a4867d0cea5404810846d2a4718e431e95058c9a174aa80c1f7054a02040db805d017a1c7c40d87990e3a20ac3ae87310e3620a43d5834902924fdc139805d270a0f7c1ff84cf04fe158c0f4846d1fbd09ce02e8273280f117c2369026a70b01741ef947508f107de0db8149010207dc0468465082e00c49c2828707f6513422b84491fea501c7f5538588ca023420b8031050e11942af8565011a105c1cd841308320fec02e944d06fe1e543cc882910361eac38f8479017a3faca03941883ef05249c281f72a024ff4226845327ba4064a6d84272a0954060fb82ad036e0524040805d017a1c6c38f87211052206c40187ab0f321e24a808b6b1fd209047f393dd08d23ddc2b184e702a23fb2120c3a104820dfaa81c47f28ea0f7a1bfc05d04e509061d08b6b00d20ab402e80c308be3fac9f383df0b4616942678ff10aba097c2b2824108fe0bcc31f862105960e341bf550183ee0ab40db814902d653127eccfd127ba11a47ba856309ce05447ec42738ac6133c1ef416b8116020402e80bd02924e5414b8283050e0a2401181e302d63d1c139900c9e8f1b6423485630abe032427380eb01ce161a139c71d10561bcc38d88290e22020402e8fc31e9e00e4139416b8102017405e871d10561bcc38d88290e223d1c01c94f31faa3d241d0816aa9e701742d7824904453d1e38e882b0de61c6c4148711010201747e28f47074200dc0b5c16b012953161568081036e017405e871f10361e647f48fcd27623f9c9ee8469298a3dda9d8c05d074216bc1f393e7099e3fac22f856283ef05249c2902103ee4ff422393dd204e3e2421393b083ef3fd404581f706d2524c0db808100ba530405e54c58ac603c417e84cf27a1530638f881b0ea63fd404581f71fbe0da4a49805d28de09240f28287045a008c01682f305fa04dc7c45385836e0204236855f0aca20bc5b585c90c723f9c325863f270a1e5441487ab08fe53b2a5dcfed02a23dda325d4bb201a3f9c223864b201d52ee1ed844f08923fa43259018a70b11b42b184cf00ba242c496c3db1fd2192ca81482f88da158c267855f036e020436c867d0cea18e431e864f0c9a174c03593dd09ce161c07380c901163fa47e694ed1eee0aa4223837d81e205be17e93d0829305240b7837d105e4e141c0c92d010206dc1a48380925b033406a94f287034ce4817901308ae0a9c02e80bd0e3620a438f881b0f321d4c49680690e42200c3c4871d10561d743d5948d204652eca8885a30b4a40b412f823d0482078c179827f0c4e0e02a5dc2a7011a0e6c008841504fe106468f861f08f524b681782a72026115c02e867d0cea3f6c2eb81e90b5e08cc49683e505e60bf4267813d1f0920be0a4816f205e0df499c901308ae02047f7882f07fa40040db94ba905f20bc1be54bb811a53fa1bec14902de40bc80e837d01a603347db8f55272e400414b94fb1fdd527e7ed902f0cfa19d480994498bae4e7e2d78d5286fb05bc80e837d270b40046a5d397127b05747db442d810201749cb838b1f6e0bcc0d6939e87fb020402e808b03ee3f6c143838b0556078c0f882f31f92092411687570fae1c8ca8080bc86fb05240b7902f08a6020402e81b7055a02f438e882b0e621d741be8b6b1fde181c1a494bb04fe00340ba437d829205bc8178453010206dc02e82ad017a1c74415875d1fb60df47f78607069207a413f437d82de05248178453010206dc02e82ad06fa02f21d2c60325dd) (q (ReplayFast.packedGroup 6 0xf7c7a482890f3a107438c94be83db017438e871f1056206c398879902d20f7a0b5c16b0b523f6c26c8f7482d740b426c8f86827f031c340867502d60c3409f416b836e0314040802d01da03dc143817b02ee0d24a614169836e0524040800f074205ec1a4892c829305240f681690196034c06680d50c4a54b49cb80871f66117c68b4169a02250d40b4814902d6157c2b181ed00da24cc9d8838b060e514c2b98afaa8a71b6480784e70b0d40469d8943502d205240b5855f0ac607b434086751266500c2b9838b062213cc0afcfaf02be4042a1ac1ed02d605242b1855f02d250d4a299005089a2dac23884cf01021b649d8838b272e0bcc18392fd0b0e139c7f38f7d054e519aa29c5c92a4d50d6238814902d6500c9d854158f5611faa01c55f0ac61b643408675272e0e2c2c384e906214ec60b4814902d6158c0f681519ff24f742738f7902a23ffa718c4710abe158c36c86d7289201ac99c84e71e8e161c04393971e9a10fc7fd8d55883a257a695c39b0742357c80c46259ffa109c7d6416987b605240b5855f0ac607b4040805d0cea19fc0b481f70c4a24cc695900527fa3dc415392fd017a38c47fd8d5520314bf60b281ad286a3eb47dec307071538c61d084cf00ba1c7c40d8e309ee32dac2af85630cea19fc7f58fe31aab15cc1c5830709f534ae31c864f1a4d18960b4814902d6157c0fb8b6b0aca158c26781ed01020174224840d200a18947fd8fe9272e0e2c1538fb105e60c1c0d694671efd18960f6805d02d605242b184cf0abe15940b4840d200a112404083a107be1e543cc882910361eac38f847f08f210741ff8625017a05c468c462596d60a9c3128f4b14220374a97440d889218e431e863f0b4635520b4c3db02d607b40a4808100ba51248028457081a34ac1bf879910361c7c05e81ad02d224cc7d894b31f5924ce21393971ff905a60f683db02d65124802845701021034695805d02920dfc3cc881b0e3e02f40b48171035a1e54414871102ca1b641fd952b2a46023c01b809707fe24cc5388427034d0dfe22b83db0ac6133c02e837f07360e846af942d07c9357e04684169a570a9c15594931f9a3f5c04580eb1a2f4ed4064437f88ae0dfa206c1ed07b605aca24900508ae05242af85650ac6133c040805d1a2e103469585af1ee23f3c1539397017a06b47d44d2b80ba05ac0a48563099e157c2b281ed07b651248028d17081a115c33a867d0bae02046958d5e9ee30f6ca1685af011a105c7e68031050d357e22b94031aab0f9497e847e881b115c1ed871b0e3e20a440d87ab0f3211e41ef83e508320e6c206942c9a2f07b41ed816b2892401422b86750cfa175c0a4855f0aca158c267808100ba0e841ef87950f3220a440d87ab0e3e11fc23c83ff1a2e34ae0b880bd0556548268bc63f1abe188468b416b83da0524234952703da052422f816b1ffa4e5c693c15d1f651bf668b8d5f0c42356a0b5c1ed0292119437e8d2b1a4e07b40a4846d200a53e40b54d278dfa052423281ed1a4e34ae7fd838b272e0c1ca694d27888a02040f6814908da40140b582a700ba05c405e871f10361e6438d88290f560e849f383df099e15742b2847f0c42358a37ec1ed029211b4802816b054e119423484450102059402e806d0cfa19d42eb8d271a563f54a16824b0df934ae0a4846d03da53e48024d2783da0524236900502d60a9c2328445010201740b880bd0e3e206c3cc87532a4207a42d793e7046650547fd4d17a80635520b5c1ed1f7a07b40a4846d200a1194234845f088a0314040805d0cfa19d42eb8d171a4e34940b582971fc63f349cb82ab2762514c9fd416b83da3d340b59397035a3d12692c6d90dae023c20e843f1a49349e7f4942d1ff60a0ca018387056e3552692cd271a56189c6924d1783da0524222808102e205b468b871302d60a5c7f193971b6305747d5416b83da0524236900508ca11147a5816b1e91345e0f6814908da401423284451fd23f540b5c2ab02d51c4e01b83a1083a025c38a8713103620ac3cc87ad270907b60a486810cea0da40f680cb01a6033406a9523069254b40438d171e0254bc6d894f1084e3ec47d78fa900d64f7480d83151ee23eeca98c2fd0c0e3282a78cf0106d215143408675201e4064a0f92f11fae01ac18a82fd2036328430390269e03117c234900e9a2f05240f680d3019a0354a9680872a460d24065867d0cea0f6c780952f289254aca7885d727423f5c2d78d16aa5f01a40644f0182921194780552d9ea6109c7a2552b87b619f433a94490bae54a42138fb11f763ea4303939eaa53406481386071265548ea8284271f560a5c7a255059ea60a5c7f554fb9fea0a5c7ab54498cfa19d4a914f0183da0354066814908be501c80c8f53052e53ec7f541eb8e621d743d081ea92670f6c33e867528923f5a0f6c14903da11941d1c55f03ef023420b83ad004a104c36b948d0192037498541ed829207b42228563074607dc80693dd09ce54a47bf41f7829207dc0f683a3088a0d242298447080224cca7e902a926724dc499844506d21a0433a901b27fa3c047ef93dd05fa0c54650501b8cfa19d431c863d1e8e54121d1c4450abe113c2249019084e15cc7d8815f203507b60fb82a5036e0524040805d017a1c7441587310eba1e840f683a303d640349ee84691efe) (ReplayFast.packedGroup 6 0x1e003839f02a21114224844d088e38c49c44151873e3f3c0038149297e158c2af8e31099e159480281510cfa19d41ed8f030b5e175c3ca8ead1d4e20a430f9414a97f0524040846908da11947fc90051ff616bc1d093e7200e50d63cb871990561e821cfc00702920e7c2228449089a111c4179388873f06dc00384710292020402e86d9073e158c2af84cf105e524c05e871d0e3e20ac40d87310eba1e843cc8f030e3240ac7ec806b26724f74273837d29ce161ca6280e7270b022c06447198ac6133c0a4882f010206dc02e80bd0e3e206c3cc8f030e3a20ac3d0875d0e621c6c41487ab0e12157c2b28fd1202e11e420c8719201a3dce04684128e3305240408719083a52d47a782971fcd3c0e02e8d16905f512403593391e8e20bc1eec34912490e7e0db80070292020402e846908da1194a4980bd0e361c7438f88291056206c3d587a10f320e7c7e88fd51fbe0e84a1a9384873f02040db805d017a1c7441587a10eba1cc438d88290e1219d4236867d08d2175c23280c702920e7c8068f730e3210121cfc081036e017405e871f10361e6438e882b0e6205241cf834902f634fc076800f01e216bc1ef95171f110e7e04081b700ba02f438f881b0f325304a6285af272a136c9f382491f89001e2388149010201741ee800728363c0c8008fcf1ff206e403593391ff652fca499005017a1c6c38e882910561c2439887a1073e401aa5fc6390c7a05cc2d18fe305460ea2a0dc44b088e4f62781c1b7000e0f740a4808100ba3c0ca4980bd0e42200c3ea946700d6506c7ed8fdf0dca27642a985691f52514e07380c8a83702040db805d017a1c7441587310e3620a438481b70292020402e9453297e0d240bd8003283552fe99c871d10561e840a4808129825264a5f54678cfa19d480990170bae1b947568d471d66275c30e83491d6a05cc7f34f038292512431c863d00d6168c0b98f0327623f32781c1b701020aa41d4c24b00ba02f438d88290e1201c4002822282e7022c0b98282874f039c0ee400787ba0524040805d0d9603142228f0320023c1c7fc81b9267211ac7fd9493200a02f438d871d105220ac38887310f42401c003800f074e0ea40bd817706b6519c7f1834b0c0e1b7c7595467852e0a0c7a68289083a0262803d4b5080a3f8c20e82971e990e7e99c8ffb0292020402e86d90dae0e6c003800f073e01c40bb8ff70492060c7e0805717f210fc1e94f03888a0f740a4808100ba06dc8039493017a1c74390882b10061cc43ea8fc32672519c78154bfa03a3fbc2028297083a3d52a3dc71d10561d7439881b701024e24a6093f728f53c0e0db844501021b2c7818fdb1faa3f7c372945d1a8e3acc267834109aa24b47ba5467a6721c7441587a10292514ca3d946729331b946ff5467836e111406281490102519aa3dc71d10561e8439881b7088a030c062814901024e24a6084050692106420d841d02f2402c7ab818300a202a2a33d4ff203a52d47f7545d8dca155aa29c71b10521c2402e80072837092c0384fc3818a052433e867520263f4480b85d70dca351c7598ead069218747f38eb5272a0a0c1598fc304922d9a803c1b7088a0314040846708d640347e882a9017a1c6c38e882910561c44398875d0f423dcc202800727ee3f9c14b82831e9e0a2404c4f738552030c06280810832106c20e90071e9e0a5c0288fe728f602aa38cc1b70102017400393f700e23f9c12493951f850f760a4808100ba19f433a83db08921c64a2494930bae0f748008fcf200a06e42d780bd1d5a3a9c38d871f0c3e20a440d87ab0f3211fc2a58d1687bb0f6c38c944929261124040805d036e02f438f881b0f32345c7b980e707ba0234a2e43dd8e3e206c3cc871d10561e8433a83db0cfa175c224814901020f74a88941b285a16bc2029435a96a10747a4cfcd052e3d22a0dc14929824ec61a48d1087bb0e841ee901d204240463728eac9ee7017422483db28921c7c40d87991a2e1c7441587a10e621c6c41487ab036e19d433e85d702923e1c7b9808d0826105c20c839b08f6506ca884f7388e21b642c2844907b605240408f732a2250b42d784091fb63ea430e938a9f0f11c436c8585029240bc7dd94c10ad252627b9c1490102003c1d083dd02ee3ec40e38e929a2f0f6c1ef83e507360e846af942d20411c6622483db0292020402e867d0cea1c648008fcf0372345c80294930bae16bc05e8ead1d4e1c6c38f861f1052206c3d5879908fe152c1f24d1788920524040805d08ce3fec1d08d1727ce168c2d486350c9a400a68bc7970f3220ac40d87a10e3e101405e841d05462e7e7a682971fc51c6622483db08e2020402e81b70e32524c23780bd1a2e133c4968081036e017405e872110061f5438e882b0e6203140a48165173e53dca7f9395050e13647b981e329e63dd268bc71f10361e6438e882b0e621c6c41487ab036e030c06284490292020402e83df07ca0e6c007841502f605dc20c8349030611e4a608565038e16bc0ee8fa88e3306dc06380c50892020402e8719099e345c05e82a505523f6c7e684d9050e3dd401681389a2f1c64267846708921c7438f882b10361cc43cc81692a22168c31a864d02d624b6063879d8d0219d409ec30d02791c6623381b7018a1124040805d03da02f415282a9125a3f341d082970506))) (q (ReplayFast.packedGroup 6 0x1eac40d878d10521c3439c87d100e2154c001837702f5057e23886d9038215a42c2815e86ff2dac02e85a30b764f9c7f8879504aa20a4384807102ba053c0b18159006a00dc01d82311eee3fb47b08f4b1fca066c260930c83db119c236800716d601a40a4808100ba1c6c38e80bb105220ac2d187090f561cc431a94b10c7e193423d847f03da40047f7902d069209540bd800300e107b620c84670176168c31a864d0e3e206c3cc80c3018a052402e83fd03da3fec80183a1083a09541ef8f4d0a960dfa0f6c14903da0d242a58d4687fb106423380bb0b4618d432680c3018a11c40a480811fc654347f881ed083a09542a58f4b06ff2d9c15980aa84633eb41528faa82d340041528fee82bf34f474d8e9504ea0ddc7f140bb8e3e206c3cc871d10561cc49f3951102d23fea003c6810cea001c1c58311017611140af823128924f741bf4231a5fe4d4422b8453283e52349fe93dd2039057e22284710892500ca0d40bb800e4ed40a480bb0462057c7eb80eb291a225c0648fd525fe022c4e786071f99057e11880bb000e4ed433a868107160c449cb81490cfa057c97f83fd035a16b47d9856309e603ac7d785d7019216bc4e543fd800e052405d815f07fa4bfa0afc15f070d08c605d8007070e4e5c0a486d908e2500c2c282311f523f6c2b48e9b1d2a271469d86391d2e187c97f4231a72e16b41c38369029208c4802815f8c7234ec15e824b112102ee0628007276a4e5c05d815f035a16b47a38fae82bf001c0af92ff272e541c1fec08100ba0aac05e871f10361d4c0ae893c84630aac040805d017a1c7c40d8753127a11c49cb86d90b0a08c421683fd1fdd24f61c582f3272e0174125822d272607947ae42318102017415580bd0e3620a43d581490ad23a6c74a861f271502ee003815f25fe0e2c179939700ba24f405d81ad1f5216bc12593cb046124f60af800725fe4e5ca83800707160bcc040805d055616bc125893c82bf0314003838b05e60e1c9cb81490102059402e86d908da118423585ad02be3f5c7d9900f0496054449e82a32a0a3fac04781870506069c1578a28927b3ed405e415f800e4e5c23685ad08c21b642c2846b018a0e1c0a4815f20263f447d78569049634f474a8b5f055e0a0c5f682711fcd16b60dc81ad1f6d057e00393972a0e11b4003939702be24f21cfc2a32725057e2308007272e1b64236858508ce03141c38369029202040af82a30b5a0e7c7d8950f0ad24e3412582af16bd0e7e1d0839f27cd16b62d185a90c6a193415b82831fe10e7e9cb814901021e5c41587a1080a10746d8829702ba3d120afc38b05e6017405e871b0e3e20a440d87ab0f321d4c0af9511002208ca0afc61b272e168c2d486351f3e18fc9c540078292001c0af8ffd01d60e7c2228897273216b4a4b439f800e057c7fe80eb02920e7c800862508be225c2d68ff927ba51fa1cfc00702be3ff4075814903720e7c44b90050b5a3fe4035933915f73fec064882f811651f44e745ada00a3f3c33e867507b616bc2eb89c9139603221cfc00702be3ff47e7808100ba116c22e84611ff63fe4a499005074216bc9fa415f800e0524340867502be11141cf882f0b5a1d2499c93dd062a536c815943f05fa33743148cda8e9311140a481650db24ff480793a1084e069ca748a868b5b0f6c22b93fd291a409a1cfc44506fe4d44817845708a6529ca33437f888a512431c93390c9e408c228901882bf06dc0038149010201741cf85ad105e524c05e871f10361e643a4837f1fb20e7c00385ad036e020402e8149105e524c05e871f10361e643a4837f0abe158c267854500da0df497884270ae6057c9ee8afa8e93158c267805d1a2e40aa2d6c1490cfa19d4062845f08d211b423294071e023f5c80c85d70b5e3a9c69f8ead0c0e0db430f94c51b2a5424754439f836e001c0a48081073e16b43a48fdb1fae3f7c37280eb13ae2abe4ec80c88e9306dc040805d000e0e7c2d69493017a05243a483db26723c0c55783491a8251ac6a34aafa6720f6c03581b701024e14557951528994e168118fef01d64e12557c06b02921b944ec80c902ca1b6407580dd01ce54147d981a7030e2aba781c1b70102017405e871d10561e843ae87310292409ca60938901d60d240f493f7080a24940bc82790832024c0c18289015a3d5a3a4d493029219f433a85d728ce1d242d789c91d4e34fc75683490dca187c7f781731d511d2638e882b0eba1cc40db814901021b2c8178f1129820d240f48d4702f205ec13c8d3f0dc603d407983670b564bba2d6d4490c7201ac32781731fae3fac15481e90b590e7e0db80070292020402e80c5073e524c05e871b10521c443a48f031f8611748118fd7204e1b946a383491fd654149ca8287050600dc7e3801b005a078c1448249041a02541708109030604847b44f03829219f433a83db0bae3c0c7ed94991fbd3c0e0db808100ba02f438f881b0ea603140a48f030b5e34fc756834906ea1b947f793eb04653c0e0db808100ba02f438e882b0eba1cc40a486cb205e3c4481394c108b654941a481e91a82351c0bc817b04f238c630486e301ea03cca54439f818e06dc003808100ba1a0433a846708c211ac80c90231fae403c1d082a9017a1c7c40d879902a24f841f38f81027b133c09e41518b4616a431a864d2049) (q (ReplayFast.packedGroup 6 0xbcc9cb800316d60524040805d02ce4bfc1c082411a96117c2328feb20320a9c13a424187b619d433f854509fe09021c0c0bb000e0e2c183800316d60524040805d1f023ddca4682a71efe09d605e83fd0e321c72120c08101e213647388e770c564f420b3c3db01021b6433a867f08da11841bf858509fe3fac7c0816901e21364738827527a102ee001800716d60524040805d01760e04a6580bd0e3a20ac3d084d30482020402e800716d6000c05d8381299602f4034814902ce10261a48d47124a1b9406480eb204d0e0602e86390c7a225ca7685a31ffa34ac15293f48177000c0038b6b0102017405d837f299602f41c08ffd08be40021c0c71d10561e84001837f000e2dac0a4808108120e0422f8465280e0ff480c437f88da118481140bb8006001c5b581490102017405d94cb017a1c7441587a106fe134e7f18ffd200a52341fe8ffa86ff020402e80bd0e3a20ac3ae87310186000c003806902921b2c0b383491a82351c79d817b02f21b94371900b001a03d40798f11204e103c13c952506ce182497741678e42200c3ea8003000e2dac0a486cb29823fac78286e528ba52346a38eb309ae134c7f4834706820e9205dc0810d96119c23090191ffa3c341bf8fea8007001c03481490102000c05d81b7036a4bf49cb80e703da3de4064856309e6021c04689251ff23d347fd81670e25135612a8890817702ec26d80068177000c00380690292020402e80bb29b202f438d88290f561354386879f200a40047fc93391e8e20bc7fd479f96d601a40a487390ac6157c81581f70f3e0d246a089250c0e3d1c806479f9fce13cc27394ba8e73404c7f7902f26720d24a44901c8e1b1724a80901289ab020402e8003000e02eca6c80bd0e3a20ac3d0871b10521eac5b581490d961ce43868f071fc640147fc933909aa3fea39cc003000e2dac03481490b924e947fc8fe70ad20d247d7892528a502ee001800716d60524040805d01761ce4a6580bd0e3a20ac3d082411fc6401480083fd0abe07dc7fd42418e3e206c3cc871d10561e84398800716d60524040805d0702158c2af84cf03ee0f7c120800f29d50e060a48081205e3fbc1c083fd20391ce60038b6b081a1ce4800440d80ba158c2af84cf0aca103239cc14927623fba05dc003000e2dac03481490102017405d94cb017a1c7441587a10e1a3f8c80283fd1ff60234a64470d8006001c5b580690292059438680e7019224944ec86e51b5d1c3639088030faa15140038b6b02923e1c3728d470aa60d242b48faa8177000c238800716d601a40a4808100ba1b6436b86390c7e02ec3868fad01ce0324043808d1e9a10fc7fd872f883a265a386c54502be13f205dc007000618f42d186390c7e2dac03481490102017438680e70192023449289d901760ddc05e470d8a8a11c40a4808100ba1b642c2870d27623eaa386c56927162714a574003800e000c26dd39707160c1ca6343fd874252d20b4cd471a7a152c69b4003800605a40db81ed08d23fe20b4c003000e2dac0b494cb0292020402e86cb017a1c7441587a107fa3c1c7f18ff9200a4ce42348ffb2002135630390071a82521c75943fd800e2dac0b494cb0102017405e872110061f5438e882b0e62000c061847102921b5ca3d83fd085a0d246a08d470c0e187c3138d431a7e19642e0901308ca4032216cfef08d23f9a1fecb6b00d2020436586e528ba351c7598553099e0d241a085650ad2513478284d51f563ddc09c81dd01da50ca001c169000e2dac0a48081000606dc97e81ed1fc640142328ffb0c0e35040b38713155a3d340cd81591ec5000e0038b6b02d2532c0a4808100ba02f41fe871d10561e840019001200a11947fd83a1200d000e0038b6b02d2532c040805d017a1c8440187890e3e206c3cc871d10561d74398871b10521c241fe80c300d20524204834902f6003c001800d2a2201c413c85a3048a0a24a5e440996d63fbc23282418e42200c3c4871f10361e6438d88290f562daca6082411fd10ff60b480c5000e01a40a4808100ba02f438d871f1052206c384879907fa4014204842d0b461694801825f047a07bc7e0803904a201c2216c05d017a1c7c40d879900d2136ca88825107360e747e08ff703de015c0ac803301ee3d8a204c54507b619d433f84ff1ef2136473883e50c4e39da1fec08100ba02f423883db0a8a11bc061814927621c8440187d508e2001c0a494c128ba134ca774169800e2dac0a4808100ba1b2c236846708d607b40b48ff91e123f9c809900d06ff0d241528d411a8e02f430486e30e3a20ac398875d02f205ec00680f501e652a413c41ed836e06e4800416988da001c5b5808100ba07b405e8169010201740f680bd08ce11b40038b6b00d205240af823106fe0a947fd83a107fa18d431f864d2006095421688290f2a1cbc3cf83df0812133c26c82751ef205ec0768138885b017438487ab00e211fc0ac80370aca3d8c7a6819b26610ff61d082a50292020402e85a30b764f9c80187950f2e0954414882b0e121cc43d080710812000c13a817a86ff001c5b5808100ba07b405e814908da057c1188467018611c47f1950d07420dfc31a863f0c9a3fc412a83fd0aca10b438488290f2a0f7c2a58b67057a0782216c05d00e2056401b93311ec2066c7a543fd8102017423f87af0f62) (ReplayFast.packedGroup 6 0x3e3c2d7817d28da11947d0816b202105f6001805d272a0a5c7c68f3f04921bc20b5c0031f4a3e3c2d783db0cea19f42eb82ad01aa11c4222805d029211bc7d086e5140a054605e871b0e3e20a440d87ab0f321bda05dc3a926de000c36c80bb06f202ec0a8936f00060ddc0b5817d289210240358f47283505f631c800300d21724a9793431f32039c15f82b902f9102605d86390c9a18f42d1815126de2d7c001805d0d0219d4a24806b1e8e05cc9a181490c520c549c88f8f1f460aa4127949c82d718e49b78b5f07b61124a24840d02d50dde36c86d70112021c0468f3f087e1cbc7cd416b800605245b580690c7e2d7c02e952f2686039c15f82b902fa3e84a568f8a817705449b78b5f000619d433f80c5088a119c236846b0292102405d8f9d06fe40649c88181010a3e0427f80ed09b239dc69b837702d51026001846b018a2bea05dc00308da05242358467088a03140a8936f16be19d433f80bb08123e6c80e8083054a4e440c08f7f09fe03b426c8e771a6e05ae1ba93d0817705ac5b5800308da052422280c7018a4dbc5af80bb2722060401680f904a6168c05a82a50f3f1e7c7bb42538d0219d41878242817702140b58b6b000611b40a48445018603149b78b5f00ba3e4c15280bb016a02f420c841b083a168c38d8f971e7e18d441480510156193438482b3056e3e8c6108c0f04a601c20b5c00308da05242338445018a4dbc5af816b1faa10247cd901d0552020c44b416b800611b40a48445018a24f49c88181005a0a1c0b582a517db0aa47e6416b874202149b78b5f00ba02d405e85a30e3e18d440d864d0f3205ac1ef493d800611b40a4844526de2d7c7c782a9016a168c2d48635105f19347d1415182a20ea6001948082a34dbc5af80030db224f40a883799f3a07de04493b70302008407c882f019105469b78b5f127a000c36c81f702a217247cc8089276e0604a9780f9105d05469b78b5f127a18e4326863d0b460544152826d0006200402e86d90dae512499c83a90112021c7c78f9b1f4610fc22383ff049e24844d3837929390ea69b78b5f127a512499c806b03ee18e431e85a302a20a94041800300ba406c0a4941b017a1c6c41487ab17da0ea47ea4bed8c7e4dbc5af800310020ffc23d41f7a6de2d7c49e86390c7e18f42d18151054a020c001805d089210340a480bd03ee1c6c38f882910361eac3cc951b08f63e8480e84190112104a5afc00301a6033406a8fb31ea64f1c7ce493d800611b40a4846b08ce11140628151054a4dbc5af893d1f3a4e440c08f8101f2050c7b44b5f80062bee7cc939103023df407c89c982863d9249ec00303ee3e6c9c881811efe03e4499c1431ecd225e9c881811efe03b43e8c2fd294905469b7815116d61f42417c0dd01ce06aa3e8c0031f264e447bb8089030203e43cfc1431ec1135e9de870882a31e7c0018151289218f431c806b07b6168c0b9944d1fd63e4c7e68085088e02241548f4702920ea20a8c79f00060314233846d08d6135c386840902920aa40a8479f819a0354a824151810a1114001805d017a1c7c40d879903ee3e741bf815127224f847c0470d80063e649ef8fe689af000c7c793df1f9910260018f9b27be3fa20fbc00310020ffc05d4149837606fc7c293911f4102ee042805d016a02f42d1871b0c6a20a431f8d38816b017404293fb27cd000e05d800301aa033406980b7016a032c0a48081272e52cc1c58fb31f623d140438297276a03247d5845d08c23ebc97f83fd0f46206c3a9893d1f520c1ca5540bb8176102438690050292000c06680d503ee3d349d084d71ff51c4e7e790050cfa19d42eb8ff909ab16bc75340bb817610260a48003019a035438681f701a619f433a94fb2a462e7c204806916d63fbca4684d50dca11740b3806f16ce097c7f885cd0b4a523a204c003019a3d2406980d52a461c34a7d81490e261d24a33806b08124e123a4c67d0cea0f6c2d785d713923ab437293848e27052400180cd01aa1c340fb867d0cea11742eb8fc30b5e37da0fbcffd204e54141a483811a82408c303901908ca07da386d36f000603540668ffd01765412315cffd0d0219d47eb830d05ea326a314cf83195513cea208fde89b70d2417e8c9a89af181c6fc44098292526205dc34901750e8e37285af1d5902ee0a48d10800f3ad475786271d51000e0a4800700d22dac001844501760e8ca6a94fd26a21024802845303ee03ac06489d90c52273a204d35102921ce41a48749124a3d1a1d1c0bb088a0f6c227845503ee523444b93fc83ef408c1d1901881771114224844d088e506c9c4855f0b9207dc8064003800e000c05d81b725fa4e5c49981ec8177000c0038b6b00d205240b286d9017610249cb838b060e135ca7e92ff2946349c075948d0192021c4e781a70c0e21847d881871ea1135e693845d289d102605d8003000e2dac034814902ce53f426b879f0812135226bcffd200a03aca468afa89ab3fd47f18feb0dca03ac55741679e02059c120827509a60e0439c44d39ffa11747fc438186921b946a3427582ce409c22e901684833fac22e8fe682cf1184235900e8177000c003814901020f6c05d836907160bcc183816704ea4bfc1c080f10482352c2b18f71099e0a9c9e84275870e18e444b864d1a760af426a902482cf02ec003838b060e))))) (q (q (q (ReplayFast.packedGroup 6 0x1cc47d58ff508a6000c79080e31f9a3f8c7f786e50a5a154ca4d856902ee1d2400794e4827f3eac7f48ff508a63f34030824f0cfa19d409f80bd01ae3fac120845f08ba0ae47f785d7291d04fe7fa84531f9a018438f881b0f3204fc21683a105720f8209fc72110061f5438e882b0e62114c7f186e50a5a04fc2ab427580063c84071806704ea032400b807484eb3fa49b78feb088e3f340308f931fc6000c790824f27821a0433e8675018a11b42358fef0a5a09d405e80d11e9601149bd8269061a174c31482bd0c6909d67f48fe707423e4c7f7852d088e000c79080e327821c7438f882b10361e843a984050832106c20e8fe51e96012c055937b055e0ac4a30424f849e0a941518fce849f2fb47f1414388d64fbc236844526de4f0405e81430732093c13a8cdf1f2909d6222846b27de02f438f881b0ea611b40018275048a0ac47918fcf1ff209a49f485a920050ac617986291a2614b417a8fda84eb111423593ef017a1c74415875d0e621c6c41487ab08da030c9b782cb058618fc144824906923ff47d6938b2001093e222846b27de02f438f881b0ea6030c062824f1f1e3e643be81e9046609142d4882f0595093e222846b27de02f438f881b0ea61c74415875d0e6211b43408675061a093c12293931f9e3f547ed852d0c51093e23593ef08da030c16582c30c9a0a2412483491f9e3fe480181e90b5208ca124c27903ef00340f4817b1faa14b47ed4173905a18d20a1c72110061f5438e882b0e6211147f18fe91f263fac7f78fab0a5a15a42a8813f899e04fa01cc46d2891000e0a1814f00720e2c183800302b224d20a8d3912765050e01c80030d0219d49cb838b06224e44a3b40bb888a113c2e48ff8816b0de47c4409b8a524bba01cc003290202ec36c86d7007202d45b581510286026c238808d0826105ca8f952e816b00e400180b502e6023499c84171f3200bc0c04173816a02eca49803902a2000c400805d1f323e947c78f9b013601ac042845301164e5414b828302e63d1c7c68f3f019205247d081e50492033415886e5044618745c040b58176524c01c800300ba02d42b184cf03ee0fec0468413082e1064018802f07360eb49bb8f971f4a3e3ca14803b08ae0f9c3ca87970f3620a441587d70f261bcc3ab83c9078e0a1c00188010b1a3bf402e86cb27823e4c0f493e92896004c127824905fe0bec24f93aa83ef00e405a8563099e157c1ed80bb292619d433f81f7272213ec2ba863083ef0f6c9fe800300ba3e947c78f9b013616bc1d0939507ce3e343cd81e504921f5c3ab822e816b19d405d867d07b6175ca498039000601740a480b507f6023420b802f07364ddc7d28fa12852115c37283e1140a1e6440d871f017a03345af93a11e7d02d605d8039016a054433a867d07b6175c0018f9d1f4a3e3c7d0809b01d61b942d7808b1406032205ac0bb00060524a49803902a203541ed93fd00063e947c78f9b0b5e02d20a8c6d903ed026e00194b88073000c400803901362dac0a882750482181c204900d08ba40620a8c0c701762dac0a19391018a060401682530d0219f433a83db0751050e00188011f3a3e94a46946c8137000c01c8143018a02ec04d816b2722060401680f9050e0544204d339291a403a0b5cf9d08ba3e620a1c0c50006200422f940708ca3e7480c81810c0e00b41438fea813719d405d867d07b6175c01c80030cfe026ca4690271f3a3f5c81185af27221b947c084ff09b23a1a04dc003029202eca4980c501364e440c0802d01f20a1c0a8409b888a031400188011f4a3e3c7cd946d010a4e5414b82871f1a3cfc0f180cd29e500e606380c50176000c04d840d029210245b5941900724e440c0802d01f2094c0b585a316d65064001814901aa11c4222880100ba11bc2e084f3010602f439187d7100a050c30393d9203e1b94320862e89e71b5c23886591fea3fbc7f886e50c82388a204c003013610340a480bb29261022206c0c7018a000c40082731e8e119438686072019102606280392722060401680f9050e05440b5d33913923df20a8c00310021e7c0a1860702a100e606a8445018a000c400805d1f323e9499c946d1f364e5414b8283010a3e3479f8289017a00e420e94090131026e3408675017605ac9c8809b018e03140c0802d0cfa0f6c12983a98b9a097c0b7c30f0475026e0628181005a0a1c07c93910006200404d846502de06ec7c48f7f06f3181c7bb416fa832000c400816f057213cc2d781439f12050c7b6416f81aa111405a815192663dfa04dd3910d0219d418a83db0cfa175c0628181005a0a1ca0c80f901da00bc9db818301aa11c422280031002017433f814908de13fc20a841902de0544a7a8083017a1c6c41487110f5611ec23c85650ad205a4138809b06f218747dd93c71ead0de6756854b1cdd05be7c281431ed50546a0c80d50006200402e81510572020c05e871b0e3e20a440d87ab0f3211e46ac85471f1205bc7ef42b99fea16bc7e6415187b619d433e85d72832035402e82b90106054215ccff51f9a3ddc0bec6e505fa339a0b5c0d5088a000c400805d0d963bf47d282ad02d62dac9e08f9328da181423281491f4202f4372871b0e3e1c84414881b10061eac3cc87d51ab2347ca2e833f068a52420b5c0031f4a0ab41ed80d5088a200433e86750bae) (ReplayFast.packedGroup 6 0xe427f813d02d23fec7e78ff920023de426c852d05f233520b4c67f0cea00e427f944926de0d240b482b129be09047ea900d203a0bf426c8c988563326c69b813105ea3dd2120c6d90dae537c2968fdb05fa32841ff8c9701ea10fa0b4c67f0cea13fc22293ef0db216140b494df048203c47ea900d203a07dc3e84169993605a47ed82fd1f090906222852d29be3f6c7db837f01e20bf406b8c9d017a1c744158731038e05d209ec6810cea0c540018f1f1e2e3c8c97c84da81db4dbc3408675062a000c36c86d71e423f8c7f48fcd1eee019407182fd01da11ac0648087121a2414079c43f07fe2402076cf770cea19fc01c8fe709fe3fbc26c852d19a9003e00780f302ce03b409e41798ad23a5209ec13d01c6019c3408675061a04dc0bbc0270191059ea5b814681db030c079800f0db204f40b3817701da11a422e84ed0b02509a076c13d02ee030c033824f0d0219f433a85d70482109c2ac931503c2060c9ff838d26f20c3413482bd026e03b40bc8ffb1faa40846898349202a327a0bcc6750cfa175c0bc8fcf1ffa401480190150c0e1904772417986921cdc0bc86070df905e617a8fde82cf003c079813d088a093c9e0816727ba117c9f781791ff63f5480681f7204202f438f881b0ea6344ca2541798cea03cc33e93c1001e04f40b393dd0bae117c2a280c3049e05e47e78ff9200a16bc30387131aa605b4a008abc82f34fbc22280c302560d2417d82b11a82181c7dd80d7017a1c7441587310eba538c0bc42fbaa524bc2158c3490cea19f42eb93ef088a0ac430381eb1aa620ac38e80bd01ae3ea42d78fae8563111406180670d0219d47ef8fbb03d2035c05e871d10561cc43ae827905124e3c0ba80ed04eb0c3409b416784820f6c22e81671ff6407481083490dca544a0b3c6d90b0a1114127816720023f6c8178fb720461ce403080d719d207aa0b3c52d02ce09d47d690050ad2181c74a427586920e0469e85691f75090633e86750bae11bc238814304823fec80e902106921b94a8e42418482400481783490493181ca4f42418cea19f42eb852d02ce09043898607200909061a483811a7e3f7c2d49032828709a432b85fa827b000c33e86751e3e3c8c7978f390692181c6a092f927ba175c9cf8f2681e7003c03380030286039c079944901924f7400b8241027a3c62120c0e727c904f600192f907ba3c8a079c14301ce019c00186810cfa19d423580f31e320904186813700324de4134824881e711ac236814301ce003c033824f000619bc3408675027a03cc8008fdb1e6a0d24120838d061a04dc17a80ed01ee1cdc7b582ed0212301a09ed3ef01ce019c00186810cea3cbc7fd8fd5048204f41868d130f0e04dc40d80190ea64de412293928483500498f413d871a344ca3c40f3888a050c073800f049e4f0429680f310561e5c3e9813d02ee133c120855084930af42e9863482ef019c3ce413d8a5a11ac9f7844500ce000c34086751e463c9c1a483a11a8e05dc09e855082ef152c1ef40f38a5a11ac236844526de1e840bb80f31ffa3fe41d08405083a3d3407ac045262503ce222846d02ee1e843ae87310a5a039c9b786cb06924fdc31582491a8e35040bd8179080a0a24371860901ea03cc0c18367083a501477d92ee82ef1d74398852d00061b2c78f8f231df207a41a4827f0492351c0bd8e3102f1050e9b78067049e000c36c86d702ee051c7cd8f191f3a3e2c07180d70286512406493dd010e0ddc2c28fa1087e0ffc2b4899882ef4dbc007824f278205dca24863d27ba168c2dc82751fb640747db9023205a01840f48447049a035c1114275a6de1b649ee858507b6019c001827525f2533c29680e3069240647d8950b019109d69b786d927ba1614033800304ea0d247918ffd1f5a038c2b489c5019109d69b780670006249469e8169019213b40718f330ace3cc20bbd36f001e093c9e0844508da11ac0a181c903ee05dc7db80d706fd07de80c80d71f6105de1a493ef0db2161429681771a8e34f4415854b0f2e07344858fae83933ff406b8fac82ef1d74398852d0d960d246a381f704f234f413f817b02f21b8c30480f501e60d9c0e48eff25dd04fe0018f1b01ae3cc2007c067049e4f040018f211fd23e4c7e680e300c209d47fa8453001e04fc0bb80bd05624f7421385631fce3fac26783a1057203441f38f4b0f3601149bd87d7260a09143ab94371f7d0ac60018f211fea038c7c98fe91fc6019c7f786e50a5a2aba0bbcfe91fea114c7e680610e3e1c8440d88030f321f5415881771fdd0ac60018f211fd23fd42298f931fc61b94296855304831594a13413f80063c847f48ff508a63f340308fe300ce093c340867d0cea1b5c09f80bd048215149ee8427085a175c7f582b901a23d2c022937b04d20c3432c8ff105ea1904672424180063c840718fe900ce3fbc296824107b6059c06893a284833fd433e86751fce175c15c948e827f000c7908ff508a63f3403080e31fc6019c38f87211036200c3cc87d5027e10b41d082b907ce133c03a8019027104fe22986e50a5a155c267892c801f3fa413a8ff508a63f3403080031e42038c7c98067049e4f047d5813f001e02f40678f4b010e0322007cff508a63f34030871f10361e640078177a7ba158c7f384cf07420ae41f3400f8e42200c3ea871d1056)) (q (ReplayFast.packedGroup 6 0xa1c011801b00061b5c05a8f23200a038c06480ed07b63d1c0a18275027a533c26986592006190400340ed801e09b405a8b9f272a3f0401f8fcf00c202449cc90051ff60204a49808b050e078c7fc83a10b5e03cc7bc80f1036a004c379882b0e3a1e5c05e93e101a2033c3129000816b0204048800f01160a1c011801b05060a2414b939504da1a0433a86d7036e04cc1ed8f47028603b40798315027a09d432c80b5203e3f54810901927b219042d386e51dd902d636b86590db210fc0a4817d04f202d417e80071fae19047ee427982e250c4313861d19dd05f67ef82fd02f909d607180230036090209ec0e30cfa19d409e417da04e53eca6e841d199103b600180ed1e5d050e075940e81db000c79c84531e3e018407641338122524c007808b050e008c14b86d90d0219f433a86d727fa175c079831502661514139843f02863c2c7ea8f7f204250b480c8f5105fa33646718c9f199603441a0837d09424bca0a1c6d70db20a5c21f808b05060a2414386750cfa175c9f781e304da050c0be82b90dae1b6421f82fd1f023cf47be841d1a4a16bc1ba8e3882fb0a5c136817104ea3d240be8fd682e305c466c42758b5e403c7a7817d883a33343138cd082e3338c1ff8cca828702047c4902729f651bc80b80f102e104ce340867501e60c54048867d0bae04cc7ea8f7f204250b40be901c8267003c045828700464e5414b82830512024404081b70266038c33a867d0bae0324237814301e61a0418a801b04f202d413a42798cea19f42eb82791fbe3f447ed8fdd0a5a169466c42798cfe19d427f827919b2335480a94f7202d09e6365852d0a5e40bc787901519c6327c6738603068e0d0437092ee82674ff49f780031e5e03b4099827381d6117c06440f3801e022c0798286826719d433e85d700063c7c79c8f2725f20e8c79a4091801e022c14382970db21a0433a86d70cfe4dbc21f900908da11ac0488fa11f323e547cd8f8f1f3a3cfc079841d062a3dbc27f82fd09b2331a048c00f201211ac23686d70db20a5c9b7843f01160a1c13686750cfe02447fd8ffd173e40047fc80f3083a14b47bc84ff09b238aa048c08101224dbc007808b05060a241438297272a09b49f780390c9604cc07982731faa3dfc80690191ea2407415482fd01e2136406893d084e700e433a8681062a512406193ef01020a5c9b7808b050e078c011801b05060a249ca814901e209cc2968275a79a18a2139d02320263f247aa8171874200fc20e80d10132004ca6b871482931b5c36c843f29be3e0479e841d1a4238bc1ba8cc88267000c0768f2e81e700b401186810cea09d2076c0031e3e3cc478e8f13055200fc20e80d1013733b404c400f8cfa19d4007809102ce06dc0da81ed1ff63f3c7f190051ef24f7430385d71ff21c4c2d781711aa5024604d8f95037605240488f6e813706dc0da81ed1ef202469ee8038801f093c9e080030d0219d400783150136059c07680f301223c8c7fd8fcf200a3de4071860705f204ca124c0031e460f6c03594cf00ee011c02293ff28aa2ab2099c0f100c2000c79183db00d6328466d816d299e298c234856327fe133c099872b10061d549c98169848a01da048c6810cea0c54127834901223f547bf902100c207a407882fd194e32843728627203a08cc23485630eae133c3eb872d026502463408675062a093c1ed834902d2038c04882f5057102d629694df05fa3f6a048c34911ee23e464d8ca1080214b405a8607080603c47ef902f04e607a42b184cf06fa04cc39587291006206c37c87610e66004c13c8175006a02441448183014e3d5a079c0ed01361a0433a800f062a19f42eb80f31ff63f3c7fc90051ef216bc303943881e719d404d867d0bae03b40b38681001e0c541a480f31faa3dfc810942d05fa327a079c0ed0136059c1a486810cea003c18a80f302d20ac422f82488563038c03286750cfe157c2b184fb0aea01d4023804527fe0e64a2a8a7714be0dbc5324249869205a4158824919350ac633a867d0bae0ac415cc2f71ee90ac617e8f7d1f1202d49cf42498186031c33a867d0bae1b6436b8ca1193e181c1ff8fdf202e325c2d4843f20660114120c26900ed05a60018f1f1e2e54c479c40f386921a0433a83150cfe13fc158852d049240ba076c09b02ce1a0433a800f062a093c0018f211fc63fa47e68f771fea0194071806101e20bf422980ed07b603cc2348563099e0df4099872b10061d540b484271f56033c7a5804500ee4c141228fbf03ca08b20b4c0031e4201947f580d11e96021c7a3413d80ee09a42e740f39fde53343728cdc81db3fd4782867d0cea1b2c7f385d70572327c66c8ce719c60d1c1a0852f0dc20e9204dc6810cea003c18a80030db21b5c9b780ed028e3e547cd8f191f1e3e4c7b78f9d00ca038c17e809b08d6032404380f306ed026e7c78f6f05fa051c3048efd0cea1b2c33f80391f3213fc7d084d919ae326466a86e3067e0d1404d40eda6de1a0433a800f062a1b6436b80ed02d201ac1ed846b027a3d1c2af8563010e139c21f8587038209047fd86251aaa3d32120c34911f2249449b892107fe344a09ed36f0d0219d418a86d90dae04f407180c9010e10fc1208ffb299e3ff43978f4c84830d2447c8925126e2484a6f83ff05fa3f520b4c6810cea0c5412793c10cfe) (q (ReplayFast.packedGroup 6 0x3c61a480031e5e000ca7c8f3880ef0034073800f16d601a40018f2104ba4ee40078b6b1e96000c7908fe9001a1b6433786810dae03c47df82eb00ee011c9ff804b1ec23f94220818b05ca107c5274091801a039c007806900060244797825d01774ee40a44091801e003404880bb0292011403b414984ba05240738b6b00d21b5c07882a1058e01dc00d8017047a322406440f184ba01a49eb40bb8692052407380030cde1a0433a80f1010e057c12b86c305d605c405d8cfb1a8a0cb460d41718d0219bc12b82eb00063c7404380e7055e54bc9d7846d1e2a4be41728c1a82bf0d2404381490006039c33786750d8654bc23692f916060cec6a241498b763b62078c00326de3cc407386d90dae3c4c21f841d1242348405dd2f908da54ba048d36f001e00345b5806900061b6436b8f211fd60974048801b008e012402293ff009608f47b08fbf087e3d2c7f285bb083a062c7f88599152d02460018b6b1e4201de12e80e727a501ce0f7821c801b003c03480030cfa19d4039800d01223c8c12e807701223fec0078b6b1fc60034802860700063c8c071825d1f5a01a49dc80f081230034039800f00d2000c33e867501223cbc12e814900ef01dc05d86570b9a08f400d8576829301cc048817100063cbc071800f04ba00348108b6b1fd206dca6593c10dae02ec80c81f70cb2113405e814902bd05c602f80632a31057e071825d0e3a1c8441588030eba1e2466981711dd105265b58fe900063cbc03481e303ce08f47e28049029102460068073001e2dac9e080690cfa19d4048825d01c6057c124817b00ee02ec32b824082f70d2405b80e304ba2daca658069017618fc13a86071a8207ac41587ff0c5a168c0bd4275a74e3eea124c0e304ba2dac0348fab019e4ee47a5415f801e2dac9e08073001a024412e806902be01dc071825d0492195c05d407781c601dc00b8f46849301a433e8675048317340bdc0ed0479057e0078b6b278201cc006809101c606dca6580690dae057c1a480bb0cb205ec12484690482170400e83f284934ff405e80631262181c80b417b8692038c12e80690e3a1c8441588030eba1e240b882c3051209f466981e303ce08f40a480490c0e3f2a0b8c34901c609740db8069071a0adca3c94bd05e6052400d823a82bf09745b594cb00d21b5c7fa8feb08a6057c7f380bb0cb209d42e0823c82bf018c1d080bd0e361c7c414881b0f561e6405d863f2a0502ee071825d07320b2a048c1b716d6532c03480031e723c842298607069224dc6a0893103d620ac38e80bd04e604fa006c073001e01a4001936f08da09e431c863d0c7e168c0068f231ff602ec7fe81c91ff20974071806307420f843ca88290f56024423d400d801e01cc236863d0b4618e431f827926de2dac9e081b7001a3fa480c81f7201a0a940318449017a1c6c38f882910361eac3cc847f28ea0f92006c1b7001e01cc236863d0b4618e431f827926de2dac9e080b504ba038c0af839905860a2412482a506920a0c00681711f663ebc06883a11e8a0f8460087971f4e20ac0f3875d19a505c69b780e304ba01a49dc8170801b0d24152828902be06dc31f80bd0e361c74414882b0f561cc43ae827d19a6003400281e702f60ffc04d847b1f8e0a647a9428388da211ca97424982be2dac0348fab1fd63f9c06b806307420f843ca88290f5611ec20d937f1fc907b60b88fb301a23d120b8c0d7019e3d4a0afc44f088e403a05ac0031e4204fc7988f27054a111c03183a127e901ce0078b6b278201a400181ed00e63c8c7fd8fe31f5a400412e80e308a214b405a90052996181c4e682491ff20ff43d0882b0e3a02f406793b91e9902d6800845100063c8c071825d1f5a2dac034936f04f23ff40e48ff902be018c1d080bd0e3a20ac3d084050123106c05a4073801e2dac0488fb1203a3fa41a4807320421b941cc83911a1101ce0018f2f01c6097480e8fb100d21b649b78585203215a40398047008a4ffca2a8a6c8123003c5b5809107320a0c7db8fef06920e440b842838a5a0a0c1a4838102e20e447dd42839fea3eac37283911b3508c6a28827e812307b40078b6b278219bc33a936f0122038c13c8283056208c412e839905860b2c144863f0c9a1b0c17d82b901ae3eac7db83490a5a351467d833716050bee7d990231fd614b41a4839119f50ae605e871f10361e6438e882b0eba1cc438d88290f5619bc33a86c305723edc7f7902d20260d249fb83911a0e0f842f28afc857314b415c938b1f550ae61a48cd3001a05ea118c2a504623fbc7f5852d02bd0ac6222844f29a10a0e36c858500c63f9c809900f1f5e0d242b4892684f311ac2e4409180063c841a4809082fb1874756417199f6340c296816b8c0e40ba0a4c5f100ed04f6022932082671c8405e40f381b2505a078cffd1ff61b6436b8f4d087e069c20e8187153503b600d8076816b4dfc7fb40918db2161400192f91e6a3cc478d85691a79003e00186d90dae003c0458297050e006c0118091016a3e547cd8f191f1e3e9479f80e3019203b41ed8f47028609d409e816b1f4210fc7d1841d0dca169c71c40ed801e022c1438023000602d478c80e3019202447d28f8f1f363e5414b86d90d0219f433a86d70bae3e642d780f3062a3dbc17e817119ce10fc372845f1f4102d6048800f0116) (ReplayFast.packedGroup 6 0x1f7c3d443f18fbe1d021f3c8110ff10f7640887a6879320443f34347907a0d1a1d4c83d0fe50e9641e87ec87471e34403439f8f1a1ec21c0c8030fa90dfe401877a86fb20ac3a5437990721b521bbc8370da90dce41a86d4868f205433640138dea004a1a2c6ef00250d061a481b7054a0dea19fc061073d036606c804527850cb6366948a862b15049ab41fb8d6207ea17fc693262d0bee03592f6815f021c05740ab810e02aa177c69705dd08ee034823a85e3023420842ed811a1052121c069048508fe034823e847b01a411e428581160a12175c695098d0ae603583f280f7019403d40a9810e02a2053c087014d02b604380ac8277019c09d413980ce04e2158c69509990a5e34a84c8852b1a5426242878d2a132a141c69705d909f634b82f084f31a4c36142758d261b1a0bfc08902fd09b603583f484bb01ac1fb425380d60fc2003c3fb000d093e045828684930ecc994424180964c4a111c0031e7107de0018f3483db000c79941eb80063cc20f1c0031e5d07260018f268303000c792417d80063c820bdc0031e3d05e60018f1c82eb000c78d417180063c5a0b7c0031e2905ae0018f1282d3000c78c416780063c8a0afc0031e6d05460ae9220829320443b4414782ba477a0a1c1e900c2020c038870910521d3c3ad939306e609fa09bc067026d03ce0798187030a43da079d11903164552078c2f50071024604181b7069202440ba40ed80924c4a05ec57503b902d603583f8812309fc474873480ef1f5c3c54039855201840db947927261d4c40d8786801f0bd417b919a800f0034340867502a200341c5800d276a0e1c00780e3000e022c9d48287055e03b2003c00f001a19d43408311070e4ed49cb86d90cfa02440d38077028e02d49ee80390bae4bfc00382bd0179001e00386fd02da2b149d68ac0817b038c03d40b5828e0e1c05a867d0cea091415e826304d205cc2e792ff017a14b4003ceb3000e188475340bd9fb63fbc7aa8fc9205a0a8c14685a7282502d69cb86d9034e038c9da866f0d024f54176945514b20cbc5174091801a19d43408311276a03cc00680e3008a4f341c34077801a19d43408311276a4e5c36c867d0dae069c03b93dd0072175c97f81670c0e3f347d58f4b1fce061c2d7886d155609cc1ff843f153101de36c800d272e069c00780e3070e4ed436b80771f163e847c981671e7e4dbc21f8f9d0b0a15a420e8d23152a09c4a2a8be1055e4f5203bc6d9001a4e5c0d3800f01c60e1c9da8077018a02447db8fab0a5a181c430829528aa18e415e93d481231b640d380e3012214b44308925030e51547a593d504e20abc45a4091818a3fbc05a80f11ea901de00693970b5a003c07193b5010a032422280771f523edc7d58f4500c20a8c2968607052a4dbc23581ed1f663ebc05e841d07421c94202878d0f4901de006800f0cea0e1c9da82f30cfa01dc04882bd04d205cc2e792ff000e187c0be4091801a4ed400780e30db24e5c0d386d701224f54a2a8a6b04e228fc05d82a081233f347a58187145209341238ff126063efa03bc0e3019211149cb85ad070e021429683ff1fb63fbc05a8f5500c20a8c9b78187019e502c512803502d1003e0068387276a4e5c00186d91e323c6c78f800f01164e5414b93a91e3a069c7898091055e0adc15a8247030e032451a8a2914624be430f846d1e71003e0018f1f00c23c6400693971e3606b41c393b505e6021479082a300ee024404380dd001e032497f8445028609cc7a3813f1e4e02f49e7944a8287003497f80031e3e4e5c33e867525f205240a18f270bae13520a4c0031e6a3c6c36c8f310b0a05e2048c00d272e000c78d8f190db21b5c0d38f130122061c97c886f04e63cc421f841d153501de0018f211e323c6c0d686d900ee181c04380c51e72069c78980f18c72061c15b93bb109d02460018f1b028e1b640d38f13030e2ab203bc0031e3e3c841518607001e3ce203ac0130df61d5a006c00d27220594001807501e209143b6825d1e463c5c03b93b7032a0242078c07500d200349c880890d0219d40c0802d02dd01de03a8b6b001a000c7978f2100ee181c79c40b582d63fba03bc0031e3606c40428b6b00d24e44044827926de02d42d18253005a060203ac00d00ee4e440448181276e065407880190042039c03a40f180063c5c048c1451e2901de0069391012205943408675062a1f2400180770f8e3c8c7fd8fcf1f5a06bc04280f1048a098c1348fc120060be40f2814904da2e845cf82b3019e05cca4990052732169c1114149810a3f3c1278fe32726181c3ab90050fae4dbc3918ffd0392520a078c00302923c8a03bc00d27221a0433a831500ee038c0789310829301e4078c04701121b645be40bb80924c12048c05f00c23dd203bc1650f924e4404480031e3e3cbc78d8f17055206c417e800f1e72181c9ef8f20801f0214030800326de3cc409f8447017a1c7c40d8753001e08cc0f181e9050e3c82007c0030b4618d431e864d08d63cdc2d48f26801b00347cd800f16d6059c13c8f990742113c7ca8f93054a000c78c93c100d20974071936f1f3a01dc05d8f8a80ef018c0d880d7017a1c6c38f882910361eac3cc83e10b4618d431e863f08da4e2c7d0400d801e003403b800302923c8a03bc00f001a024403b80f102930974073806900f5)))) (q (q (ReplayFast.packedGroup 6 0x1ce204ac1a1054607a40308083017a025483f908b035a0c4c09980eb02c2052c86d906f01ee36d409b813921ba0bcc27690d308aa33845fe9411273a09ec19f85b905120914870864f058d0d062a086dc826706b415181e900c2020c86c81610296436c83780f71b6a04dc09c90dd05e6133c225856919c22ff4204813328224e743a2838104fe0cfc2a8833502da0742189d08b02ae415a04ac0e30342181404a413d85461d2a04ac09523be055c8a740958176038c15193e301e603d404a915902ae486207ad0f702ae446205ec1a1054607a407380bd027a4f6c0f1907f1e5603d40ed81e10306066c82392fb012a195484c829b059104f607381e9027a41fc82b834103060c4c1cb81e10afe056c86d434181ce1cb4118413d854602ec1a0914f23c60e8c0c18095027a443a1d1c15b241215fc98a43418176039c2cf8341072e07842be93e303510d0609e83b6817b068415181e9017a4f6c83f80f5070e08c615181e921821d0c1a481b705ea0cd430640f5872e430406cc3490c5e0d0205ec0e7034207a4030819f01b241fc82b814502b641bc86d8067017a060c189839707461b8a05ec0e7017a076c86e83970372112c11890c081b3068415180bb01ea453c01ed1e305ca091c01e8241221e480406c826904fa166490640f581760684073859f01ea0edc1cb86e28123036413482450176068415181e90c6203bc048924f256e0b9412092a90b33166463d459f8176039c07a872d076f0a8c3a68749076e44c438f924e876f07a4123859e833f039c15190d9240e45a405d92570086091c337803d051244d41209459008a1b1c0cf80ab256210e41cb86130591068632590a90342183a1dac3b7076a1a220d0c64b21523f547e9876b01aa033493e912102b206823b5c64b2152058c93f814f233605648ae80f71b6a4a0409c84ed24f211548f581b9099e01743b5939724d91dae04182a5046253840088da907bd192e07186050c9508c604182a5069208c23b4c0e30c091b8629d84388c9745743258157243d192e05d924322ba47ac0f380e3290a4484325926d072e1b823afc24b0e9518c60f4863122c51d760938541034d1b9e02386e68eb7128c14a46e9853a1ba23acd119007a48623abc757019e035c89a4757a23203449174753848a091c12690991eb6437a3a7d155019e43da3a6c74b22c644c401e924e8e9707a43184313a1820c4c82b4749848e456239ac73528b11d0e0f490c10c630d2417a863104fd1c9616a93368de718148af462d89861b722cfd11d0c9645621d1c3971e56078c15180870e4a032484c8445048e1bcc0dc90dd263a11a487090d30b5e167ca0682890eb20b241d1863f0c591d0600b93108de70a8c0f4808300c24fe4a2286f28e7b19341634739871a0bd41bd473780ce032239ac2af01b11836306827e8e67195436e4341871a0d041798aef001d1cc632b84948e5f14fc36e4725872e03745fc804f05321c92396c39703b506868ae93af009a068414e86dc8e5718541504729824604a407d93368e4f038c9884721873a0f7a01ec03d0e411c9605582c9033e184c36e46c783ce0a94077804301221b1c337472380ce518a390c28d0cdd1c7e0c580948e3b0ec41ea471ba7b6457a38bc70706991c4e236863a8e230c241828688841f0f04107470da7e20f921bfc37f0ea9025614680948dfb14fc17544338ca21b720d0c0df034210cc05446fb8756139c12946f980620f4a37bc1f304391bd634986dc8d87511436146f3a79208b2378c4c107a91b860f086e103b51bbe041815922aa01840b1814f2462460c07b8137027236d417984ed24660cfc91586d583724e7436a46ed83e60882318c6310ebd1ba621a80aa8dcf032c98846e383c21b8629e81a88dab11545fe46cb805a04041418220812b00fc0f380950e2e09ea363c289030651621d8c3b1075e1a2214fc04f053e10dc05546c38372112c9fc466f83ce0b9413d820d08221d7a336d42309e5192e0c583128c8301249884631a88a0cfa317c27f28221e12315c1390d720c32314c15922c518960ac914e862703bc048430b861619ec1894611a7e20f82307c15d243d18363b08f5f06f5182ea218070813701fc04d46098d9a5092302c0472621180e03193ca81230a9404845c988964e2a2dcc063289516b62a1933a8b43014c999459f8546504a2cec6d328e5166e00192f88aef4e44a0045678d9a4ba22abc6cd26b101c602e80708aa71b3c30745378d9e184229ac6cf0c1914ce367860a8a631b4429a452f8da214c2294c68d0b3d08b6030822c813301fc04c427b810609ea1f1c06307c50f8603183e0812b01fc04a4407810a101a1efc06307bd0f9603183e484670184119422f80c208ba202c0850809025e03f809685cf1a4417344b78d1e12da25ac68f096912ce34784b284ff020c13f44f38d9a1b9a1a6c6d30699136e368853689ab1b4429943538da60d4a1a8c6d306a10d3e369834e89631a3c25844d38d9a1ba2266c6cd0dd9132e1af828e89931a342d044c78d1a166a262c68d0b39114e4118818885b208c3f8442790461f0a20bc8230fc91056418873c8027206c009441390361de2208c81b0e99103640d8726881320a4a50434590520d12201c7910ee910063c8876a87fb1e443a143f98fbe1f721fbc7df0f9d0fd63ef87ba87e7) (q (ReplayFast.packedGroup 6 0x21c013801701121d740d14795810e02248ed914b031a442a3c8c6d3011602241a98f910e0d1e3640783728f170dcc1e484c68f13081c3144787810e022c044910d23ba06348a6478587ce14d23bec77d12320db447d477d86d60dd44ad477b921a0dd4508477993b20dd448240ef889e03ba3bac1b90a691db6a1184d283ff1b4c1ac81fe8ed717ac2f3889a8ed30854150476182da51c23afc495087d1d6601381368e0b1c14259475788a62102118c23110651d5629584b08ea71a2c35f881f0ea31f8c380866309891d3e2a489248e9b095c039474b83de095c11e47178d9a189c380883f0e7507fe138871683fb07f40ff86888e931b143ec856c8e8707bc12d823c8e771a8c2694739805e1bbc95f81228e6b179c70a472d8bc2177470647239076207238fc58d0a511c6e20e841b21e91bae322870310490f9637584d481a7112406983e48e1b14b42024105820a4dda379d0770c0e41ba378c05700651bbe2c886b70d111b9e06186388dc7115c2d283e089cf139c234825c8dbf0fdc42287cd07ce187c299865f09e51b5614e86c781ba02aa361c399033a1b72337cc2706c62eda325c36917e909ce13985868c63140c9ad462f85ee467a314c58b0989189624d85030965183e2c58621098a16cc306c3a50fc116e624d85b88b8f126c281854b26aa12ca2e1c56d07f221122dcc503065a12cc3db88408b3f19ec14145998a721b72094c539052904960948019024915f630f84d2882b10543ec455581f205fa1a8c35506a10f6620b87f6879f0f3c00e83d88aa70dcc38186468a570fd41bb44d78d624d3a1eec3dd084511562a4856c881b080c13e43fd8f6a1f8c263866709610d461b68350876f1ae4187438189460a5a1bdc37307ce14da1a5c4a305d50cfe16a82ee86270ea43b243098d2e1b7213fc5010b0109ee30f85528483075c1cc42318f6e12ca107c3fd06f1075610a8724837b0efc26341bb82360a1a0dcc3a926d106de0ea80c8836b047417741a188020a420cfd43d0e7505469b586be817b021403f80bc827b0214041813c828f047413e40bd88ea108a007c0bd001e0be4936413d8b1a14da099cf731abe0eb49854111826606d40884133826645c40de91fc826706ec0db81bf22ed04460dc81b7236d03d6a15879681df0e8406cc3e101a7135c038407797fa01dc1bd40cb8a7a06aa05ec00f236102de30b8440816704140bf409581f206540bf40918436087416b828280df03440208421013100f617c91c8802700f49308013216e054400990b71fd2092c0b1814f02b24a848d3915f01ee04e46da84cf09da4a8c94d8455076e449c01b80cd00e21c249de83df07360e7494c804380aa1bc2009c0e3002648840ab86f28027010c94f801301a252148934043a7b6038c8af815b028a4a848d3857f2642521498a801900f6078409b813904d20af435c82790352123429f8526802702ec92581e500c247d494f82470e3602ec925808101de010c172824125325214893818b0842025c38a840d0822004c1078110807b068404a80cb016e00f403780d301aa0334048922f2232021c099814f230603dc3918737246e117409b813924560bcc26785af0e1a0cfa048c003012202cc88783b70c4902ce00180b3076e058c09e9137226215fc0cf40b3a72e18a42cc80bd287502460019135076e09ea01ec095019600f4048907f23be033c9f1910e812300f404a80b70166032c0d082a303d2024406c80f503c63cac7948f2d211608c406781cd02c2052c823875321b641bc043806701ee1c8c13981370272438486e82f3060a0c2426784e5067e1a243a887550b1250441c0827f0aa215541a583430a561b7a07ac6e70129036615183130176032c03d9311048a01143a780f5019e1d62048c03d012a02443b4908b01ae4362048c75701964f8c189403d807a02449ed907e8123036401ec1a10546024483f914f017600f2048c095019606840489397028d067e1cb81e0828f0a8c11880bb2642011403d82450e9902469cb80950342067c06882a3046202ec048911d048e1d32048c1a1046202ec0a3818304fa02420a3c735263d03660d0939727b608c204ac09501b2051c06c809503420a8c125815d0ddd050e2e185c70d1104ce0ac815d22a9036604a81a101ce03640ac914f0266481c0a181e10afe058c904414380060a8c0308083072e0edc8fd910f0496058c0a782f5006e48248b9833f01ee4e746da81392416050c2768bfd08aa480a099c159229e04cc2be838723f515f609980e70546018404181e10496058c17a833f24124e742ba920b089606fc5fe413380060a8c0308083072e0edc8fd910f0496058c0a782f5006e48248b9833f01ee4e746da920b0286112c5fe40d9812a068409980d9070e068404a813301b215f407381e10afe166609e81632565036615181e900c2020c1cb80d90496058c0a792b3236203dc57781391b6a0bcc27692b5067e1b54956457d83420254099939701ce166415180610106078409e92b10496058c0a792b3236215d42be8aee827b092c09e4599854607a4030808301b24ac41258163029e4acc8d880f715de36d42bec2f3256a1b0c19f43b781ce4ebc0cd804d053a0a640548729074714fc9ba4133a72e04ca13dc15922d104ce151875f0c5102f60f482a3069209fc3b08f5f036e) (ReplayFast.packedGroup 6 0x125424785ad086521b628f86b104f222cc06380c110da12542fa88890496019c032907502964242459c06900ce0194856814f234122c68e5814f21c522be2d180c7018201ac03484950c764a1c96685af25b5217e034806710bd2206359827890fb220418c832310f92206440832f1195226e2a18122912f01a403382d50621225622987da90db019c032886d20e2052c846486d82ba053c8c248638656235242fd28705f2472a301c26900f508be301822e90bb13b409c4847855608ba305c4790c161eba41ed32f057120ee06181e090730eb4178483783f208ea41ac4a910630eec3444233854608ca417c33506562bca416c697261120ae0d39457019520a61b983e70a65208e4118109021a2a7a411ca55021631520bbc06702ee04e2403c69d0d7d200e25187ff8d721a223fcc58d098d1fce29e85848dbf152436f86670cc214cc9cd84f28f3b18d497f46df8a921b7c3ce47f18d361afa3efc1a7034a013405547c78d7213d23cec5490a5d1dee2c687e1075214ca317c79d001e1d6406287df0ef6220c44a87c7071618f444f862f06ea188417c91ba8f8f1f1c13c800f0f770adc2fd477b864623fa317c00f056e031431b879d0f761f1c3ef802904761d64015808b0d6202d41c587f10d821fcc3bd862f0c3a49a23f9d19524ea49ac937861d09a226ea317c08906ea0d2431789c122de13448f447f18116022493391f1069249ca3efc2b713151f5e2fd82788f8f003c15b85f9001e0adc3eb87bb005208ec00782b70eb21f1c19d8883112a031444c86370c3a475c17c928e8f93105c40647c7922a0c8c44e47bb801e0adc4c587bb1116178c4bf47bb801e0adc3e386af0fae1f243dd47c78bb2003c15b82790f8e1f5e50a8911064a226a3e3c7c70f93179c2f688928f8f176413c87bb913a17a44fb479d801e23e419182af11091e56366893e8ca30bdc920400f801e247a0a0c7b30f7e137a007c75911fe003c3d481410fca1fcc32888b30f3a4d3c3ca88c08f3b213c0468027002e022428d81231162126c08581310f3a44ec8a1852d11691e563ac80c50d5e22fc31e838b1192189c1ba91bb05f249d2328c7a910b21fcc3f28759018a0224328816d0716158c3fc879504e226ec2a78a108f2b022c04491e505ea47ca3bcc08d010e00ac00b87f08ca31de4328879184e2273a328c7f30eb2022c1c5925d05f246920a0c00f11fe1f7c4ea88c706b21ea443b82d102da1f1c507403d8d1e0b441ba81fe801f1f7c4c7897310461e4447f8803001e00f40a084d70a021b4c4b2896d093a19423c8c8ff1006003c01e81410da622cc4dc89a906b2143c328849d136d1946347808701124d841bb81c107ea068c249c1070965050604380890a8207ec0d4811d0632238201ec00f10061fcc47f8759028207ec01e885e828321643f988ff0eb202fc013801703ba048c328816d12d900f60628089136e156c3ff400f900623fc3ac8807001e00f44b687f3011a0224045801304f202fc01380170a5a124c0ee81230ca2213c0a0827d04ca0242328c089010e1f5c3ca82f90f9244ea249c0bf002e02240fd89b910be077498881c710020be48ed403d817e022c044803d092607ec45989b910be0774138816d038e4772249c7f3017e009c00b80890926213c0b681dd02464c4440082f90f29124e13880bf004e005c0ee81230f0e218c2a48878807b02fc0138017116a26dc0fd81dd02461eea007c7f311fe1d6406280bf011619442a1800f092620a401e88b5138a27444cb827108ea46a417c9262807b031405f8493011a1e4445c88c5115e11d41ff803d24f91e46168808d011609c43c891a705f249823c8c27106b214b43c84829818a02fc249808d011602244ee89cf0026282c4d0852d08ea45d417c91ec801f19442a185411006201c13c87f311fe17bc3ac808d0716003c414882b116a27643bc89ab13960d64347871690570ffc4cc8549134d20a64ee89cf0a922842328c803100e09e434987b1010e02240d486dd0ca61942411c3591155206e2c5868d25dd201e35889b7137215244e046518f621a4c36e80c5017e0234043934f0c32125432884c10875200e401880690332064881841b21fd206620e841f2381201e40388fe902b150c3284807899e1fcc3ac80c50716158440347f38052090c3f988118d5e09e2403c08b01121fe44028349026246aa402d1b705f249c2401c803138a152c4ec48038a8e153c4f34801a2d6057483047ff82da1fe68bb82f923dd1fce014823b0be6090a328c0c5017e0234043802b002e0f5421d84410ca212523f8c3d508751fb60ee83988fcf14ac3d347e58a32135a3efc32711fd1f0e29d87c28fbb4b9c26947d98786131a3ebd0fb05f2442a3eac20326591f4e1fa84b08fa3150c21f47c38c261f0a3b9c3c90ee51ea604380890f511f3e29c8515069505064288289002e00a4044822110d2082c8a491d9028245b23e6d151030e43c23e4c18d22d51f1e13887908f8702340438487087d1ef62c684c48f7721844e782710f0f022c3c387bb030e062c8a947bb8f0e021c04590f3030a445a3d8c08d071600323d4c53d03ae069a3d3c50f0f4b127425947a18f42042c08488dc8f432144086885c8f3f126c28384b28f3b1ab409885070216137c9a284b28f33163413883ff0a6d1e5e20187bc8ebb))) (q (ReplayFast.packedGroup 6 0x2f43b3869100fe020c36787fb10a604f41018379034214c209ec083010a492c03f91270d220c4c09e8419033202bc026886683330214041808123ea01fc893819910cf0b948af485391ae02f43488767027a4ea2426c4190156006c14247fb91ae0c4c20c86fb88ca3dca0dcc4690df504f6367861513e206e409e476786c614c645484238c2a262205ec0bd11ad0fde23a856a817b02f44c1429186ca0d8c426427b84160a4205ec3130db60204042807f11860d941ae827b0fee1fec41083f307ee02f42128423077e11c429888670786250c3b389e5135a214c14a849909b6270a429c501115a214c4ef47678db6264c2c2858103ae14043b3887510a7179c3f8453191860d7413d87fb07ee0204042854510a614c44a6427b810a020c13d48538a8a0c4c46183650102021403f87fb07ce0fcc1fb8843017a1094211853108e2214c30f899290a725c42a286db132613cc16986a713a622b49b2858703ae214a433c86712a2276c3f9c1d70fe5230e0428083118609ee09e827a91871b3c34881b8915b25c43b3c51b12ee0f0c4b143dd87ba0dca189c3130d22266c30b8613117627c44f583630d9e06e4042808304f709ec4fc431380fe020c3b3895d0626184c50488c30ffb04f4105836303421ff2189c95d00fe020c456820b06c6267c14883130279257630a861713451d9e3b388a90c2e25723b3c69100fe020c1058363052210044e0808300fe082c1b182910eca0ea409e8767082e13142ec85db0bce25f44088a0c8f3f04343cf49c18cc60de24ddc5f310211e262ef8788847f07bc11f42338d0a174a117c257270d0016002822e83d307a411949b987861c7a4dbc53905d526ae354869f0d4a3bba4d4c15b2095269e4cc8d631c312666310861f1c25178e2f185e10bda2cba2f1cb350bc6385a4c0c339066630a249ece0f0bda2cb249ac3c3164524ce72e83c31c6d24c62ed85e71c2d1cb6707872d1c111f263e48644845b0794154822c83e307c410e492d8b2600ca17dc3ab05f50386070807a923324644968a3704122902496c205040e295248cca1b145a082c50e45d58a7a1752338c6770ce219f4341825f03f307e411e490b80a2029a47bd05b029e4512474c5070a1222e62858e4e8097012c988460381c6180a423c5af108d22be29f8286896312742584895a6be15ba2bcc5790db9212615582a325391cc62a0834a8dff14fc251828688fb1bfc23e46ab8c4216c22eac6150db9174600381e289ef436420f9048891f1a0c33b84fa88e71a5c97a44058baa19dc2e843458a7e0d2a169c69b09e508ae30b80a50885070e01280150c260f4a096c3a10809036606c904f206a061c82640d981b240ec0c5907881b306340c290388023082c26440058022001406c405b80b6241c09681c28453019c03288e88387008400a812700ce01944b7896111aa2474347810d0da60d5c0e188b1119222e20e1c4f70a0204be0e09360825b019c27b806900b60c2c1b489070a2e259c46a891d13221a441ab86a50c11016e09684f700b6145c39888fd12ce04c411488fd018e0304033824b02b2057447b8319025e17d446a897b130e18dc4c0861d231a070c8a34229818201a4033815902ba0c6489f917d11aa070e08e81dc825b13dc02d851711fa259c09884f70a2e031c03380650ac241d202dc731115e016c096812f11fa22244bd85f500d6019c03282f920ea41b438985af20ed04be2f98888825b0c8c47e405b89ee147c24780d50e6222bc27b8501099e21244b788fd12c225d447b82450be617d44bd89870d5608ac114858b08e6242c347806b00ce016c01d83c100e204b438493bd08120d141ef81c305a6127c7bd88950ad904b6097812d1db9242e012801507aa053c0358067238646f447b85f30bea25ec38985af238922be247806900ce22bc2678919125a053c4859196925b23f401d80d500d601a4033814f064646640388449073a249e38493bd07bd2466034806500d6019c0108015214e419c22481450296414484281230336060c81f80d1121642941ce804108420f7c07a80969217009400a83d491ef23f41918888915f147c27b4731910201ac034806711fa22bc13c86af0e6225ec8d091c70b52474a457c13112ce217e358827889ef13dc034806711ee473494482f926ca23f227bc85f111223dc9a7806700d613dc06386af0d9217d431d8967115e261c4bd86211321241e359889690bf01ac034806711ee13dc483927b10be4682483c06700d613dc12584d112cd240648086b1120d240e35889029203241c4818900920f259c284896e920701ac03384a309f524064b0850f12dd1cc606386b10ac11346035806700ca439c83a84d121a9123e247806b00d2019c03288f709ee1cc48739075215a435417c84d126ca240a398c48f0e624d3a457c06b00ce4b8496784d123a9217e26889668e63123c47b80c701821abc35986c90e6222242fa8495115e217c4834731818e0304034824b0e624a1a47bc0c709ae1582436c15320c5123e436848e91d322c445c81571193052c82548b980ce22c403288b3a0c6051482748b182ba05640a7913c90db031c2af45ad897e1b72247c5ad00ca07dc34980c7018221b4247872f018e030424a8613091d21b60338065116116b603281f70d26019c28f86b104f221b445880c1018e) (q (ReplayFast.packedGroup 6 0xdcc2c687849a4f12d448187f89a4b35c41958c4093cf279c4194d2386ba0d7c5c34d2187620f4a68bcd71066a2cb2536c68d14d9274634689d089630f0c25889030991344e08385010965342627c84fb08d2157a677c5091ba533b62838de699d3030c2b04ce799b615aa672c4a90d11338e22d8f7299c30e443044cdfa696135266ec54b1159336e1fc881299b311d46ef405180a206a266bc61d1d89335630f86a709e5334e08687a698031b3c60044f5a67213d2668c50f1c0923a661f850f187122e64c08c49065635e23afc087011a02fc062875e8a6322e4298851311d2391245cc8b919a2381245cc8b91c7933462828de69997094c2024ca7994e110a664c1390615331e23a8c369823304418f8c3298e332ac638854718d532ae2a5854918c1329e20584949943052c26f4c9f8a26142c6314c9d81ba0b1a64dc0bf03c21d7264cc50b1bcd325e0448087035132260f081a698f70cac63d4ba1a6722e8263dc333063232ba610c6d10d9e3ac24d6c9ad0881245e18d891692270c644894c0f87fe0662604c5d91021301e23a8dfa88c3118424a446b8ba6173c235825289b7059426d4c018d9a1b4475942ff8be60bfa5fec20b06c64cb25fac1c713a52fb62a5937297c30eb4176494d894625323e5c4270f952ede70d85e71c152e8609b84fe973f184c37a49998a92266256ac20b04122b524a6c51712992df63b886698cd20b9a5b5c6b70b261a225afc04d15fb03740534afb8a9e152473f4af38d6a149211cc6830cf208e256cc36506c62902569d2ed0d7d2b161058ad2847308e42eb4ac18a9e39e255ec32718112abe1df8107050d2ab631389eb27361cea3e9c7d30fd12aae24e8a9f893639d254dc20b04122b3a54cc3c31b95165e2cb92ee952f0f0c61b4a9587860ff253bc10d096529b61b18a6c8327024c0c94a6d84162742535c367170d281629d8a04896f12dc3f44a6584122b62531c54b09e52966359830c947f144c7264a318d6e0c423aac68f0ea928963478a2506ed28be1b48608944b0fd43cf4a0d890e1612504c6b313e12816243858094074efc5cc447f809e02ba212c67b04f10fce1e1868f06ee20cc23f83f3082e109414689b890630ee441849f986e60f9c4f549f18bea09e24f5c58f0c4e14ca208c4110419279e20b89b8896f0fd425b49e5877616524efc5051bd514ae29584b693b7126c11849d98d6a17324e9c54b26c12746367858d283920a6367858d105127366ae8ac302da3ac24e5c6af0bad272635a85d6938b0d6c52649c382da2a2a4e0c5e7188d26b66af845b0885268e1958dac933f144c700499b805e357a4ccc54b1cd9264e2f38e1c931326246098355185106ee29f83cd03751fde3fb84170ff126261ae835719e5260e0eb83e092fb189c74e4977803a087a4b8d3770351258e254803292bb1a9c1b784d292a300bc00e812681d3125407481a6929b1ac427a4943848e16ca481c3f50fd1235e07484949187179c32248bb88ce18e245bc20f032522b6351862109e521d62a4936090a7214c73048678d5e1732429c6211cb1213630f86271c2920be13c86c90d62147a415c61f0c4e3b02401c61f0c4e396a3fec4ab0d111fee2a78e7a8f2b03dc18847799d92152475847678a9e20123a1c61d1cbd1cd61b68d4e8e1f1fc435f869f18d51c261fa88270fe11ba64cc8e1a8dc7094c2eb46df8a024d3a365c3e71086134a355c6210e750dee367837a8ce31b34380881f0fe1183e52d835b1845182e2868e0e8c0b207c35f45c98d1a11fa0e5c1cb031d14c628685031bdd11fe367858d06f5108e06a860a87c314f441543dd81ee1b2a189c5db0c1d0a4635186aa81a70354069422b81ca18120d0c35b26e1066630f86de832f14ec3bc4195867220ba0aac695100504f62ee8734817b150c11540b98bb618a2058c0df0dd102b60019326804b019c01280c71abe01a4a17800c810b16dc33840498a2e240a022c6d30f29002602b83d2800302f44c4804500020022005c0310509002603f8083010a449c30a88d700120a0488e40098c2a0662000c8d7017a04f421180450626106436d80b10016002400080b900fe020c02480ad032e055422d846708c644bc8928195223611fc82080710e124ef49e283e10dc6211c2d1912d0e86447a0cac07f010644a4040910d22560b948798195222e16142b488b70416276a0aac8d7062610647b940ad850a00c4176404991ae02f4211829111ae260c36783130d22021403f80ad009211c41ee404991ae011405e813d0846065c03f808322560c4c20c912903420074178815520820124023911b05ca43ca0d0c04500fe020c89488d7017a04f42118197010244348958313083206840aa904108fe446c17290f301f2048223fc26304350556058800102aa01c20d0c07f0106235c17880310442446c0ccc977041622a20cbc07f010609140d0821b2235055605880b900fe020c387839f08fe17242b29331222d02b605e8423275100162d78004808b235c05e813d0332011406f86db01b616144c18423010a01fc04193a925464a7c9108569116e1ff44ed404588460c4c20c80ab009a01140568081010a020c42691f5216e457c0cb81552441066646b80bd062610640cc80c31ee5066618984190846066405541a18412081445d4199803a0bb209ec98311ae) (ReplayFast.packedGroup 6 0x2a1a07fc0ff0271118e0239334816b118c1d980b494ff086c039862385aa014c141456b8ad636940e38a7e8ad7073c0e28ab488b31164226856a8a9b188c2a684f29f2703dc09d4f918a8e15b223dc44708f53e3e02b8220884b109499b4f8d8bb22202384c59107da174a282c49b0a0a1c242594f8b8d1a1d4c32f865d28393e2608e93669e23080c39247578eae4d4a3e5cf110f953d5e34b8f569ee318843e4862886ff0bd47b8837f06793e1e17a8f84844b0da4112830c9f0b1aaca1080b89f07187c34d839906d215f47c0c80f108513d699284f48f0b1a343c24f7f8da6071c1ad8894937b0174a2343a1889e0e841ef49b585660882397c6130e5d237e4da805a89a326d4268805b0a4913464da805b11be26d4063856112de019c2688509029e473246fc8df066626f24dfc2cf06ae0d3a4dac96f137e152c2a489b485ef0bdc17a91a09efb080c05c4f7b8d72225a7bcc6850cee0c427bbc6d326d91c1638286be9eeb1adc44b422d83fa093a03ac1e500ea08b20e5c36103950c4e351831284eb1ac413a4e15814a385239cc0f7027110f60188738887710f436d843a9ee30bd411646118b5e18444234f6f8d1a1c023a8c68d0ea13db615a80c89ed7042c11842758a3209d27b4c215266d13560b684d49ecf0b64141439586be0e527b2c6d306b61c0239fc49d021612cc39f81a0947f144451f47238e461fc27b1c24f05412b8e199833b15c5155e2a48556991302240438c889ec3021c04684409ebf04d427d8f5d9e7e13e2799c135062131ee73a8f3293b30fbc31989d89823256419588f0957b304463d8abc9e8b144c4b94f07a72e00324b4c50b12d13a6634d8f068197075c0654cf18d6e174a57dc2ed0ba1278e57d89e31d3133966788dbe986712a41de4c078d7233924d5c9ab180d065661981951e892bde19d832715ed3d6e34086dc9eab06ac0d381131ea93d5e16a86ee86a309c41a8428f84e20a3a556c3ff15591ff635a87fc9eab02240194c89817e32227a8c08d1ea1323624d8de48a6f309c6438c8d1732163c138853699973c3c6654f2d864e32a2161cf2d05853d4e06182c291ef23dc0ac814520e5322e64581a69ea30eb40194e71866639c27a7c36306ae2eaa7a6c35906ae2e627a5cd5f00193d261438f478d0e0a0a783c9ab1e0d3d16199833b15b93cfe23482b89e6b3cd46024e498d221c5a678cd6506d633c2722c2d50c551ffe16a87fe8c5718ac1854a9f9c8a2a7c7244caf8d6e39d43444ca5994a32ba79ec36d192914d61d485349e770eac7974c998a26326279ccd8706da34d279bc3110207040c3444f359dea09c46b24f338d721ff2798c11300653cbe16b82d9006539d616d8e7489df13bc27286889e5b030c31e4f2b8a922fba73ac2dd0065334628885131bad32be6838375195d278e2a58e7493af33446f049bf93c6275c2a389be9e2f3c7478b4f298d7212ac16e86889e4f150495f8033022a0baa792c4cd0e763aac2a48ec28fa302943e84f239ad214346b74cfb86562bd2677c50f19dd30ce6198195065e2c7a652c36f06da329267cccfb0a9e33e278fc6b31e3d3c8629e86f481f703ec07e86889e3f0b741864e158a8602da2f1c5e3166638542f28e2087c307840d141b786da1aaa04ec1b7019202741f04c078d3a3a1a48bcc071b8523ce48b88f29e2f3c5c6c34f1d8a2235a278dd42109e53be677c8ddc9e3337842838dee826704cc98d4f178a0e364a099c13308164c9271ec6cf1c793c562888bcc9e2714446ee4ee5804e3b92788cbcd0a0a2f3a4efc9df1bb93c3e35a85ce9e1b158c2c14ef98a0e37aa3e5cbe90a0e2faa297c6ad09420ffc2a78ef90f9614ba785c53d0db93c2621885869e0f1a8c7424c33832a30ca782cbfb04163212781c67b269d3c061d5826c9dff17ac2f38b329df3153c77c4b5189362d4277ece61266d3bee19c8d848dd7187c37587f09df3128499e4ee98786373a772c017024e325a76ec6190db93b66601820b191d337e66f936889271ed42494ec18a8a1fca759c0c30ac53abe1b794230d55391624e84a11c8938de2ed861d1c6d3aa62448481019139e62858e78981b0c9c1998c0c825f04bc1cc4ba18df62e82753c6b50d1224b62c8892c9d371ecc2594e9596d600ca73fc3cb050d39ee02b83d31cef00c410e4e738f8a137a335c66b09a938f630f8e3c9ce30cec57a4e6d864e302a55ec3391579304663d8c109cc3084410b80329cbf184c22149b9878612dc4dc4e5b8c3e17a471b4e4f89521bba71ec5e71c6f1a3471b878c9c73202c3224e378c8a202c3f187f50f7a0a2c69f47f78fee34fa4f3c68d0d9e279a718c6bf25da1ef2213c42709bd29961058a649c5f0f0c6e64e2b920626e26e2c3c31b891f763ee880887e71b3c1f94c759b420cac63a4df78a2e09d266bc5e90f921ef21f2c6a50942153c1f29352905720ac66b8ecc958b08245624db1826e13ea2e1c5c326a536be30f85e909e636a6a1087bc94cb29945cc4d9b8a862e7a6cacd3f273613326b1c68f1bb13566617835f17210fce1ff83f28e9314243a492e49aab096c13c4d538506014c0394d4b865631526a3c3bf0a5135162a4854b1ce5350e3468d389a83187c69f46cb8d9634fe2c685349a7b04e41884d3b86ba0d8c5e04d398d9e4cac3fc4d3795be34ae1918c0a8f0b)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x21dc0a689e1127605241068275118e003c1ac9367020e04744d8868f0f4e0fd4368837684eb017c15782b71f9508364f086d1017e021c044895903c232241aa81a30a82041c4d8868f0fcd052602f81fd10ee1d7402f814d127623c41ab86910da202fc0f0820d04ea231c1b981490e8e0a3a13ac05f055e0cbc44e420d80be283a0fec05f029a278406280bf0112060c0e381dd1432157c2a491e102da24ea02fc05f0056009c00b8029181220f20a6c05f018a00ac2ec898f04ea094a077c68d105101f630b92f480db0db43b6405f85fa247c0fe805f1a8e08340a6806d01de256403e895481df083402f81fd029a01b41c680ef131e01f61c1802904860314046808b01121764135877d042a01f413c86b10ac618f441c85a5255e14b42d388b481df017c1c68383041a00a412181fd048a053403685d912120dac13580ef042a22fc13889fc841b1764408820c81df021c04580ee841b168c02f81fd048a053403680870116176449d8317122a083413b8f69001e231c486895906d6283c13880efa24600dc066808d01164a4c077929084ef19ec34285cc841b17640a6806d03fa017c18b891512761b4c2d182e1048a0234043808b0c360d3414482af042a25641c182a113ee0d541b58617141e0dc410682770f090dc60468087134a44c2106c0cd006e3e84385837d041a4934077924e869b245449d800f118e25641ac861b141e2864138834d1906257218bc93b05aa08dc7b4840519e209ac463861b0b12080c50782a5851e09c429a876480bf07f40a6898f1f1a17643a087670bb220442ec8f8d00da005c014824304d626d402f407da3f216a48f3405f9f1a17643a0807d07121844062863b00be244418b88ec80fb1f34473405f848a176c4fd808d010e01f404580890c4247dc8ff92052222483c1528371089e033402f46118bb21d0430889448ecf256c48d8387018a00a43ac88fb04f20dd435786b10486158c4a58767129d184646c85d9110217643a08387018a0234045802904f21abc35882430c7a158c3e685a50c2223e418b92af0a5a24123e6c31712111d064408d4683fb05340fe87408f231f348a4462fa22647640c5915083fb3e3431785d904f21ac412a80c50ac6009c09d8389003e02fc0fe88871106227c4428891111e0dac3b3462f8bb22204408862e8e83053412a889c8b4f1e4449245a58e82169c2d2925e8e834a742d49268829b1d040a6490d801e0e0a119c67b0465167e2cf82788e8302fc3a0414d829a0bf62ec8881131d05367e382fd029923e61a4891b11f20dbc49f46f38de641a217ec02904860e2c17e890d13fa284449b85a906ea428a17ec7590052090c062808b0c7a0bf47e68fcf0b5224245038375125d3f3e8508607215d3f36858860721910bf60148243011a430483790a90c220bf44844fcb93ee22742f48a149f9300ac00b83d49f8f30244c74d47855e003a49cc2370ba61a1418648c5918a282c1388938829b351c604808920fa3f1c0a689d512760e1c0b687a910ed3f1e044907d011642d485f83491275351e4bf8d47131d26964d283ff13a90536062855f011241f4046814d13a9351e2ec8279018a00a4359863d0486435c2d390a6893312643338d471f553f1630a86f495a72b4c3fc4fc386ce1c025f8d2ed01712b565748c73040e2e3a22dcad517e208145b4442b8856037c22d84909f83075c2c14793a77a1e4a7dfc58b0f153ef66f08c49021e2a42305ce010c16376232ccdd90bce377a031c0630cb1288e56f810f14450d4e167827106a536a66d4857c86831a541a04fbb8bae20dc181868898f71a541888f3702aa04e2147c359051d26f61fe86048df3006c37c446d809a02ba22bcc7b0065018e236945280bf00dc4de405d80ba017c031906c889b115c92a844d24a5115e224845724b107462b481d09f6f1b6c0d34fb58a920b4a739c6a51ce64d4a7d9cf4b075a00327d8c7cf0a7214547d7c05505290d361ba82d106993eb623686389f57150414346e1890e1b827d4ce850a0e3972002c45700093e9e1388d0b07fe34427d0c0cd00e13e6e1a48d3484bb117412e48c98bea1b2241cc61125064b242d792d68c23184493c85a5250918462d485a72595079622b81e5073a18423a3c9f7118e082c47841fd819200a411d40ff809603fc26081fd09b3052c0ae816120e50e7e34a859885f700ac1e941fd838203fc02585390982161c0fe85390982161c2c1845f0d2a3e820fec40f001a3ef42e841b983fa0a1207fc15701fd053686a852d21a503fe29c804b1f361f3c0a681c10b0a161c1c6856502ba416446481b920aa112406780ff209a06b40e88747073e11e420c841d20ae119441c414d80963e6c04780cb02ba05343e7905d05f62a1482a84d9209603fc826840f1f522a1a0a6c5731f4e416c0a6904a9f5314b482b4fa78f9e14e42b982eb094e04e27d1d3b702d13e8636e84311f4d3e6e7cd8fa11f4610c436b8539038213042c1845f0d2a3e9e3998fa581d612427d1c5390096061c7cd81830d2a15540b486dc9f37012c3e78f9a9f43070429c8587098214540258f9a9f2f00647cb4f9b831a061c7cd4f9f85a20d3a7cec16f0db93e6e0ae88c901fe41327ccc1571193070445888c88103020c040910c9f2f00bc1e9404b81c6012a7cac2f5231d2ad65498a890a92) (ReplayFast.packedGroup 6 0x10545e8454d86462b420d0c7251209067e0b6835b038a0dac0d0819f1f3d10560d084151f211356781933688ef146c36443df8d1a2f52154c54f09a906fe26785d90be622a44538bd717aa1e1c5dc81bf17bd0a463228cdb0ad906fe2c586a30c421914405880d1012204c1fe842d25ce0fe41e082910b661aac2a688ad07be0aa41b481bf27e60e649fc81c108ee15ba3c3c787120b0c7c5ce478797aa17cc5eb868f0bb22f7c31087870c8a348c40587250fc63df240bc6d305a2205a3b7c6cd1d5d19a610587e30ede19a426248fba8ae069a47cc4b50786374247bc5e71c491dfe7178dde8c93192436e466b90d216549a0801b02410d3e41f877f0d8a19ac1a7486d88ca21b2476c06b1e7514ae347852a91d7433420e90ca91cf20648df48e580aa25441ea48db866a0c8c65448d9803600b409148c5918a2cb2469c119022624b2462c935164922fe2f9888087cf0f9c085810918ad22de66a94210ff122d69099115051a4872386c36b06ea35ea228c4510e1901c60388449124d22ce1e18d26916303f44b148a585aa3d5c74a420d86b60832451c0db009a02a23a4c8a31c4a1d2428b8df08e9314fc6e885391c3e2a4c6ff83ff1c0e151c0e3874891470ccc25f8c4b064e4d9c66248a1922e37ca44cc9e31d9d224e01680190439224629f8b9e911f184c975488d9d4a25f474f4887879a22ba311c6230e49221616a9337076e086409a80329107198432e823090ff16441f685cc90f70b543929367061a014c3a6486d875a357a434c02f003a0482430c8610216043452d4861954a042462d485b811a11940644855958e0424647484f8a8e3a32425ce6f0a963a4a41cce971a8a3ad2414c8292312053c848482982ba052c83a45ed8cf21a1c18744d99e823d0c45b43538c2a185c248427b89b217b20c5c2cf06ca082c1a9827104f6062c173480586b230723f3c219023e0bba3e8c033257e0f2c7d540df81be029a3e6c6170fa11eb64f184f28f331a1433b830c854b18742c782a48f0f1b34310878c8e5b23dc0a98163135104f6396813d126238823b5ca7f045d0ae603580c900560ae23b4c4910a7612523b3c39726911d961cb834c8b9717142e58688889706cc22545c18b8208f227ec539050d040e08081028897112c27e474180ca038c06446f187621bc2038c0d500e11cd601781368e5733444eb471ba66e4d9c38cc05302451c2e269869b1e49184639a8dac89c713ac27186888bdb17b4847814f230d17b60b1886c8b93329467245a98d7213e22d3c5a7147a043451b45a78212042c5c545a58a8610e229ac71b22cd107e29a9169083e43e229ac421083643da23dc41b08f6181c3d68719080d11ee20d847a87e73a142f58b5685ef0bdc40243e79542043452b43d7821a042c52e43898712073c0e38a2087132c5c0e28a2a86df0dbc79e438395ba2a6c58c437b86c20d54533437186be0d8451d434d91623e644594317932a0db448f42fd823a09d2145c37111a20d6445042758a82325a02fc4750add007e00f805f12f2179c4c541fd893a042c259414d810e02240d18873118a1e1a00fc28b139e0bf418b805f029a005c13a80870052007c01582fd1eaa14f414589dd008a02240d1811d020e1a2c14481fd12ae0d7c1bb83f50f4e26ba145c14d002e09d40438029003e00ac17e8f550a8602240d1811d020e017c145834d05120d640fe8339129e251c4a483f312a50d3617e831780be0ce41a683888517005c01583d7008a02340458923124a24844958511093a0f0c4dc83ff25321d54101828b062e228a17ec2750eba05320fec017005207f415e821d0e49053617e838306f60d341c4814d10c22154434885b10de09c41ac83ff0b910d3602f82b70b52221c2f58952829b0534022805f0d160dcc1f38389069a0af44ab894f128e254c3cc891a869b0d3429a89c712560df44f6453580be17ac44888990f3222121c4c05f117a22942f582bd10f50dee13a82fd0706017c345808d011216942d4837b07122f2c46088b50a6a228a1c4c5a7011602244cb8921071205b40e291dc8b4f021c04480930b4e17b449b81c502da441a2d3c0870116169c0e291168bdb024c046808707fe071488c437b90c22154434885b10de213c1aa858d07fe09c41bd45a9810e022c30a87688b4b017c1a685a510d217ac42545a584ea017c04680890b4a17ac44888990a6a22122d2c08d0112271c49589ed0a6b05b40e283ff23bd0df6138837c8a5b021c045876887070bf41c18275004e005c09080f28713248413889a086fb0234043808b0112024c893910d07fe05b449b40f391c6214446d88eb07fe03ca17ec613011a021c17e843f087614fc7e4414d86c20d9c1ad891b029a228a17ec05f0f8625cc7a284710d1621647bf891e81e70234043808901e60bf48ef818d221d0bf60468087011203cc8a7427585fa09d402f837d07070ccc02f437d91da179c472437186ae0d8c451434d80be26742f5888c85fb09d402f82fd04ed0c5e043808b0e550bf613a805f057a0bf42f5833311c90bf6199887e84ef0ce419988d284eb09d44a2833900bd09d60fe82d503fa05343928027002e0e5c3a6862a841b083c0d0414d80be0adc157814c83fb017c0078d47056e05360a688930bda27ca0a6c76b00bd052609c830e80bf017c4ea805f03fa)) (q (ReplayFast.packedGroup 6 0x1a4431801500421a640908229072e0c2c032872d0a0223cc011867910c621ac15e80c700d601a431c88650bae1bac2f0897a8047200434c806700d2218c00a8021024208a41cb830b00ca1cb447980250d2a140443582bd018e01ac011863910ca0b7c37586890bb2101435d486586663112400c01500421a64090875591de218c034806704520e5c18589128d3301a403389ff06161c947ba836904061a64431886b057a284c4fa8a171f0a280234cc02113fe218c034806710d60c2c0bf88970d321c941328203072e3dd43aa8bd3002a0304431886b055e029c15e806700ca1afc40f87e310ca2dac400918b030e44125b5c065029e052c8494005855600124ffcbb713190f1e1ce83c693df0e5c18546658cba1994382475590c60af44ff89ef0eaa27fe2ee85e713fd27be43182bd13dd21c603380650e5921ae5b5888890cb21c443280b910d52f4e2858966976f0c9c47e4b9f866623525b5c33b131927a64f482ee963b04740da86871f552c6608e81b50d0e0baa563c025002a008c563830895b30e2c1cc4ad584a2092c9234ac785360872482c35b12092b0630983088fef09c43fb490f864e243a558c1d702412aa634389b6954b176437549e98d0e0a1a321c11d0c851d562f089e88b2f165c3aa49db823a3d1c7d549418d1e276a431c86312820ce44c6486392822a944838862954b23f418f89408093146c02484d09543009401080151e42048a539c8a70bf5299629c858094c7149413d405180aa014252bcad917220d9c52a4a458fc21faca1e84010806062a51bca4506ca2e52517cb351c2e177c7074a1180ae0242506c343069219c4503c20f2581264e933824b2175174e342867b0d021a1c41b85d2864b2bfc1928c948f230d9c99646438a820ac2299c5330c8518be96092b70c0e4a5222dc45b15a906160c28790831b2edc76d89931de10616317818d030a44224f0cc7113c231b249ec401051d21ce4398eff127a3832439ce21127a17a459a486f9b2e36842a38d9084b30964a34476390de21cc30f8878891f1ae427d848f0cfe1a1c22b441d8d1a1a3c72a4099888e107423c87630131115e603845693fb3af47718edf1db6066475149fb85aa0c3a473c3b91ead206640c88e7220210848e449ed98fa0cac6d5482b829e05148294721a282056483540f5842a09f2066c82b1d8d01be39080f500dd0016066800493c331dc2a78c6293bb2b0475f49d78a92151c6f84533883614ca328c2f90ca1275610382091731273e5fb8c03180a3e145fd49c79dde3bdc2ed8ee283474e440d149c1a6ee068a356c0eb092918762678c990a123812107c6ad0c3904b609694350741072e10781ca8fb31a1c25284a71cc206d225bc3c3096e1f624decc991bdd26d633d86850b9d242e21f890b087126be0528617135926ae351854926a526a60e3850f0e7d269636886d31835256e4ad881e934311d4323499d86de347a4cbc1f3043d0bee00b82fa87af0f5c554810918bd25f62f58d7092c70584106495d894604a24adc7b50f49033e067809892a32704624473ba5ce1cea4a7c951129d255e4ab8b1d065e30c24abc33506562bc24aacd830c4e36124a9c3391b4d24364868d9f038a2ac23cbca79039e2a22173c79705cd254619a832b15d5253e617832f1631252e6d6832b18fd08b633d86730459183e307835706ca29ca4a4c5e71a2a0d6c5454101820204ea116c6810d0e08b2397c6950e5d251e4f18eb68b1f1a8c2c747498a821d224a2c6a514c5113e17e8c9a825b113c096472188921c8243fc6b510fd24e629f8e7e8dc3184c370492383ea3e3a384c6b50e11228e35e89228103066c451407f80fe020249ac4a31f6110f6015843c92630b7479b492f8d9a396a371c6af0dc5249e3678e36924b0b8453243dd80320f723ffc6970ffd09de13b8c1092471a6c4d545198a323c62490c2db16d5246e6f28dff0a9637ca48bc05326b9245629d85868443014c110491182360454496490d838e073c53d4909878614344de42318d1e08c2139c53d04e524160b68cde91cb14f49a348ad8d1e3daa454c53d1f81104620887148ec30b443b046718d1619c2453c6af269d204e1b388328fbb14ec50647878d6e24e23bbc50b26d91dce2628773037d1ab63568eeb0c4e3bc2356c61f0c423b9a30eceef1dee187477a458f8b1e189c2d941b1836606c439145ab8d1a358a2b7c5111c8d15363ee86428a33142c2888dd289c333bc6768dd687bf14fc14a41a189822392097c12f173a068418c8b86825f06845c3810717be22042ec84e1177204bc5ed8a090bde2b445ea8bd7041218a43f58403174606fe167835705cd04be9b28501170e06fc28b851b17a62e8c1ab8bcf0a961a9436683df145e0f7c09741bf970e06fc1ab8ba2837f2f349b286cd037e14645128bce837f2f349b2850117a6147c19781bf15a113860d0832b170d068639281a0860307e418841a183422e742a685f5084906860d08bdb0ade2f3439284d5173a14042a687e517a61ac40df827883430c040d08bb8860315bc39284d5266e0b342808bcf0a3e2e8c3698b9d179a126c083878704820da474d81310d5a0f7c3bb87bf068e0c0427083230b562b444dd8bd68f0f1b4c5e6849b020e0f7c51d835b046115be083811d147613540fd85010a362e8c5e78bd3038e) (q (ReplayFast.packedGroup 6 0x2e8c08380f506490d1e68f835b152506a664a835b14c1054602d815110e621f447b8aa106ea1c341938de11c4237f44ce849d06b22f742be80f5092620fa0a8c5ab180206a40a88e251bc2383c6618d1d1bfa1a9c168849d26d20d1c362c58d1c3905460d4805b0e1a16ac61886a1180205420d4c05b0e1a1b147128e21198634746fe837506b22f742be81a9107d1c36280872b04e7075c3d4827311511b162d586c50d421afc40f881d25ce31b454a8bd9173d1b166628cbb0fe21c3440f457d8d4e15f470e41a99bc2127470787b50d8a0ff43d283bf0452041c0d44c718a2232ca54ac6c50f6a343468d8d1f1a220ff454a849d0f4a0efc685810703522e8c71e8d188353150c0d44bd986b22f641578bd097b32f641578bcc97b31ed424e87a5102e041c2c680f517b11c3636287b51966325465b870d07fa0d6424e87a50a860efc5ce8107035131b67088e0d1a2a32ec34d83750afa382a4e1c9c31be91d862d58c01198634746fe8761152130c63388cc495431d5465d499d8b5630046f08e0f198637f416886a7093a165a47bce1111ee388a386ccb319821f4c658436f8a7620b21b5c36b19520dac3868cf286d726741b5836f1989235625f828289b32a8446a8c128127024c26c478b8d1a1e2a477c32b15bd04c64778131195130be18c8c48983b015c49145e58bca3822608c50b1a1d3026661850b1969301e10581be97a70aec0644bb7837e34725cfc32706762be25b5cb350646330a563c4a3138927a64cf8e0e921f0a1c4f484a7094a0864109803286f70dec4878cf28b6b16ec2da8c7a9033030c0ed44f79032053c010c02109ee106c210904695630cbc6954a0194022b7a552d0e9029e473a550c35706c62e8a535cc490a1630ea50bce0f1427142c6f448ef865623ba500c20b15a127fe5eb820b18851c9e393826a8097012c13542cd859a33cc1af8ba290fb21f468e47418e8209aa4fac8d905dd27be2f585dd165d123e1b28a6a802b00542474457802a115a48bc015122d1f6600a87d8922300544884273802a09ca031c01500c5216e00a885a910b005444248b1802a22c2496c0151259271600a8ea691a7005446948a5802a22924dec01519451bc600a86f08fa300543e84991802a32ba4c6c0151ed9261e00a8f5092f700547aa4975802a3c9a4b7c0151e5d25ae00a8ea892cf005473a409d802a02724b0c0151cc110f600a843c927b00549a140c9802a0322019c0150065248e00a92be923b1e946fe49019c42373c11489011c090dc61b88a7906ce2ee2489c51f26c9243e1aa835b14f12426600936c8fa7179c1e187d30c09241e1e189090fa7197c33087d3098d240623a92c28c0b2a54302433f820e0cfa47ecc41065e2cb2479cd6d187a0ca459442e7893a04341738a7691df0c7c60548eb86d226fa26dc3331cd9031e0638c948353029470a81a907f6136a46fc01d264923561ac8357170d232e1ab89c4912f35dc1958c468d331a643de4889a6ca344c9b3487d9a2a179c68d48718632330a435c3331815218e30b80a50541215e78889d0900335c419c8e0e8eab33042f38cc28d3324f43f54651863630e230ec327197513461998c40859b0d641aa8bb8845337847748e0e8387005477e4131863230a2081c61d1379031e18d8c128183184c985406987960f7a033c01502323cc202dc05b1e5a35e202dc339063e330a012cb7506662baa011c103027100864759044802b00544318023004a016c010890704fa135428d872900cb0e2c120402180b6008c3f2805b0046008400a806900ca146c2ba81270451019602d886300ce019401080150e5a2ac413d406980b6030400a802110c601a4454812110e101a601186b3004a01a403286c104d621f2060c023269e016c011851b059a259a012c023004a030402dc02300b625bc4b58549132103063f289668093176c7b84025804a012401181310182019c03284d104f61cb408e81dd0a720c24364934f0cf204a42ec86af0406070c4c88975018e261a268c1310046146c4b7805b0a8e25aa024c131099e008c26880490d3104c63aa820310c6008c0108015059a241c400896111fa126c0988857073208a41b482e90246194429e8811158e26444bd82bd130e3e144ba485792c2218c0338021002a075c0918857021624747ac835b115920062678800859b00540108127099e1344431802300d2019c4b088d50452126c19781d70632222442b88fd13760d94359831112f625d44c88c01059a1a8c40d480191be008a3aac7550a02240401147558a021a66011934f0cf61b249b2865104ca21f2328c0230506099456386db0a722a8216fc6511f2a4642035c6d50355008e431802300d6263416f8397045204745cf42df931a01a403382de80d72634431806900ce0194035852704f60e5c16fc30b176d01ae011898d10c6075c033806500420054114827b024e0b7c2914023931a01ac01182df9ef62eda063cf7112f501ae00a802102421d5400a802102420ccc431806900ce0c9c11489ef1195008e011880100ce01a4431801500421a640908229072e0c2c43582bd121d008e03588630d32134400a8021024208a403380650e5a15ec034839706161404400886b055e008c4798683050e248c1358aa510c901ae033801500421a6409080650a461cb2011c80100ce) (ReplayFast.packedGroup 6 0xdb43174b0795e20d5c5834baf86be3c5a5d6cd3b1ab129065208a6f06ce2eb2520c35906b629025b1c5131cf12c1630f89448bbb3b842ee8eec815714f40eb8c1f055e0aec017801d01564ddc0d34af793f21b1e14c86c695db142c2888e428d430d6c350467393321b122e9c6730ba523a6474835f06aa2eba47bc6d30d9e2c12425caed11ed1fee42585490ff52b2e3138b62944314446c14a1b95ee28841af8a1a8aab15541b283631435155650e8367159502ce0598555050530be1ac8cfc8cdf3d343374c1f9722085c1088bd898131a1c16c8db097234cdc13e811912dd2a865508c1f06b22e425ecc96f00ce0a0a5e3d33705061c66449871893eb0b5c4fa4a8f97b60d9c5474bc38d7a016a5e0c7cf10d219421d1c61707452ece7598584958f1a545634bab9d4a151c7414ba392de2e5624c8282947728ec1aa835f176528ee5e383591a0928de36986cf1ab5123e2478a3b06c629324e1ca3713860d9c52d4af786ce0d845674aed86aa0d7c5d64ae782562b1635e80c695430d5c1b18bac8b9f24b42e74a95877a259a50bc0fb024527e60278053035527be1d5846a93bb248c14a49c385c20d8c51b49b7972a0d64611499d828a1e924bec33315e1258e199833b15c1254627b8b2288c31b9c230494990321612498c6b91ebd122e19d8a208907122c24180c8922b142c2888e3e921f14442858e40920b0f0c29548ff87fe27e247bcbc106b233fa474cbc306b23402456ccad1da121f616a871b0b3b4d04794412b867216740958d7090d70ce46ce4813872215b22cec59d0bba04ac19c8d72901f00c400e821c8fab0ccc64347c5803202aa249c6d3092517b61998aec83f317b40fc4781894613fa362c9dd1d2104ae09582bd0b3a17964f785e5165918ce3c0836306ae2b322f5c2d50e4a29fc186459d82561b142ce82b70bd61adc00f85d90e4a188c4498a7f125a173c319893c8f070b543928a7f0ea91e0656d835915951d865628ae68bd700942f5833315bd009635e833b00491d5e1af8baa887b007421e475586221c3616a813901ee0a0a24cc11f09311b162ce83390d891c1e34185c509fd194649a86508e0b3ebc17546c592fa2c3232cc9350a2a19461e9895c8c3b1a0c2788cf08b3b04ac15e898107cb08dc35b83e48adf142c2b7457d86220f7438d43e585aa0b4e1c3830c82571af409e86bd10e604ac35c83e50d7a007c2ec82370e12114c199895082571af409e86bd10e60f942f38ded046e0f942f386bd0bb223dc2858dfb09421adc095854f0d0a0b4a2b3c4a10a9e241226ec6cd13a510361c38f4a87b71b4c20642d38d361adc67885cf07b6186c26e87c505a50f9635e813d07ca1ae435e801f0bb221cc11b870908a6134200ac71b11b204d400a4499822e00ca1f2c49907c9155e24d88ac893337a435e88730d6e1af411b88f7142e0ccc62082d51bea04ae2a784a1061a0c441b4812b1ce5124e3678d4c88a70b549b3879506410f9635e813c86eb24c469e434f86da152c2e14337846a0844135432192c21c92168caf706420cdc57c41ff895227120c7c92300d1031e2498e251986347402d80c71522063c7028dfd036b0d6c1ba85570a9205b41a7418f9c4a383c68e81b5152237f41ad837502da16743c183f1031e0f946f7418f8f9e14544ae8107031d06d65488de11bfa0d6c168868d0d4e30040b6849d0b3a1e043628452818f031c2498cc31a3a159c7028e251c1e30bc6fe857d1bc238742c6811d05a21a341ba86a71802155c2a481ff107e1d5c5ee87e30c2a0d0424c8681040606d22bec2d106ea15f46fe45979c3a00f45ee457d8d1a1a9c6008549093a1b143ab456780ca016a0c8c51512b9063e0c780ff0321136e24389148927031c02d82bd173d10361ac8f6e8637246c2a4854f1bcd05463098472818f30040a88e251c1e330c68e868d018e2a441ad86a11bf906a613886ca818f054466180c70352176409e8c2f131e04744ed828304fa015c476822f046506a60a88cc3185e031c08e81511a3a06a47078c0113b609f41df87d48353330c1ac835717ba312408e80f506462cd20a8c4db064e0c6c0d481510d16031c6008cbb0eaa298461885011812144c2518cb9136e041c4b18cb6868f09c46a0431b864e031c0a8861d198a1d54338811d0a820c6a0d4c3271929054619380c7192a06a41ac83570a822e74605811d02a20c6e280834b1811054647f8541023a243c1df8cc519761d543f8881f0fc6103426440c782a2031c4388c48818f05441a38151181a21ac18d80c70a22124a1a3c65119650c6e18d8950818f05444c484d9018e232c1ab8c4b18723104605895106ea159c1a38c3c8acf140413988e8868f127434d86050e461c1461b8549020e02940658c3e818f054406343258c3e203a0a8c151064a38946618d1d15220dd41ad8760864b05442d58c01064a0d1c43e88f71542196434d82d10e0e179c6fd849d0a22165a1a3c32502a216ac6008493068e159c2be85111baa2a0c350c16d0d411c1e60089c30d431c1c2ce457d864a31c424945678a22378a249cc310d422422192c151064a21f44a4835b151d0c960a88325068e0d6c2888a82868f1444686432582a20d1c0d4832506ea0d6c2b38a8f0c3e2a32192c15103521a8435f881f0f6a20842d58c011a1a299c68888130f4a)))) (q (q (ReplayFast.packedGroup 6 0x91434b82e104ca4cdc26a872504fa27d434082d90a3e15cc2bc8a5f0e520a142bf8619086210a421a803504be10640bf80ce83cb26ec31a824503ca0abc549815d029e351c52f826509aa09f44fa851f025e1ca414282bb003a00d4026825f04da09bc002c8b52302463400290fc84df1594001838d0d2e0b841cb857b0dba032430c84450832108c8ce9193064e46ca0f2c1e504ca13520f2c9bb0c6a091417c851f055e0aec132872504fa27d452f8d47025e2efc142801d009a097c1368ad900ba4cdc340827d0aca0e3434b82e10af615d41cb809501921b740888c2f00fe111430c841908a21bcc06884790f5e1eac2098409067a09bc16f90bd216a079485046f3a1360a3485c4451a1660a3484b42f997760f54017812304ca09f2067cc7b019e104c19e86f302960be484240cf8e2a1e8c4148bdb08a2052c0679065051a41a2228d08920f2422c1ce845098f742cc8688607219530be81e903f064e410a5f3c0f121852f6e81b814b20752efe13287289777015402b827c9763439486c860721712e9686f90bb0c0e43ba5cdc61915fa10ea58cc6412622047c13e40a78576029a566c4c112570f2c49548798a7e31b41ef82eb0796045c427c87903851c36a2d946904f916d613285fa84a71abc40889bb0dce07741cc8acd07161a5c39293670c460b5421e870d0622084c25c81170b6a4cbc12985b71f7520e64278838959b1e0c1c54a9b8e4a0b5435993810ea92a4e392821114852a3e34283bc8b271a142c88592951732f42ed8cba950b34c41388be695073b3c0e38ac8909b21347114a6784e22fa240bca61150a2a0c53385ab15262a2c353849b0b1a205c63848399cfa3b342a78838909f35144278838807b388c6ef8cc11a3600f45ed464799ce191a546d3370506014c98645c58b8a0c42021c055008600bc0914a71855e1802526d33111ad290e44086b305aa188c392821d04b61d52273c4e707792906520827c8dd31ba470f4a2f8aae2a324d9c5db0b1612da370c6e11abe4c9440c87dc930f28149f686e09273121c0998a048ddf1bbc4968990926f1a7434f8d8c8ed71dac9b64489a75e029c244858686a305b41a842cb817e0b2a150c08b010e0a823abc4a307bd14365d3850d126e0d543ab4937985e2efa495c8790505243e2938db08f9b02f43e68213130d241e1aa835f159923e605e89870f990e0e54d8383040e2e12460c35506be2e9245ecbbb06b233d2085c10b021a2932441c6971e1521e63438c7a8e0f19dc38346698a1a241a2f2c5e5145d114e1b1866883a30adc22940d781ae0742060c48701811f662a08b188f0b1b64645441d8d161072080c30502011dd6252893888f71b3c3ba420d8da60832223c44708f501d603080748ed7196c441471b8d2e22922f8c2d50e3515f6367878488a709943b5437f921e3ea20e8c1b303a10c9e123837e81570f941938501158a1adc16a823726ce0c4407b80ab0e3609cc66840ab958a3e241f282bd158a0b5435b8237062202ac9b380f702720c9c4f98a8f194a325a193cac507ca0c9c0559367020e1c941018623195227cc9d4857d15ce1af4229802b010e023405f80c50f521f641ea852710f217c424a843b118222f41ac892a91831ef471887e90cc21a6c1fa88f9136521e696a92a50c0e0af431c92e288a708dc35b845304ca1c223ecc8c106b224da2bec32713e60f9408e82fd0fb20a0c34082bd0c320d02193c9f310f20c9c35b82d5046e15f43924a4180aa1ca243cc0ab13e628e45738a43158a1c949b38a41040638c434d88790d6a08dc08b8623190e114c6568a71125a0fb4260946508ce30ca43cc87906b624fa538cc87194617c48144a5f9f263d9c09d4a43864e1adc16a823726ce0c4408b8138864f02ac4f983269473290c1b3835914e10c9e193836706b2297a193c32717360d6c51c4a4397620d6c5214731823a1cc25decf1506be3c725d3cba7177a0d6467b4ba786be0d545d34a5f864e297a657cd9f1b0a18946c74ca98d6e0b5411b93670622044c09c4bc599522f141ac8d0299530d7c1aa8bb0993714442858d2c94f7326c681835b14f5326e1b0835514e12e5635a8685195225ba51bc24f10c5282e342867b0d0e0ef445d85d6815702ac4f9c1d51589258634b87e71a4102ae05582bd07c9129e34384a7094a258417747d98fb224e460f495d8d2e128c3e78935022e27122c9c593172902ae64d8ac50d6e0b5411b831107ca1c941ee895d0e3628dc29e82730f5202ac0eb8db512d616124aec2d50d6e08dc188870d15ce1a2c51b85151946257450589f3077e34e251bca370e4a080c573868b06e60f24657936d0ce2197c2628ee0995f0b5435b823706221c342808f4519450f961f28ac499372b1416a86b7046e0c445738c9b0e4a0f746528670995b188c11b86b708a624b4654c3ed0bad3296392820305aa1adc11b830d06221c3434d836915ce14046528ca38e4a084431193671162328a652c9851b5225e2651c6230d6e08dc229892d07da1f1c7d689c899370b5435b823706221c3464bc725050208dc35b8e1f132a2f7c68f8453190e09c4384826702f9321e16a86b7046e0c4434b81351c9e2582641d33910da13fa63ec2fd183e0f2c4ed4c0987da302263dc2d70932221c4b74c718c3e38e2636c687094e30c625281c28c5f) (q (ReplayFast.packedGroup 6 0x1ba22b8c525270615c23b1c6c90eab17942e6c10301f2157496f45718a4a09e437a867b11a9061e0018187049215c415b8219042602345d1802f075a248c094851b055e29c4439815f0e364e1c1374571830e000c1098219011a2e8c1d682b717f2084c10c808d12460924157857126ce0a0c457823b14160bb22b8c2b50536084c046859304920abc34b8499117615c43aa93070b9a101435b822e8eab149425f86f50df603e40fb45718a7e329a282c4c307961d7c24c41878432084c00182af0d2e0adc14d82b5030e2044439815f0b3214142b89367050608ec33d868513de174a2b8c29b0d2e18b2282c00310221494439815f17f21a5c25e848d0a0a08ec52f827b09ee0e5c2b882f68b833d1c14b450580061a5c9b382d5087a045c997817703ba09ea25ec53f0881061e14d82b700060abc30086af269e061c26084bd0a0a0a0a0c3cbf900060adc14d82b5055e1804357934f0a361d5421d82130aba061c11d8a5f0ba21bd425f85c1072e1c622e0ca5f0699061e357934f056e4d9c0f28117097e12e404285c10b7605fc37a83bd02d200349cb817502d6088c24c81870ec51d5624684950a7e11040628acc8e3313dc17bccb10de60bda38acdd11b9a37240248dc68de737446e1854f1b811b8e11d89ca8af3091c85642dfa7b609f2001c003057a0b7a2b9c425018d0b7e16f8573084a0c6a2b9c2df0ae6135418d45738af21b8c00186530ae5015602a83d48dc70b7c2d7c72515b10b7e00182df057a51a216fc003057a0b7c2bc85af0d922f1c16a80c68b5f000c29182790cf60af45e34579856e000a21aca9b07150b7e21a8003057a0adc32982df0ae61c6439645738a46147c2bd8bc70a0b1a0437a4435886a0b7c1a6443580060af417482b7178d0df624386550af2338c2e8411180a61bda080cb27164a2cdc2828b34819f26144af891f115621641be896c800b16bc6e440038006044477c80cf02020b7c21a8523031a15cc002443584f219ec15d8641266d033e08880cf0203044408080bb0223044460082af000628e421a460789aa031a21acef91bd628bc6ee411180063be408886070d92063421a46078c02044453986c88223181c28f81110732076416346078c0e09f4394804d003a4cdc3408a410e4a0b7c001851f06de04441cc857f05da1b8a088c1110c0f080c00185231c362cc470583231c3e32fc02486b31102181c70946e38dc60c8c372c4f716791b8e27b8ccc8c0f0b7c16a81e501e20c3a23cce7707a903ee2218f7280071a5c00186bd15ce148c28c80fb08f20b7c2b9933704fa1a0433d8685008e285a2b9c26701da12c691d814b239d11e638680fa88a300bc00e812281f703ec00186bd0a32148c573843585be2a9207dc0fb000510262bc896b0c3103ee35e85f701561802001c00301f60c6e39280c6846726d411983eb0c710be65ee82711a3903ee05d800305be146429180fb154a21cc13d8257072e0c2c06342df94be0b54546426f8b22101445d83bc849b0874163803103ea030c3738cca81f703ec3928003018d03ee07d800304b617dc116c0c703cb0b5435b87548203516c13e40fb8006180203fc5230a3207b2001c0030e1a01fc36482790cea19ec99b882f0506014c09180fb0af60c2414d889281f7220456c409b81362e9412681e4813709541258993251e181c941409584964a3a03fc0030bf601fc26a850104fa1c942ec80030a3e297c3948055009a026c2dd8111073215fc04a88bb087603ec1518251048e008483d8a811a1605b46e140fb85be03ec0808cc082231c941c5409b871a09f4394804d00aa00d400e872514be135428f933705ae1a1433d800305c20e2c1cc80e70afe15d404a823b0222175c3718249088a08b4163828904de026a151caf9166e2c9c594852f1645026e21d81e51762008463d8c2f00c20344462809b048e0aac84f426f84fa1ca402a804d08761c9499b82d70476297c13788c509ee053c5a091c3235e1b948e2426f84a2092c924923f0c0e490a07cc31b1236275c703407f80fe1abc9a7851f000609bc2dd80f90732039c2bd88bb0e7a174414d830881f3000c03f826f072e16ec07c426f8d5e4d3c28f826f0732039c2bd82a306120a6c16342a38d5e19f4340800d151a09244fd822f139509be357839701e203e607c86af05d22a349d941018b56187c40b864510161f8c7b287bd1a2903ee6f18e111ba212c46ff40f9850604041a640f1872e1a5c9c385b7060e4d9c2f880fb02ea052c0b840a78ef61ef203fc5fb0007000c13c867b266e02ec4dd8227071a000c15782790cf64cdc10b8283014e22046a38635048a20bc52f812305760a0401780f904da095c03f815d029e46348bc91ad23460e5c07891ba80ff089c364863500fe41dc2bf814b2129089e4d3884c83cb3f3c854407f84f219ec99b82810cea1b24440863515b2017403f8565071a1a5c17083970af615d408886dd01921864222841903ca09bc06884790f5e1eaca22841308120cf417c88490546089c42390bc85f342bc15690a284df42ac8408be72171079681f9043207203c482040038006033e133800584fa011c3944003937618d4122869703ca097415780cf02ba053c0018a9314be099426a827d13ea147c2bc812f050a15fc30c843504be0012067c38d03ca0abc4dd825d0c6a) (ReplayFast.packedGroup 6 0xc41d685d11536090a004c0ff05fa04740048147159a0a0c2fa8e7b0d023f1206ac0030a46149406a82fd1599035608e854103ae06947cb9376800b03e40018005269e19d433d8d9b050604741e7400581f2000c06a8101023a1f6400282ea820303e428c83cf03da2b0207fc5410a860f3a07cc0f901aa000c07f934d13b6147c15e8435048103fe00185230a4a047458e8fab03ae032c33f89f90e5e1b5418440f981f2000c36489db056e03fc06382bd26ce041c364851914fe07942f290e92516092c08040ff81f21b2418d40f981aa000c4ed827309c207b4329830881ab000c2a0853d0a3e0af407c82b70d92035400185410a7a1b6434b87551126203c25685cd018e007c31188a481f30af407c936714be1cb207cc0d5000614f42a185410db21a5c0898119033a0adc160864d0cae203c10e84ad005207cc17680f90b7a09b207cc55d08de03e439b882881ab1c94001827d14be067413d40058cfe129402b872f07a5000e001800516320aec3864099977602341d68ba2812303e4414401b95221e445ee400984f21b2433d84c10505001600d872504fa000c00480048083300477a8edb158635743508eb0800b000c002801b266e1a1c094851b0635006e00d82bd030e006c0018005008211ac02b85391cf60244244809880830014020800301aa04a433c934f018d035600280030082146c054cb9f16d5010600d8003000a061c9b38bf90082130404c82bd1cf5026630989388083006c002818717f203040018041025219e43c180cf18d9010600d82bd0006001428d801b030e4d9c5fc80c1022e188c29c869714fe203c0f881e50bfa1794176837d02be192409c823a8037061c04c800f000600140208057003614e406a8211057621e45d180a90c320eb4184816b001a03fc1cb817481ab015c00d86970122087425d930708ee21cc0af81f3049a1aea04cc00300824d9c08b8187000a015c00d93650a72035404c8211045a04f40af83090c3210c41e58a65265e158a116c23703c902660018187000a010400d936501aa4d9c53f887303ca18d439c822723ae053c877401b8a7213049b38283001e1a04566801a8083000c0028187008204a433c934f018e04a433c86830cfe14e47a482e9023e1a5c3a683748083000c02080050a36031a020c22d000600140c38bf90466146c29c8565047e094c124843b0c320c24140815f030207ac0b5817d03c6063402080d11f4e0262129c2450aca095c0f2813d0c6a089c96e92d1258e44e4877842108920104211423f8aca203c4398a7f02be0794184826d0c6a186420c822725ba4b449639139251e43bc22480410496108a119c1870006001428d85010d2e03ac4de82c704ae07942e8813d0812262c4c789950dd62612116c003000a146c06380d58c0217dc12d81e4801313043034005800a00243928607000609f499b86810a4a12fc21286530de900260018005266e0b5c13e811f030e1c940078ba30d02002426183cb003718641844009800a1c9430380050e4a297c2928009137615741374009800a4cdc343868500060b5c13e811f030e1c940078ba30d2e1a0425f86dd0012006c1248b9a803700140018525084a17ec99b82d70e4a1a1434082530dc5002624686ad085211741de400584660af41198003000a149408181ed0e5e061c73d80090006001429281870b82006c3b140af827209ea004c23300060014292810303da1cbc0c3880f001200142fe8187000614942e0801b823e01cc116400584660af4119934d0c7e061c00180050d924d3c9b286750cf6297c11f880f11220a0c136811f07a602bc0f8932305da195c07c80d512a10016119934d030e000c34b8501003609e444086750cf6297c11f88910506047c26084bf015e1b7440781f10caa4d3413c8675112218fc3248004847708ec04d8950847713dc6e5400584da4c8c17680f9000a08ea00dc233269a061c407826d0466061c32b800308d61b0428086970aba03e40fb801b101e07dc44882ed269a18fc10e8a43009e297c11f828104760356326800581aa42b401090d5000a43b206ac24b01a908ee15186e481ab49ec93b928725024a34932839d01aa111a00dc01b03e612e40484233846608ec1f5813d0bee17321f5c23b046616d4364423b8466149411d826504f2220452f932304df18d411380f921da053c8ea423b8a4a08cc10185fb110208ec19187aa847732f46628cbb00923302119c187000608ec45381030ba6084410b81ed0d2e0aec12b826503ca351c63688791746186411982830c5a09bc1f580c88ba708ec45388730c021732126c60100e609322b9c0bf058d08ee00181870a4a26ec23586af17f208ec30c85730ba61d961d383988ba74d9c52f87648ae7047c25f821d00e61bd40188afa88d7015c2608090847714fc34b8f49023e12e410e803103e61b5c4d64187855e061c39282b7047617ec2b9423b8006061c13e811f266e0b5c34082b70e4a0abc3d7853906de174c28d8a710d0a19ec11d823308d5174e343872509aa0a5430082fb11da174a3d7c2b50f5e1fb2350c68d0d411ebe0c3872514be0e5c2b8c0f90aba20a20c3c2b7000615c40c382af0d2e17ec23b85e502be0a6c2cc4571830e000c15782b70bf61d8c14d85708f572cb459b8b2f00922cca3bdc1030c6a1ba69718227844e))) (q (ReplayFast.packedGroup 6 0x1b0a010c013266e19ec343827d0232003c0018697018e09e401088370bf6039c5ca40218026000c0078b91018e26ec15d802107d20ae2010c013266e19ec001800f028e2e4413e80c704f20aec4dd85d909ae1404342868715b2070457780c909fe11942a283bd077e089c0108291006f00f470d40218042380c7038e01116e32e2010cebb019a35245f987f71d8d004e00180130fca0084078803703aa0adc00d403781e2008434093370026000c3f280ed006e006a055c51503220ec43284021800603c435c82d5002600841cb80ab10f606441b78960804303c400980030d2e0084055c6b905aa188c9b387250d2e17c450b8a8d004e0c4412b874b0e0e02ac2ac898c8043145429c819100423c2436e40f18026000c038c7e5018d008628a853901f1004e00180130cea1a041419337004201c40fd827911b22a341db831104b603c411e40718042004c0018071056e03b615e8681266e2fe436c86750dae19fc40780ab14fe1744a4a82ed09ea11ac22140b38cea17aa038c01300e2006a04ac6d90dae00347d980fa80e300840098681266e00de33e82570ba2099499c815f19e204f2010c0130d020a0c99b8053000608bc2e880c703f608fc4cd8122803718040f2400783c608bc003401380061a5c00986b103f609e4129872526ce188c16a8036802b32cc4d48cb68027004c15b80c70e4a004c10980210c2e075400186b905aa188c9b3869700361c7403888b1002a2a341804071810e01c43af40158d72025400a401b818e1c9400982130042185c00182d526ce14fc0aa85051ec2164c4f28bf90979004e00180c726ce1c9410082bd0036031c0018697002621f2038c08d017e03143b4843a8027006c06385f7027a1c94108824500060b5431182f30042106429f815513ca1654015839b079621e40388501050a11c43568a4d088a02cc12b80130c6a09bc5d2401398020e341708a390026101c3d18413067a1a2c33885531de5006e063802100361cbc15e80ab85aa2f1a00dc0c700420b54311872500061a5c00d8073043a1804518861d1241006e39282030006321c043808d017e031400f849508760efc02280ab003627da067c0b10d5901060208cea81173eb40d740718872185c5cd402180061a5c129872526ce188c16a86b9004207ec4408037942e2a34188825b0b6e4e02010c00304a61ae416a862326ce1c94038869700420ed401b808b019e3cfc2938a17151a4c62067c00300e2094c39293670c46008401b808b0d72025616a8697142e2a342e2408b85aa1ae434b83b50946045c0f98917107a022c04686010b96050c445809b130900de16a80030d721a5c1da862326ce1c940ea8211019e20f479f811709560f7429385a8804301c41298021006e0e9c39293810bc617fc31a8227012a03b201bc00304a6188c9b38071006e0b540aa859312da26144c5899512be303c4b9402184a601c4067813d0bee188c9b38003004200de091802700290086038848d04a64d9c39281d508fe045c01093310c7600dc05f81dc806f091400184cf06420e6c113913925a24b7401b90ee8043094c9b3811705aa000c251807103aa1234392847f0422080c35c86970e2a09b43e387130abe031423286f1004209be113815d247909b625f8edc819f07543928003019e321a124c24904a2092c9224253874e2b62073c6b104f21cf40738ad8849b2bbc27f4095812a43ba124d09b048e42aa11fc38b26620e62038c003057a0adc038872526ce080616a8201178d005616a86970a4e0052100c6b90d2e128c08841af8d6a24b42eb40718582077456c4037806e01c20d6caef1ece04da0b8c1ad035e05a49c8817083cb21cc0af41058e621cac0f640f98b0e160c075873308be1242076cb3116662cd47c18b3681ab2e8401782ec8163030c163406b8ffa07fc0194065883e14d48b2400581da0b7a001c003000a02ec13e4003800a000c08c945b05764c42002c00301aa01ac2a181e50a3e075c0028283020a0692002c003000a035407c806b03ca147c08c80b102261ea403286b3110209944b587cd0f05019600180d500d60794032851e81631ea40eb854317224cdc018824f0d0e1a0434288631e42041499f81a7058e02c421b842f1376139c2c241e585fa2b344ed406b800601ac0f2853d03ae09f457b80ca83cb000c08c80f900d614f40eb81e50d8e322a0f2c1d7266e1a0479086d5020a3eda035c00301aa147c2a0811d13b6051c1418f970d020c2403581d3053e25c2035c541023a0a0c340830913b62eec03540f981aa000c29282410a463e241c540d580060354139934f0cf60a0c08e84e126ca297c453800503c9035600180f9040208cc139810303da0c6c02b80d5000a0f54015802f075e031c9b3871b027a08ee39c8aa484670bf408e892a840303e400180ff079e0bec37c811d0fb2307417541e58c6a089c875814f23a1061e9d48200820343a40ae923a81d31234017842b08164ddc07440f9800609cc06a8005063603e4063822d027a1dea07cc0d5000603e4321851903da150c416800510e6031c3bd8a7f03c903e6001800501f222a4472845f1f4903e600186430a32001406a80f9158a04ac2e640f9891a240206ac0050c0217dc11680c6801338846e784751c09001607c8003000a03545dd934d00120f3c1ea82bd1b36) (q (ReplayFast.packedGroup 6 0x4d3c16b8105033a19ec6044015801e3da4071800305b2074428b813b0471003e00181df001e005413e828305b204dc0f1401581c60052072c72b070a077c2e490c502ba488a00ac00303be0932007c00f0a4e039413e81f30006077c00a834c81cb003c29380e5008e07cc39440e580062bbc11c400f801e084410b8ba3017600bc0018239027607ec02d400f8006003c99b867b13e2016a010cd29199e38b40cf8d7c801f000c088816b04ce003c364805a801f05ac00381110422085c5d180e504b2099ca428003001e167c02d400f805e04dc37380c306e22f0c0ef869705d213040a1826d001e33a41c28020801f19dc28b84eb1866083c1fd800e828700bc09b8385012a077c1da85cf0abe051c010c36b02860084129416b80060444108821702d608e2136c6af15e5098e2c581f48223000c0ef827d0222038c126411181c60442129d1b702964892088c27d0006044411cc38503be08e2088c1111f250936577827a836b000c0ef81b5047f0e1411cc36b03cb07940ae814b20d507968bf814f210d06d600180158a3e13a41c2836b002a077c0f24015802a0c7c6798d6f1af606d46b640159972005464a40e381c6001a117c51f0a4e1ac44f842018bea20ba0ffd1b50296488a0fac68d283907ce133882e83cb2ad43cb922483c702ec1a641d18006016a0cec02f0276298a0b5c7351745051e09b855f0f01050e8dc814b244d044628b805a820b17dc121872682031ef405c8ee681f72aac11840f999c60ef2063ce8f1d9e39ac28180c681db3bc44e88ede81d33a643d640e78bba17842f38ed68043008441c40cf89ee34a454e8e290e7e38b2063cef51c7639ac4dc8ee281670994131815e815b1a343478e5280830104602406f9cba143c76140619ca61e94750404195922a0c71d83670125008601080410bb626645d540418ff63ab42a38e86804300842ed86c480431fec762401393c622644a385471d1d003e02080ef13f9001e3209311008e09f2001c0070176000a003c00304fa4f6c2d740038006004c00387250c46003c0eb87a90a7a322c06e86c7019225ac2ac87f2801f000c00380131f121c9400780a911024e54132817d0106008415b864d03a2195c31f80b3101e088c0bd85d103d60e5c1558061015a04fc22581748043001c392800300263e2400780a911024d9c089862304ca1b642fd80210512084c14c806f265e25ec9cb8f4a80df05ac1f6806f0f0a0eb4783406f83921b6433e84cf030230cc03780e903d50086058880f00e6357c2e8400f801e0adc007800726ce000c35c82d50c461c9434b802109ae27c4039811109ca0c42010c00700061ae4007862305aa004c7c486970e3a4d9c392872b0a4e008415e807302220c4430e85e502024a2c87492c5033a092c56088c48043000c00386b9001e4d9c16a86230e4a1a5c010821d00e604442fe831109e2193411c4021857a003e0039367020e1c9410180030d72004c7c482d50c461a5c010871d001e023470a80c709ae14044af897912ca26e44c2400f800e188c16a800300263e2434b802103aa4d9c089803d1c9e17ec440800e8043001c9b3810700061ae40098f8905aa188c39286970e3a00840148087011a02fc062821d092a10ec06784d7137614044c5895f12fe25e44d98964819f021c04686b90e3a02fc06284950876031e395898f1316257c4bc87d312c90086003862305aa000c35c80131f121a5c9b381130e4a031c08880730d060c4427784f126ca0084678800e818f001c31182d50006004c7c4936702261c94643800f04ca2202038ce0b1c26386c7c28e1e801f18d43958527004204f43744007800601c40018013001e1a04141811d0152217c99b87b1000e3da401e93870f7619f433a867f07da2724a2f824c800f000c009800f0d020a0c08e80a902324cdc36c86750dae19fc06389f108f2203c56c819b000e26b406a40c78006004c007868105060474054885f266e1b6433a86d70cfe2b640d6819b000e320c06a8265019e110a054c5270209003e00782b7001e004c0018697018e0c5403e848d079e02a43ac80cd811a021c27b895e8153004c00180c7062a003c34b807d079e217c01e82af006200bc00e85fb125a0fb43718c3308ce2b640e980c8807b2e44109821917b1008634b86010bee07fc60f400f8006003c42f80c6801f02a4009800f05061a5c01e400f801e02a401082bd101e24f4342867b0d0e224c0668003026e039c4ec885f0a4e3d7448740e7804202a415e88930026003c174880f12de013c09b800314221a1c33d86570ca611cc06a80f88153003c01080cd045e004c001869701ce0a0c089811901da08740fa80a909ae217c27185fb035e1cf40e98ad881db004c1418119022608bc10180030d2e307c13281ff10be04f4395852725162b147078e17198638947c38e2081cf008411780030cf61a1416c82d705d203b410e80cf1422013c07380fb0876031c26b84ed01f313dc07c40fb804208bc33d868505b20ba407682d7043a013c99c80e681f32c8c1918cb081e337146eb40e78026039c30085fb13961cf40e989c081db19ec13280e784f2031a066c0130a8204744ed8283177608cc16c86c712e10086007801300061a5c0a3827d266e2e4408986870cf6008416080cd07d20fb415c40cd921e09e401ec38b0ca6) (ReplayFast.packedGroup 6 0x1407282ed002903961b583cf0a020e1408280f90aea03940738f7308ce38247058e110c4e03fa072c10701c9039e12b871881cb30041c282cd04860bdc4828de31bba3754659852f1ba503567318ba71cd61c5c72e40d1800e4cdc33d89f103a100be258815302c2462a003c00f001614f40178c1f0052005c043897b0f621d6417e80c5017e000c5e1838504de001c0688f2107aa0dac06a80e706a6033206ac619032e15fc0cf40d18eb218d41c285c9041e03fa017c00b01a21f940178003070a003c29e813b01aa25c4a42836b10561c8206ac00b01a21f94001826f001e14f4002836b005e04ec1c2863502a10346137863500062f0c1c285c903c50016003800504562eca00ac1e5033615d42bf80150511027e1ac835f1a0d00fe005800302d5002e00780030016307c00b813719121b6c5e1852d0a86113c01483d101ca08044dd829e806f2ed41aa8bc88017000c007800b0522016a005c031026e000c00780d504de039c005803f013e08cc1b58227070a051c960803701e9027e09b80d5001e00fc13781b500060e1401880e713b6002c0a380f5044e000c1c289db0062039c9608037806e176c545831f1ae5025e2c585b10c1a131201fc13701aa003c04f826f036a089c00183850062039c005929704ca0eb4006841903060b84122925103ce11cc21b843122664ae4068803f012e0a3420841119cc6299c69a409f801e276c0da80d50062039c005826f00060e140a380f5000606d406a800f0062039c13785f70bb2002c166809f040606b204fc003070a003c073827d0222027c16441f384a6200c42940f5909608e2073c215146d035613780d5075603d400789db000600c409b81b503e6085407341f3850a07ca0ccc8ad1da23b5c76981991d7103d6001800f01aa0eac4ed8137050217dc07a821501c613541b583850a3e13b40a8c22701ff43240a791ba81eb003c09b80d50756276c1408003054503560078003070a035400680ff0d2e03d207fc0d5006204dc007800313b60aac7b4828503fe16440a881d081eb03fc1e7811d01ea3b72155c687151d0a8e018829f850a07fe1b581f3870a051c246822703fe0b3495c92ab252e07cc11c8a9908363e9c5e542818be60742073c0e301cd07fe1b585ab03fd035609b83bb03a2054400783ad13b6000c1c282811ed219ec06a84e10a3e0dac11392bc81ab0ee406a4281826e0eec0e88151001e0eb44ed83fb0062000c1c28285036a051c0ffc385059a089c0f9823901de2a6495541b580060daa0a8c5f310cd04de0018385001e04dc0ff800d0502150c6448c1f0756276c0a8800317860e1431a83ed137617240da41ff811a0ecc60f413780060e140078281053e00340a88137137618d209bc003070a0a7c006800f0502150c2398bc30c6a1b9c2e48137086e003c1408543000632240f08c1f034e00bc9bb4137801e276c0018c8903c2307c0178591186604dc290853103fd0a7e140800f11760a7c6cd867513e10a7e00780030502023460f8bc3075a276c2e488bb0c260e14293872b1ffe11ca140c00f03a20a04148c8c913e219ec141811d045d0a268db814f218d0a060e8800f05020a241e7811d0b3d0a264ed882e850307442f9863484df26ec0e8426d90962e9c5e289b904d9051e346814684db230445e42539cd21d0c732424d8d9a19b211fc361148d08e67048e0d1c2232ec3b78d7083e716ac6ed8ddf1bc635a43b78cb283c717dc09e8a06836b1474298855d00264aea0d6c9d100e106766a78edf1b5a3b8c0db8ed482c727449968a991bb9051e3478fe1150a39420a1c231025f1e9464641118c6a089c0979251252e0a3489940e7848609aa072ccc31c4a37842cb8d1c819f0f7409d408181ce271a021c36706be29f2010c1c7038a368a00ec6650ed5003e071800e802b13dc379400f801e000c00e8017004e02fc06281db002a048c29c81d10a361f94786401d80420a0c00e872d05b204da010c003003a0e14577836b02c60e140ce401d8042000c1c2800f0a02010c7b4821501ea1a0416b8729148200740268081038220642bf85750af606b44168d5f1786033c3f289bb04861c62040c08101e9010e00180e51032010c141867b035a016c4dd89f10c760a0c33d89f11376000c1c2836b044e20ac8dd404381ca00840e880430006003c2bf8819070a4ebc04a86970222223c980411191b2000c00789bb048620643f2857f070a4ebc577857505ee3dcc27b40e5801e020414182d903a21f9409d834c8103003c0e887e51f26000c11f40218006039410a802109aa016a010c0e501ea041c7b486810006003c29c85150a3613047c98111103215fc416808117863dcc27b802115390446001851b01ea145408840e5801e03940a18aa90505050e072800f0a72000c1c28117023e051c14a814307a60eb40068aef036a1bd44648618836b2f0c1c285c9033f058c0ced1b5029e43120b5c7e500b5058e0a9816320d5051e3438c3082870f2c427411197860e147c985c903c9041607c85850df6139a07cc25d01f10396007851b03a1003e001800f017e0e1c0038759018a077c2af81e510521df4494874f127d00563ac834c801f000c5e1800f1ed219ec0718015020a4d3c0724105802a038c0da4015801e3da410a867b01c60acc16b80f50006077c08f8499002a))))) (q (q (q (ReplayFast.packedGroup 6 0x4ea4007820f0c6a000c1b88c21027a17dc81992a702aa002c2c480ae80db054c101800f041e18d4001800503aa0dc409e85f72062083c61080db10664da420b92e7015a067407680811d3201b2076c10101d903961c3830e815b355c6a780b91ac10106020800505aa4d9c392811301ca02ac26b8003000a0b54020872526ce039435981d51f12044c05587e51412080c083850104da300444082030bb2096c0b1830d06d203d408e868f0cb602b47258e2719b207cc2a68e56823b1c041bb883f07ea3844355806081eb066474e40e5800a0754020872504063e24007800301c9035679c80d481cb08a401b811c81571acc13c825b1a7901060028041030e1ae405582570e4902ae00282d5151a0c42049c68f02223fca020c18703f600140c38c01000607541b882d5001e1a5c9b3810708da039434680ab03be024c02080f5036a355c55f820d1d5506d670e8dcf11fe37f20c3c00501ce061c0e58724830f001407386b302a20b5408b8d3d1aaa054a073c003001e00140ea837101cd051e29c814714c9039e7128e9901ce06d208ecc0101ca1a3408e40e5830e03920e5c6b303870b545468d55062106d67078e251bde37f4346818f8a9e09320c3c6111dc5054e392800482a34d9c002400b80163b6a09dce851cba140c761413785262ed208ed32b0a521c7c2c58ee68127077c021809281b736ec6d680db1b6503e65ff8d4317ed037e1b0835514e9024e5e48a7d1afa008404940c1806622c407b84f8801f27cc00183e5001d01563148e12801f03e409582d5023a000c09b800f00aa0304014802b018a1654206815481833e2429f86b90c260b5434b9367023e045c031822b01be03041e58441106a195c0af40c18066195c19b4063a6ce045c29f8f8906420f2c72f8bf90e490156001811d01f204ac09b800f00aa018c28686bd0c16215c51f40af9e2207d202ac6b90c260b54001805526ce4cdc4418119057e4c441c3815f04b60c3202ac53b0c26000c02a9367019e1144370406381f2003c08e81370c2604ac16a86bd00c64cdc11784730152099c8144063801e047409b861301f208bc02a86970db221f202ad36708a201540a989ad009a048a02dc01702a1003e08e813701f2018c7c4853f000602bc24382bf00b6003c08f80cf15fa0302007c53f01f23e2408e84870c26000c00a800e815f04dc07c80631f121af400181df0a4a04ec00b8027017e4c44057413b85aa4d9c08b80ff046a34f433b8211030d03fe08f818f0931018e08e81370d7a000c0318531090e14ec0ed4063823a04dc30980f905aa1af4001852301fe121c29d87c3140a136c0318387057e016c9b38113266e096c72240ff81f2000c9b3810705aa4cdc101812b11461afc40f813b109603fa09dc8a30d7e207c3da87e30f7a0ce4657413781f20b540018697036a3e241b88c01026e1ae4055813b26ce045c7a287250386072c1d681d1076102ae35c819117c202ac0e8c387001904ee600812b0ce24db434e8e18826f04dc07c81b50a02000c7c481d112d2284c6008371025604ec1088217124604a41df868b1f7e350c70941d1993204de07c81b51f1230040018371025604da0dac0f9000604ec1019367020e07445de800301f204ec1019367020e074460086bd100204ac00181b483a33004095826d03a1076e35e85011e2e1f2c1bf8c9b13be15bc48a858106da189c13885451b2907469b6865f0d3a07d44a9416b8a32148c11d415180560f547b0411d80060f9407c82d5025605440b5811d0e4a08440ed8f8900060dc460081d083b700ac2ca80b302a907469b38211022e1ae409582d50d2e072c05986f08397080c251850102560b5435e8191052a1b640aa858903ea27a20b5c11d12d204ec10b82110406047400180f902a23e241b8812b124630040b583bf265a284a0b5c50102522d8c0fa858b0a2621aa01fc117023e1a5c01983b1007d054600183e501f2000c095811d02a21ae416a9337040607440b581cb1476071447441d18d7a000c40041cb800603e416a811d02564cdc1018c01036907167c28225062505ae19c816a836b07d42c583391441067e1c383b682d714446c4415381fa24c20a8c6bd0ade326c78b8aed06fe06dc3108f80828f3acc02d4137826e4db209dc72501f1047600183e501f20b5499b82030256000c08e884b09264db434e8952823b047432f865d0d3a23a40fa411d8d7e1d4c40f87e3023904de19c8936823b28ec42580b911d104162c585b281ff04ac34587e30e02198c36986cf092613146998203067e199207cc003178503d60e781c51565039676d8e331daa3b8c5568ea2813f36dc561809f03963b22021c04301ca2f22073ce1d0c4e385a072c043047d00860108a7c81b736dc4938bc881a334d41aa8d86819f130402a4015802a242c98d80db1765027e6db8361158500de04f8036801f3d84007405588a20152061c5010eb6040a02dc1db0b0d00fe08f89dc802b0eb4207886d1292357a007c4a7050d002e6a7827117ed001ea2c822b2622001c21f80c30796357a003d4590456110a002c00f0006002c34b8007070a00fc002888f0f8619d4340800d183e27c414183ad023a148c4c340058006002c007853d000e034410a8217007e033c137805b0bea11dc4f8867b05060dac1e786770cf21b1c4648211070a) (ReplayFast.packedGroup 6 0xa7c02d81510d361b3409582cd0a02195c0a342cd86f64db2164c2d5004e0aae1c3814885431adc16a80e5951a03920c4c21f0541016e152800305561ae415282d5266e080c9b386bd053e1854141812b02a21a6c0c482a30e56149c07182bf052a07b410b854300b6040215fce310c0a3bea15cc6b905aa4cdc54693810621062635e82d5266e080c0958f89030e17f4071818902aa0e1c2db87988313077c7d18175121a06244e842ab85060a7c15582a48567044c47c42ab85aa4cdc1099367056e1ce41c3830b061e16fc11e40ad867602b2152c29f05061af415b819485471af414185fc853f0a0c35e860081ab0cec06a429d867625f214ac2d50d2e1adc54685f1146203f42db825903da1a2210fc029002e087a149c33311e90a464b38f328513001445c4283855e0a0a142c73914610a0e00289808503118445d843a84fb27446224235805a0b6c11a8d3c84df20cc5be81f484db02c431d42678ad2116a0edc03112ed07560ea81db26ed09965f8880684b728a41ad8b02801f1a343808751134a082c00742538c521cec3f0423f948a1ef211dc6f91f1d085e19c833b161d08064ad87f0830f0ce42454025804a1c940c3419d878612d2012c0251301061e01282d1004a1af40028abc804b0cec0ce8025030e08543928a1d06b62b6a012c33b004a061c0ce8725040239c409585130ce108462c58417085a250c314420186662ba20cecb9f030f06740958187000a30320cec187033a00141998c80833b06740c38211000a31020cec025030e267c338419383260d941b18a48832729741b38b98830f0ccc0c38513004a001461f418795ce0ccc0c9819d004a08041ab836515120af453487f1104a1c0c4d0818684031fc440f80050d16085c11d87f1104a1c0c40f8005040108ee15b819d000a123a0cecae7066606720f3c20b1f1506763388193800a312a0c3c0050c1d00961998ac50e4a061c11f80250256064c738869b0676095c5788ae10e1e207c4128c450fea1c0c2c681ff15a5064e5628725030e009411f823b15c60cec2888af10fa62b820c3c2af06662b14392848f158a1c940c3812b032631ac34f850b1211064e56287250256061c366868b06ee19c41f8850b02c2056c6268a5303262e320c3cac502561c9411d818714ae0ccc62a8c81033314443384187958a1c9411d823f03ce270c0cc819d0fa6061a0f3cac50e4a08ec095833303ce19c41eb801d18bd08fe56282b70e4a0af4247823f04a639c212bc33b0a162b920dec7e30379094e199812b0d7a29ac33841878666061a11fc12b047608fa121c671189508fe5718e710d36009411f819d0c0a258a11fcae30a2206d211dc515178108e6247867083533d3c0d44069894a01a2119c6cf11fd08be00289b6845b141c2ab40e781ce1bb2115c029010e3b9436d8f62844b260c14e8f0a842f293c7b28c14842b0d941ab8a1e84230d941ab8a6e84031f8c62287f90b1a1fd462381ff8c3e14ca0f9cc4f0786315a0f3c5111871079664f83310159078e2a08019023625c20edc7c5130507560eb853d0fbd01ae03580330d0e0fb427f41c389460d2c38281c283971f3c49a84a30a2a070e4348931024106de3f888070fa906d63388e70835b144457141a9900a2e3a0cfc8cb18250676288819983320d941b18a3c83332e2c1b38a50830f293c1b383651711054e2888dde82a3001419c833b164104762848bec8203044c16a86970426019c37888e71c2903ee04380bf07c103d684d909d0ad2420a076c02900561652073c0050d2e1bda06fc0ad16b614245b740db9afa36dc1ff8d98809f013c36340d5961e2c5c3348b10817312745a840b38942206a057c7e7266e084c5d140ad8a26142c5a9400f8da21b4c5d440079b0e0d845534005800a003c0034093823e2b1a038c543135d001e003822d0009010606f8a7d06b6341a003c007000a220434b800701261ac40568315000601042a187e51912307c00282d50e4a27c40ea82030952176412d8311061a0da405987110b1216ac11382cd00e206b423d8d1504e22f52056c153000a02b400380930d62070a056c00703f6024a055c51b26c9024e0038187000a0b549b38725022602aa036c96b2635001e0038005001f1ae439282d50006095c169400780da0104003800f000600140ea93670e4a041c20e8203015a02bc29880370126035473540af8c264d9c089872505aa220c12b86751a7902b610780ad1dee36ec6b08c031dbe3bc474c836d035102b60568bc91b5a36fc6d98d071b6e02e413883d91a8102b610780af015a036c0738eef1dce3a641b686ca81cf02e43f087eb25ce10040db84cb1809036e10780af015a3cd41b689cf1f0a09c477340ad9aae02b42ed87c8815f353c76a8bf7054a3b6a049cc2101f501b60208c7d000f001c073800500c70b54001800b951a067a003c00b000a07540078003000e4ea4392806d04b6018c04680c5003e0e1c50c893b12b2283c31e862e80c70014020848300c501b600286b905aa005600182d2800f05440a98217000a075400580410a7e184c0018007090e2bf400a8442800f14fc00281d5001e000c0ef81030a4a001c2ae801324720574873400b800600140ea8371001e308431a820f2752002c0498153040620cc9b4841725ce067409e80ec801700140ea82d500da)) (q (ReplayFast.packedGroup 6 0x238c2b388e080b70074002803b051604ac1498f450ce1007602d8003003a01b407e805b0a0209cc346833302c2056c2888a5118a6083460b401d81fa016c01d812b003a02b419d80fe803b01b401d80c1066604ac00e40c180da016c07e803b0d7a09cc15d80c903aa25ac3f985590a4501b602d80fd00761a5429c80c10a0209cc094821b004a01a40a386b9094624d43e781c30912259c09080f709ea13ec188806d0dae172a0a3c33304ad04a607e805b01821404139868d00ae0ccc0b0815b0a16294c630820d1831030607e805b007604ac19d80c1015a03fe2aa81b4815b04ac12083691ce202b4760872281830ccc07e805b007604ac34680ff00ae123c3388c6b0182309a07fc12b057a09cc28a870f1802207c3808c450cde1bac11740fd80b6000c01f401d84720f5c62f8193003901de60b8c1b0f4e055c22a403f807e0ccc2898c3e807f00ec01f8333170d00fe01f833302561fc441383f9103a4b9c40f805b071a00ec179867107b606a460d88cd119e3ed422a84590a9207340d88723055a01da01fc03b0cde00fa06ac2371461030e5fe8c44807f04ac01f824281831a7c7bb40ad81d6032424282c680f71a34137405b807604ac4c0800502a201ec19c833b1436016c0cc8b1080b700ec4c0800500f60cec50d833900b604ac0568191077e350c58d40ad80760ce44c08005067601ec50d81510d361b340958777162501ee4c08151000a04ac7c49367020e0ce419d8b11162a1444100405b930205443668005007604ac02d8187067201ec40f87f10676144c58b407b8d1a0cec7e18ace80b726040a8800502563e249b3810706723c8c3f8881f0f6a0cec58887a51629015e35c89350f9e048416e8135062208dc0e540118fc6114c5578010807f0d8c0f3403b80ae000c01f803b00ae001403d8057007e1c9400280270256016c9b38053017e4f0c0af81470d3600ec1018697042e02b409182bf0baa054c7898f1d062e36a2056c057000a00ec01f872505aa009c1c3862b27021adc164802b0cb101ee3e182ca807f015c001803f00ae1c94109820326ce014c16a869700b604ac0a880e302be01ec22b8589098a0f2441287f106723c7203dc6bd02d500fe02b872526ce014c109892305aa04ac02d803b01c6057c00181510d9a3e2400281870a72080c03d8501025200fc1df86b9265a0d6c608403b80ae000c02b81510d9a1a6c01d86db015a009c64480c30be102b602b80050076185c36d86d702a21c94109820326ce0b540608f8900f6140405686b9007d00ee02b872526ce014c00286970076009c043808d070e0b2c00680d501fa14fc44d40fd8e6610fa06ac03b00ae00140a8869b0d9a04ac061833901a9030e0958f891e8a0b3201dc0570e4a016c095803b1f12030423980bb02bd030602b81510d361c9410180050256030c10b403b80ae054434d86bd0e4a084c101936700a60b5402d812b018200ec0918a8d08a203f407f888506d21cac29387230a8a16a207fc1df0d7a14c42908e31121a48ea01dc41903be1af4392821304064d9c02982d50d2e04ac2578ba301fe0f2c2808e31121a3ee491480e30a4a424c26786b900760ed4418922d246a0e843c983c68183015c0a8869b0e4a080c002812b042e0304061ccd1057d030602b800502a21b34392820305aa016c095807b015a038c0af81550b120dec0fa407b8d3604ac7188a7b1f15015e0958981056e015c061829d00f609cc28080c080f7030c03d8ae313020adc14e812b1ce2219428886ea80f7016c4c082b701860a7402b812b10ca01ec30b802504061ef473887e318e101ee4328695056e0a742cc8e7102be3e0c0ec807a81870abc4c0405793020abc02b81ad056e0a7409580c183b639c202bc981055e015c7388541056e0a7409586bd10ca163430f86eb1186030c0de880a80af260415780c100ae06b409581d11ce1030630b829b0049015e4c082af03121a5402d8981056e0abc14e82b5036e1adc0958e710d36078c2518057004a14fc03d815f1242219437583250c3e140442184f3068a01a438285450181015e35b812b0b42015c28081da83c7260415b82af053a04ac0f281db8dd621920e8c67103c6067a0dbc981056e04ac157829d04fe1a740db81ad0d7e209438188c30c4239c20dbc981055e09fc2c582b7053a074409586bd0a8239c431088c3101620343f18821098e06dc1df80c283a307444c082b702560094157829d04fe39c42c586211186202c40687e31042131c0db83bf0a0207943ab81ac83a3260415b8283055e080c095829d03b6087c13f82650a0207940d686b90946150438281d11ce10a0e4c082b7055e080c095829d0b4209fc132850103ca1ae40d680578d2a0d2c1c084a30db2015c4cb427f867617b20f1c331042907464b381c4814302840f1405b854a000c02d41478676227a03fc53d03ae0a6447d405b854a0b5402d807f053e18540a3802b011a0e1c3e183b7001a19644418a8c828f1af4141805b054a01fc2fe829f0e4a084c10c81510d36080c9b3812b0132051c29e811317b2234c1f681d1090e23e20e8c3cf042e30cc15f8ce30df609fa0a3c2d50015026630a8725042606441cf809903a101fe15286bd0d2e016c14f861501c6051c7c4807f1e15051e15182a50d7a1c949b381470a46146414a4147854a) (q (ReplayFast.packedGroup 6 0x14025872b1239006631480190209000600489bb1102003c9b28501110217644dd804718020024002868d0a8600044198417007e274402a403f85ca27fc6228b87124e311a011cc4518b6315c4938b8a8003176431a869318020014122868d05e620cc3808023085a20fc01f83c5078208c43338661093e089c0fa8187025227fc36e84d30b66000403a404782c20af4023404b98ba34d46038be8808f0584157800902c2007400280470a4e30847de81250e56022c08893a922c1011e00289bb11024d942ec82af008e21842d383e7124e2a8a023c50118021a341bb883326d20de41fa8771287a100401f87a51a2230f46fc8bd103162a1a01fcc39007701ec1058bcc80471a342958d431f7e3962007c5d9000a003c40580c101e21dfc06180ac80330b9419340098012220400c860303f61acc4dd86950ae204e439c9341004500660b083970031008e1a6802302ea055c0b740198032002201cc1392682008a019d15b02b24272012c02502ba055c82e4025a2ae056484840199102097c0fd81908013058415e8161003a014400c8025000a0064004853f038614042fb813d0d72308434a838d0d1a0bcc107863506ee40cc1fc859d02fe484401c8d4301de27441df83fb04061bfc335812102aa013402380b704d60c0c01940399d923bd43bc9373158500ce610868d0e0220fc419842d041e04f42fb86352066128c34a8005033a06e401d8039254e1bfc0268053141a44e492d828d17690096002801d18421a344198701082e20fc04040198012006425182370d6e1a54157811b004a28c47bc868105b60b7403583cd110e013414085d707de2f4a012cc210d1a1c044058019094608dc35b8005026a0c1401286ff07be0484231804d00a613b413582810bb2175c0cc858903ea3b64322861f1c39009611b8005077e0f340128ac70bb205cc9be40198d6e08d411b853f0a4a01a400c89230066035407b4009813e0abc0818009091a128c610868d26d20ea4380883f046e1adc002804b01661b6408d836901ce34247bc874901d2015c2ec8e05031a3474787861b007d03a632f858d0ef24d4a073c3690d2a128c490823700963084346936907521c0441f80050e22162402b85d91c0a063468e803f0c36101427683ef070208843a0403f807e34fc79a82711e55015e610868d26d20ea4380880b033200940fa80571db22ffc0ff8be2816718642518695000a0a1c06a8121008e07ac36e404b800a0efc11d80250bb2012a01fc4cd1e6a00fa028c01d18421a540b080050d1a0bcc4198701082e10b441f8051028e083c31a80810d72128c0dd813d0bee40cc2ce93770bee04f431a820f071a48441578039841e18d48198005048a06740dc80e70e164a9c92d834900723c142c78d5c8103083c0748ef519263a3c75b8eef01021ef417180b2828f15040ca86b70a8208d4292814680a30074028809e833b301477a8ef7124e3bba028c01d02c2040c00482af091a08dc35b85410d2a18640ce80511eb60c42028c4a30d2a4e4409a830500a21bbc0f582bb0aed067630c82370d6e0c34340834080770efc01d411b87324cc45e940518a82046c0288faa82071574009848d0012040c29292d883233c7c66440a38fca1acc44089bb0d26090415d82af04be180c5e9898303aa120405187f308ca11a42e88f0b032210dc0ce8f79152a0c420cec69302724d043884189800a06243e7893501aa04820cccc051dea2b24649812b1ac9063e15e82af2752260c5e9818f12d61fcc7d684690332083c09e85f7254e0be470e41998d6e08dc2eb8683092e244421b84fc832b08dc25181bb0d2a001415d9311033224840ca8146833319f42e893390331065625181bb0d2a24840ca81a1122226441f683bd033322ec4e44195894606ec35c877505221f420c9c55d00264b7a0c7c2bb03a9062628a82730395058614488bf14120014346889702c23004113878c830f1a043598a090f3a088c130830c82a3187c0a8416b94121acc00286df02d635bc3468c0102d61c0441f8187031235ac5828d74830f1c043e08187031e21bc6cb86a5094232844e9416b98021a341958c4513c24d8c0b58c7518c6187c352824c83231acc34986830d0e0dd20b0c5db02c1063e634832b1b210626625832b1af5061e648832b1b7905ae63b832b1b49056e0ad8c3682c3310c1958d7282b70cac6b341539c5606720a8c6a5031d051e0348975079a046c15840f78dfa0f4c14b40d585ba03dc06a401980321c143438d3c81671aa4059412b841608fa07ec80b01f9043e0878b9706b23092087c36306ae2ed2045c68d06f2100c6248d1d17ba2a44105810f037d01ae019806b07da022a094cbdf0416312a07fc54b10260cb207ec6210c8903e6352854b0d9a33844e940c99c760f0c73540c3934219143108dd081831a346008fbf17ae2ff462140ad9b920f0c6ed403b827a00ea04fc635091a04f42fb820f00124b72036cc21139a027a02dca911bfa05b468e40259a86009407c403b8d1a00ec7df8bfa80af082c624403f899a15f477a403b8d1a2ff47df8c84804b3084061401d8d7a00ec00e8029002e02fc02b821d0e4a065401f87a9004a1f0c163405780ae00ec00e8005051604ac14986710666144446e405780b6007400286bd04ee1ea43468057008a0a4c199885111a2) (ReplayFast.packedGroup 6 0x3e240fd8335180235ec6b5837117ea29e2040c8810bde17640008b0d120e30041318b2e80f7003c040800f00022cac58681cf18022cdc568835f1ede1e3c03d839481170cd46b74081866a35dc6bd8bb9125e35d203dc36d15fd01de19a832f170901a6007803f80d20cd401f806880eb0cac5864069800201664778b0c80af015c19a832f1859015e574832b162d015619a832f1495013619a803f865e30a201ac2030e4a003c0008383066a2802019c8d9003308f43ca8d3c801f000c9b288810002086c0078033269a00d430186530cae012c0fd804d00ca05e46cd8019007d013600093651102180c3298657009607ec10d8a0102f2366c02b404b8436147c2ae834102ea07ac0bc826703ed00d64408033269a003c000821b26ca038401a81fb009601940bc8d9b00321d9c03540198bb2140403284e909da193432b893d08de0fec1978c450032029c3f087e914060ea41fa83f90d3214dc03b8c3e809700d40fd93651102000407081c11802086c28085d90c6601540bc8d9b02c500d69b28881000203849a6821b0bb2147c01a804b08b627541038209172631145c686a30c4e08444208944806b147c070821b006a012e0bc8653068100d631981c11802140402a4033801e000410d88810bb24d941c686930066012c1cc8603016218e416380eb01ba00d44898065007e05e426781830a0213a427681a3060e008c226810700a20924023858901ae06cc2b484c50e8a1fa43f5930f07ea10042a887a517ca34bc1478e4c806b000416380dd01d622049b286030436244c26785fb0b46013401f813509d213b40d18127006a01640ae80f51655016690d908301a6485a026c001140100fe01f9083029e45ea025c00f000222049b286b3009a17ec0e980b10ece54bc3cc804a80ab2b7c02a8924809b4d9428f8033801e00042a08033058e037402681a68067000400781fb006501369bb8115035500ce0e987670099003e00088810bb2123c30183a7001e00ec02c8069006501ae359869303f20c2a02cc48f140201aa01dc8810ca64d94301800104361a4c01d817900b216b41a6405980022204301821b007605e40fd934d00b100ee0fd88810cae4d349b28603091e140422d8919038e01d41a684bf10d22d7c0678e5f05da00ea03ac45b1232071c0ba80598d661a4c01c400f8002220430183a7001e0164034848f0bb200ca034c12508b624641038251038e169c8274059801e00044409365091e14042ec81fb180201a4019c32f04f9003e1d3888126ca1a4c0078001024a23dc0588603091e086c2ec85fb0a3e28040bc834d026a13b41cc8639060e008c39b81af0b12037402c83bf0f15003e00080b111024d94301850103f6158400793b7058e037401987390121003e000800e80d3116c48c81c700d100ce2ae821b0065003e22d8919038e003a035c9d1166101a6346845b13aa081c10489d31719003e22d848f0ec2003c2a3854916b901961038209170d015e1e788c5242a057484b40558d1a116c43a876080a32b5484e4033830a00cc5158a350a9228a2016c6b3005a08f40c8402d805a0b6c0a4404d832202c4a97404b8ece074c185873d1b71011e909824b210500fe0a5815d20c900ee346845b09ee00ec1038209171100ee5a084dd1671008e2728710801f3004346936108b5002644085fb0003001400e8001001209dc49d8a0f055e1634478801f0e8e231c3b9812b020e043443b827513610026000800500120a2c15780228013000405f801700124c44002802b004e1acc9a7851b07aa049c06287e502ee0d342bf819701990026007803b070e002201dc00f141200040138005002e02fc0f0875d024203140468087005600a441e8495007e0f543d0843b007500fe0078001018a05ac2af894c807701940ad400f9412000406280bf004e005c00289bb26ca4c4400787a90fca146c09081770f42031431b8227228e053c82f400f855e00044ca8001141226ec440800500761d741cb825f032207ec40a800e8077000400b80051412011405f801f004e1a3409081dd029a261430f878c801308dc17f85f306163c7c42e87868003001400080091311008e002898880130abc00440198c5207cc26440098002001426c400182c20af40b08001000a007434680090032075c120853d055e0da4610936906f250f41d484010046041c06581a5011e059402682e5137e04da011cc21055e1a34002936907520134610868d10661dc41bb83f51a3a09cc28082af037e082c5f7818f0f4a2fa200cc161055e0024002801d0d1a30849b483a9009a006442a8109159229d45618347148d006600e80050012006461080228033002400e816100023084346800526d20ea441987710312006401f8c45191e00ec649403f84162eda01dc3471849008e34688330ee2022c025401997de30845238c05176a159c5f54009800205840518161055e00040b093650a3622042ec89bb071a001400e868d00120f5c43083e70d9a3dbc31086a310661fbc3b68417003100269b2851b0a0222042ec87e5137600146008023128200246f58a6d1875008e01d8022801325045e7400182c20af400082af02c100060048005003a1a34600800126d20ea401f8047021a01366228c8f192630941a38b96808f04447358e671a82398a01fcc010d1a20cc3b8837707ea)))) (q (q (ReplayFast.packedGroup 6 0x3b4011403f83f600ee00186b3059100ae01f804d00561acc9a780090f5200fc28d808f009d00ae01f80010012087c05f80172786021c01380890076049c01581e101f601540c2825101b100ae004803b007e220402c82b7008a0a2c32b8065011a005c01583d5010e10ec00f816280b30024046803b002e00ac1ea8087017e031424a843b0002009c093803f043e016411581dd065e03ca02cc009000215ca027c32f11b900ee0fd8001001200ec47980bf002e4f0c062808d01121acc0bb855b0b360b2c13c85ef070e01aa01dc0010012009c01486b3110207ec02782b70bde08f40c88d3d0d02194c3b383410075013e004800100d215ca01fc0090002222a004c6b3001209e49a7851b0fca000401f85ef0066013c02c80750fca0004359934f0a3609e42f780330a0202e403b832f187901de1978b871886312c61d87890d46153c3f087e90f7e0fd44ce84de80b3000435980090fca4d3c28d8279007e17bc019804f065e30e2019c2d500664d9c00c82130e49013e0048001007e013c02c86b3269e0adc280863314022ca456f8aff059e0b9a027c6b3269e146c0008b24807f1acc00482790bb24d3c28d85010fca022c01f800326ce041c3928203009e01ec3dc83c900ed01ee097888880ef1ef462c404f800602da01fc009011601dc359934f0a36140413c87e50d26000403d803f12ae013c4c182250c0602941e7877f0301013e05c886109661ecc9a5832f18de31a46488c230552296a01fc0090fca022c000804f11e60204346803f1312054462c404f8012022c03b807b0d664d3c28d82790d26023c4c182250c0602940278179079e082454b81808173127424d832f18c1023e60086b3269e14043f280bd065e067a03dc0090d664d3c28d82790fca1a4c346807b0172260c1128603014a013c0bc8209187101de359934f0002146c3f2807705aa023a03bc001018603044ab808100ee24bc62c407b865e01ea061c6b3269e146c28087e51802123c34680b9017b1a341bb83f50216050a05ccc01017a02e41978c5e817b0cbc62940b9865e294460b856718a1022e00486b3269e09e400085d90a361f940458725040602e405e8b4a817302e444487b907921ef459840bd80022d243de87e31016191430f8b4e811f00d45e3408b8012000405e808b00b21acc9a7851b04f21a4c4c182250c06029446283cf0301022e000805900121acc9a7851b0a021f940008c010d1a022c0478b67146a2bd458581fd0e7e05b43d981c1287a23ac1cc408f81721a34047821504b62b9450e856715b502f600080bd00b2030664e8982817b0004359934f0a3614043f285550d1a23dc04580b9011f288c118408b91ee2d145138b431602159c5a740578b720e442e3403f98760ca46b54009807e000c047808b011e015c01f93670e4a000c1018107001222042f785d9017a0cd462c8d6d0f7a240c3d340bd866a360c6c28d891afe255435187bd0a923c6a007c38f04a50026007803f00ae023c48986b3001209e4392821304324d9c45884cf01c6000c17982a111a600f43ff839b07da0724127817d0162168c1f1879b273a07a40bd85bb0446316430f83351af502de19a8d6881671acc3eb40b1866a35da047c0011656000401f87250006080c04788810bb217bc47b8b0d165e2cdc2c5862903ea1f841c792e704a626ac565408f801e00fc000805700062c3404786b304f24d9c3928219042622c407185fb0542234c3ff81cf02ea20ec46b819b272e0252047d367020e2cdc0e78b250b8e2c9a038c07102ae052c0a0862480e3126c2b686310fb60514213403f807e003c15b807080f70cd4615407180ae003c000807b065e312c62393650a0222042ec808f1872067c05883bf078601c461b40b187fa31c462240719c2a02942a180bd00e2102c46b8c8a811f1b343468373064a311203dcb2b15be2cdc04786cd0d1a0ddc1fa8b2519a62ca202bc00f0002015c16a9367015e00c403d82d50d6622040fd85ef003101ee02b8f890006077c00780e30d260b5405786b326ce1c941018031000201ec21e8fa302ea093c13c81fb0ad624340be85d90aba27441a181f7072633e203dc6b30bf637dc00c4057801e01ec02b8075856e013202bc00103f61acc13c85ef056e02040508057269e140403a8add15ca2b6c0e7834e80eb000403a40ad9956170c35186a518cd028635186a516ad01ee007800100d201ec040c081065e0cd461a408199f62c8203dc00f00d2000402b804d0d661b7c00081fb0d1a01ec56f835d161901ee366837726d201d41fc92e715ba03fc572406980f6000444085d926ca1404034832f188d01ee00088810bb24d94280806900f60cbc625407b800222042ec93650a0201a403d832f187d01ee00088810bb24d9428081fb00d201ec1978c3b0d4a152c6d78c4480f71a34104807b0102185c66389e10c8d02062ae8cab033e0d04050808080f701ec61d406983f61a340348b8116da2d64583807a80d32cdc56f868d00d2023e1ab8afe810301e40fb407b8a961a9436689d30c961822034c6cd0e0231c4598403385aa00d401982ef11264e0469e403585aa1c949b38119022601cc69e400f806a003c03d80810116003c0348001011e0b545e382d50d661c949b38119014f01cc169408f801e00d4034807b01021acc9a785010d1a) (q (ReplayFast.packedGroup 6 0x16400982b30202121c00d40138026008200cd36700fe1c92007c0070d6e008c16a804d01ca008c007872505aa001c9b3828504b2002400e8697015e10f402d8fa2801f008c16a8001001e2f1a009c153009d003e003802305aa00049b38725050a047c039400780460b5400080070006004c39293670226046400c8213047a003a00cc6b900460b5400080a680270004011800705720004011800b000e000c004801d0032026439285e30406004a00cc00b000e24d4000802300061ae416a80a70e49001e005800900461a5c000801d009a001c7c4872526ce00cc10181070cea009c2f180750baa223c00c8064804f004c2ea888f00ca006402c804f0042279c5d789b880430cd46c34019963e2dec5a68b3f06be279a003c04d0016002400080550bca002400e80231842041c16a869700021a3401087250406084c00c867500261854447839f153e009c02c804f0f7a22cc1e4800706e5009e0358080802701b4107801319ae0162010c009003a008c61082d50d2e000402182c50e4a080c0298893101e516c03981f11a7a19d4447808100b217f47a982c305e2026a009cb831ee22de2007c3870c55002e01180270e4a084c10c9367002622c401d804d05aa1a5c007802b0bb2002c089806711a6271443f89d90532193c1c380948017008401182d500260134005402b8042008c16a8013004e1c9410c86970426003c9b388b1001200ac08989c5017602a2015c0230e4a080c004804d00020074017805900822742010c02305aa004c01387250432003c9b38009009a000400e8f8900d2077c03c817507120cd4010400f80461c949b380130406041c02680090002007401585e5099e003c02c87bd0fd20fd43f083a913a2034419a8da31b7e36cc28787a70d46189c4f589b9025a025a007cc21163e2e0c5bc8b7b0b16189c00781f48057008c0138725042608649b3801311621ae41018009009a0b5434b8001003a3e242fe80790bca057c3448589005500be03589d116f500ae610804103e9004e01586b70046009c392821326ce041c02682d500121a5c000801d050a096400985210a6201ec0f6802f04aa00dc08981010de208a4867403783be2a3413d402f80120074011802726ce1c94109802b0026148416a828504b214c40f68001009a041c03d8219040600ec017806f009e00fc4dc8de0805f1c9416a81df151a0a5401740139f12004a015c04d006e008c9b381070012000400e807500563e2403d402b80ea2d6c06f8b1f16de00ac346806b01f100fe77a8e631d1236dc02b8ec8806f008c0138725042608641019367020e00ec02682d50012000400e80190cea00dc290853100f60114037804f184200fc0688335096e162c6d9406f8d2e150c1598433032501160119367020e1c94101801d001230840208044806f0004011804d001200747c4803680d72c7c1b08a32806f3084020803700d5013e19a8d7c806f1a340384027806e013401182d50002013c40780270d7201bc9b3806703de0b4a037c04d009e002400e8043040600040328c210d1a0de42009369287a01dc19a806e80ef2c7c5c18a3316122dec1a88b6480eb177c0434027803a0004004802300ea3e249b380350a62041c35b807b0056177c1f98ec3004e397203ac00111260074004802305aa010c03a85df00ee1adc6a98d3c80ef1a3401583f31b663b0c28480f880df341c1478db680cb01bc56b40378012008c02682d50002007403b86b900ca1c949b38203023201cc1868369184200dc4e8875103ea3bd441f80e880cb01340048001003a013c101804313a20192043c3351b6502061318b78807f07d4333858b007d01de00480230002007403b8f890e4a4d9c01a8203020e1adc6108037008901ee5b78b1f17062d3402b8b5a80ef0024000801d0d1a010c03a8c2100e101d602183890d1a2dbc5c180df09ba2d6a038c3351b4636fc6c980210a12274a037c335179101ae1c48b6f163e2e0c05080df16b60d3c584403b809a008c16a80090d2e000400e803b00d61c949b3805300da01bc01e80710bb2178c2f4887f0e12393c5b78b8316ca517c12c854903ed01c616a86970e4a1ae401e82031f1201c472780bb003501c62fc8635041e40cc03e83b1258e24cc0e280c880df01cc35c82d280db36ec19a8b7e80d70024000887300760024011804d00020074035936700da0a84392805305aa045c563860100f2057a036c72526ce014c2fc82b900f2027c0af83a280d7013400082c480d3045c049403b80120004439803a80271c9416a828504b21a5c24c855d002607dc21e403b809a008c16a8009000200740358f890e4a4d9c29085310406041c03482c5007a00ec35b828504b21574009819303ee16ec08088e725c2031c969861f01b60cd45bd406b80460134004801d00821c941019367020e1a344e8806c80d33bdc6dd8ecb1cce015c745406596f6016619a8db680ab4d9c011404f8e4a008a026c0030045011634681f51066199c2c587b71cba04ec259403f80de08c472e403b9f1214c429085f9032500ae5c185df1ddd009e24d86a50a9601c2011c009003a008c1978c4880470024000801d1669002600480270d66000401582d50006008c3f282aa804700fc01380170e4a4d9c091888100060b54359869319120b2c36c934f0bde00ec3a58e450622) (ReplayFast.packedGroup 5 0x31e200ecd4b1b01006e0008013000e02ac4a54013800e004c3f2801a8027001c000801314ae028c08740138002310400e8001003e3a040098e5500431b34512401f800e00049b285010926028c4118dd9128237a200ec007000202ac7074015802a2dd2003c00109a2001c00dc0011c1d005e00089a2802b0cbc63f401386663b8a007c001129d0036632832b1b15001e0008d250002001c4dd88fc80170cbc62040078016001c504821a8017004c0038a0926ca220400080151542124c005839906d2194c32b86030096145c0048701107e007a005d397000e4d94009801b0a3e282407080011542005400e800f00160c2c27480171c2215246fa400ba6ca2204042823d00620b6c176800d00150076440864d03a6282407086b30002366c340800d02ce088c9d4830f10b622340be939103ee05a42a483491aa1006e9b28517272e28240164013800e000400e8009024a28243b28369002a295c44083a70c06004c010801b038e2aec55b8717157100864408603060e0d3200ec00714121d941b48001002a295c9b285010a2e004c1978c8114aa071c056401b808e091c1289084800f02cc9b280011542124c0038517003a220412f8bd326ca145c28085d900020e6478f8a5906160e9c34084e909da0704004849315421a4c41987b70036150c36e80211c9631cc748849d14ed008631a854309260dcc38188330f6e2254238846f085e25c40838061044e191200dc01b1c0100761b4800926d24b9c00e801f9c2237d44d58e08803b3afc75d86ab1d71006e1bb83f926c2225445085491dc2017c71a40079102097c1348191272e001c48985411102097c0c8939704d215740488019a7221ce40d2400780024d94280855d000e20a439c8024802f014456a8578802b31cc1978b6880272ddc5758b731c922dc2007cb7715d62dcc5b88b6116761a44119400b8d661a4c277830e80131a3c3488c54800f19cc4f08abb02122aec6a88ebf1d4a3a0c0e384148003007400080090046001c3928203003e00a400b821d141e1ef43f1880b143222740058a15056e0cd44ac400b803e187c32240078016008c16a80090d2e000400e8007001e004c7c4872526ce044c00a803d0426393c03f824f26ee02ec0be8169070e0274006816708160eb47cd8ee9030100569b381190e4a1adc16a80730029004e00780070016008c00480010026018c9b382d512ba516c00180990035004e00780070016008c16a8001178e1adc16a87cf12ba128c49a851528b61c94407807309ea1742007c0070d6e002c01182d50012000400e800f1f121c949b38119006a080c1098107050a096454f8019166a))) (q (ReplayFast.packedGroup 4 0x14098400d8c421a9c97383a50d560bd408240058002003400288db15f1003618f8001000a236c586400b8016000c006400b801a0014005400d988e000418c8cc0801702c459940098016002461d400b80020c6465a40098002001459380031ad60c7465a40079816082c5ce4001800e00044bc4007800e001400080031a2d001e003800111f9001e00380011a49001e157800700021342003c009000e000400587e50029002e0068009001e000400a8007000202ac9a68aa10926030400b800b16aa08b4516400d8012003c00480130002003400a88810ca6001c00c82c103a9006600380ab11021acc34980011046049400c860302de00e41a64019a6ca1a4c070857b1f39003600480130002383c3098007090e14ec20c863f0aca220400d81d7048200346cd893d0c9a180c9d4801925fe05d409f81eb02e205f4222805d054e020c23e401b800e02ac30984870a760004411812500361f7475981331216237c57e401b8d26184c29d80e11f39005e5a3832f18a9004e00085fb110217ec10d8c7f17ee2dd44398ed51dc63b7c102862104da496a006c0b504ba3c042d240098026001c00080090fca31fc3f2801680130004009801b0012005c63f4009800200243598a0904f222fc006801d0bb2384400089ed175a1b34380802101fa) (q (ReplayFast.packedGroup 3 0xc0008ac51891001e00280030002001c00489bb1a6d002600280070012002c00185d91882000c6258c430c4200040068c0a800f0014005800300020cbc18c8af9137632f465d8cc5055e001c02440098002002c364881104f2140433c86750d6200240078013107e21143da83f90632004423b879f196500460008319198a1a4c4178cb90a9604741fb8a61196201f42a08b9d1516004465d4013801e001400582790d6200244088003000230041978319198a32f457c86ab19ba0da465c82af048211dc530848f045a32ca007c0050006002c62080030002302c6258811188618842ed800d801a202432240058002) (ReplayFast.packedGroup 1 0x1200140018001000e2ac415e8af88013001400183190646001c15e8ade800f001c0048333000221c2004c007000a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38889 : (runProg 6 (evenMask 217) (s38889,get4 s38889 0) p38889).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.H2 := by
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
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
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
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
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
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
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z552 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z556 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z558 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z562 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z565 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z612 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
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
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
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
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1034 := (m.upC 20 0 [22, 16, 28] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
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
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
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
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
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
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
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
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2563 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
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
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2732 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2933 := (m.upC 56 0 [57, 58] (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2950 := (m.upC 56 1 [57, 60] (by decide))
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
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
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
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
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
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
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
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
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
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
  have Z3918 := (m.poolC true [28] [2, 4] 0 1 (by decide))
  have Z3927 := (m.poolC true [35] [2, 4] 1 0 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4110 := (m.poolC true [13, 55] [2] 1 0 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4132 := (m.poolC true [19, 26] [4] 0 1 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4140 := (m.poolC true [19, 31] [4] 0 1 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4148 := (m.poolC true [19, 37] [4] 0 1 (by decide))
  have Z4156 := (m.poolC true [19, 42] [4] 0 1 (by decide))
  have Z4160 := (m.poolC true [19, 44] [4] 0 1 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4174 := (m.poolC true [19, 52] [2] 1 0 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4180 := (m.poolC true [19, 55] [4] 0 1 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4188 := (m.poolC true [19, 62] [4] 0 1 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4205 := (m.poolC true [21, 35] [2] 0 0 (by decide))
  have Z4207 := (m.poolC true [21, 35] [4] 0 0 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4257 := (m.poolC true [25, 28] [2] 0 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4268 := (m.poolC true [25, 35] [4] 0 1 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4280 := (m.poolC true [25, 42] [4] 0 1 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [4] 0 1 (by decide))
  have Z4313 := (m.poolC true [26, 28] [2] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4324 := (m.poolC true [26, 35] [4] 0 1 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4354 := (m.poolC true [26, 52] [2] 1 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [4] 0 1 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4393 := (m.poolC true [28, 47] [2] 0 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4402 := (m.poolC true [28, 50] [2] 1 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4405 := (m.poolC true [28, 52] [2] 0 0 (by decide))
  have Z4406 := (m.poolC true [28, 52] [2] 1 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4423 := (m.poolC true [31, 35] [4] 0 0 (by decide))
  have Z4424 := (m.poolC true [31, 35] [4] 0 1 (by decide))
  have Z4428 := (m.poolC true [31, 37] [4] 0 1 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4436 := (m.poolC true [31, 42] [4] 0 1 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4468 := (m.poolC true [31, 62] [4] 0 1 (by decide))
  have Z4471 := (m.poolC true [35, 37] [4] 0 0 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4475 := (m.poolC true [35, 41] [4] 0 0 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4480 := (m.poolC true [35, 42] [4] 0 1 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4487 := (m.poolC true [35, 47] [4] 0 0 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4491 := (m.poolC true [35, 49] [4] 0 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4495 := (m.poolC true [35, 50] [4] 0 0 (by decide))
  have Z4496 := (m.poolC true [35, 50] [4] 0 1 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4499 := (m.poolC true [35, 52] [4] 0 0 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4503 := (m.poolC true [35, 55] [4] 0 0 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4511 := (m.poolC true [35, 62] [4] 0 0 (by decide))
  have Z4512 := (m.poolC true [35, 62] [4] 0 1 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4552 := (m.poolC true [37, 62] [4] 0 1 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4563 := (m.poolC true [41, 47] [4] 0 0 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4588 := (m.poolC true [41, 62] [4] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4608 := (m.poolC true [42, 52] [4] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [4] 0 1 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4633 := (m.poolC true [44, 52] [2] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [4] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [4] 0 1 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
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
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [57, 60] 0 1 (by decide))
  have Z5878 := (m.poolC false [5] [57, 60] 0 1 (by decide))
  have Z5890 := (m.poolC false [12] [57, 60] 0 1 (by decide))
  have Z5894 := (m.poolC false [15] [57, 60] 0 1 (by decide))
  have Z5898 := (m.poolC false [17] [57, 60] 0 1 (by decide))
  have Z5902 := (m.poolC false [18] [57, 60] 0 1 (by decide))
  have Z5906 := (m.poolC false [20] [57, 60] 0 1 (by decide))
  have Z5918 := (m.poolC false [30] [57, 60] 0 1 (by decide))
  have Z5926 := (m.poolC false [34] [57, 60] 0 1 (by decide))
  have Z5930 := (m.poolC false [36] [57, 60] 0 1 (by decide))
  have Z5934 := (m.poolC false [39] [57, 60] 0 1 (by decide))
  have Z5942 := (m.poolC false [46] [57, 60] 0 1 (by decide))
  have Z5950 := (m.poolC false [54] [57, 60] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6005 := (m.poolC false [3, 36] [57] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 36] [60] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6041 := (m.poolC false [5, 15] [57] 0 0 (by decide))
  have Z6043 := (m.poolC false [5, 15] [60] 0 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6103 := (m.poolC false [9, 10] [60] 0 0 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6207 := (m.poolC false [10, 34] [60] 0 0 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6245 := (m.poolC false [12, 20] [57] 0 0 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6336 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6457 := (m.poolC false [20, 30] [57] 0 0 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6489 := (m.poolC false [20, 54] [57] 0 0 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6684 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6709 := (m.poolC false [51, 54] [57] 0 0 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 30, 54] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 54] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [10, 17, 30] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 20, 30] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 20, 39] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 20, 46] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 20, 54] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 54] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 54] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [12, 18, 39] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [12, 30, 34] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 54] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 36, 46] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 36, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 36, 54] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 54] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 30] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 20, 39] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 20, 46] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 33, 46] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 36, 46] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 30, 34] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 36] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 36, 46] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 54] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h12 h28 h36 h46 h54 h64 h76 h79 h87 h88 h93 h94 h100 h109 h114 h117 h127 h128
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u24 := (R u88 Z1182 88)
  have u92 := (R u28 Z1394 28)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have good : Claims4 f s38889 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3821,Z6592,(R u1 Z4 1)⟩,⟨Z859,Z4702,Z7371,Z859⟩,⟨Z1885,(R (R Z5309 u117 117) u127 127),Z1885,Z1885⟩,⟨(R (R Z2718 u100 100) u114 114),(R (R (R Z5687 u36 36) u100 100) u114 114),(R (R Z2718 u100 100) u114 114),(R (R Z2718 u100 100) u114 114)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z4130,Z6774,(R u7 (R u1 Z205 1) 7)⟩,⟨(R (R Z1072 u87 87) u117 117),(R (R Z4991 u36 36) u100 100),Z7620,(R (R Z1072 u87 87) u117 117)⟩,⟨Z2058,(R (R Z5407 u114 114) u127 127),Z2058,Z2058⟩,⟨(R u121 Z2960 121),(R Z5805 u114 114),(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R u65 Z427 65),Z4328,Z6911,(R u65 Z427 65)⟩,⟨Z1367,(R Z5105 u93 93),Z1367,Z1367⟩,⟨Z2242,(R Z5516 u93 93),Z2242,Z2242⟩,⟨Z3331,Z5898,Z3331,Z3331⟩⟩,⟨⟨(R (R (R Z651 u79 79) u93 93) u109 109),(R (R (R Z4498 u36 36) u100 100) u117 117),Z7195,(R (R (R Z651 u79 79) u93 93) u109 109)⟩,⟨Z1579,(R Z5191 u127 127),Z1579,Z1579⟩,⟨(R Z2501 u128 128),(R Z5611 u114 114),(R Z2501 u128 128),(R Z2501 u128 128)⟩,⟨Z3593,Z6216,Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3860,Z6672,(R u65 Z25 65)⟩,⟨(R Z915 u114 114),Z4908,Z7428,(R Z915 u114 114)⟩,⟨Z1937,(R (R Z5336 u93 93) u117 117),Z1937,Z1937⟩,⟨Z2830,(R (R Z5705 u36 36) u100 100),Z2830,Z2830⟩⟩,⟨⟨Z290,Z4192,Z6806,Z290⟩,⟨(R Z1127 u94 94),Z5016,Z7674,(R Z1127 u94 94)⟩,⟨(R u57 Z2095 57),(R (R Z5427 u93 93) u117 117),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u57 Z3022 57),(R (R Z5825 u109 109) u114 114),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R Z487 u76 76),(R Z4380 u93 93),Z6965,(R Z487 u76 76)⟩,⟨(R u28 Z1401 28),(R Z5126 u127 127),(R u28 Z1401 28),(R u28 Z1401 28)⟩,⟨(R Z2291 u76 76),(R (R Z5534 u93 93) u109 109),(R Z2291 u76 76),(R Z2291 u76 76)⟩,⟨Z3386,Z5984,Z3386,Z3386⟩⟩,⟨⟨Z696,(R Z4540 u117 117),Z7224,Z696⟩,⟨(R u1 Z1672 1),Z5219,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R Z2586 u54 54),Z5635,(R Z2586 u54 54),(R Z2586 u54 54)⟩,⟨Z3663,Z6284,Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3883,Z6719,(R u1 Z42 1)⟩,⟨(R Z968 u87 87),(R Z4931 u114 114),Z7492,(R Z968 u87 87)⟩,⟨Z1975,(R (R (R Z5357 u36 36) u100 100) u114 114),Z1975,Z1975⟩,⟨Z2884,Z5756,Z2884,Z2884⟩⟩,⟨⟨(R u71 Z319 71),(R Z4240 u117 117),Z6850,(R u71 Z319 71)⟩,⟨(R u88 Z1228 88),(R Z5051 u117 117),Z7796,(R u88 Z1228 88)⟩,⟨Z2177,(R (R Z5451 u36 36) u100 100),Z2177,Z2177⟩,⟨Z3105,Z5844,Z3105,Z3105⟩⟩,⟨⟨(R u12 Z547 12),(R (R Z4422 u36 36) u100 100),Z7044,(R u12 Z547 12)⟩,⟨Z1450,(R Z5147 u127 127),Z1450,Z1450⟩,⟨(R u126 Z2393 126),(R (R (R Z5562 u93 93) u109 109) u117 117),(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3456,Z6041,Z3456,Z3456⟩⟩,⟨⟨Z758,(R Z4620 u127 127),Z7267,Z758⟩,⟨Z1720,(R Z5241 u114 114),Z1720,Z1720⟩,⟨Z2649,(R (R Z5654 u36 36) u100 100),Z2649,Z2649⟩,⟨Z3718,Z6368,Z3718,Z3718⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4092 u109 109),Z6748,(R u7 (R u1 Z100 1) 7)⟩,⟨Z1006,(R (R Z4954 u36 36) u100 100),Z7572,Z1006⟩,⟨(R u71 Z2013 71),(R Z5382 u109 109),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u57 Z2940 57),(R Z5783 u117 117),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u71 Z365 71),Z4280,Z6873,(R u71 Z365 71)⟩,⟨Z1288,Z5077,Z7850,Z1288⟩,⟨Z2213,(R (R Z5495 u114 114) u117 117),Z2213,Z2213⟩,⟨Z3229,(R (R Z5861 u114 114) u127 127),Z3229,Z3229⟩⟩,⟨⟨(R u28 (R u12 Z565 12) 28),(R (R Z4474 u36 36) u100 100),Z7114,(R u28 (R u12 Z565 12) 28)⟩,⟨(R u62 Z1516 62),(R (R Z5166 u109 109) u114 114),(R u62 Z1516 62),(R u62 Z1516 62)⟩,⟨(R (R Z2452 u79 79) u127 127),(R Z5584 u93 93),(R (R Z2452 u79 79) u127 127),(R (R Z2452 u79 79) u127 127)⟩,⟨Z3522,Z6124,Z3522,Z3522⟩⟩,⟨⟨(R (R Z809 u76 76) u79 79),Z4668,Z7304,(R (R Z809 u76 76) u79 79)⟩,⟨(R Z1788 u36 36),Z5261,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨Z2671,(R (R Z5670 u36 36) u100 100),Z2671,Z2671⟩,⟨Z3775,Z6457,Z3775,Z3775⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3826,Z6620,(R u1 Z13 1)⟩,⟨Z879,(R Z4711 u117 117),Z7384,Z879⟩,⟨Z1897,Z5314,Z1897,Z1897⟩,⟨Z2738,(R (R (R Z5693 u36 36) u100 100) u114 114),Z2738,Z2738⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R (R Z4142 u36 36) u100 100),Z6786,(R u71 (R u65 Z231 65) 71)⟩,⟨Z1076,(R (R Z4995 u36 36) u100 100),Z7627,Z1076⟩,⟨Z2071,(R Z5412 u117 117),Z2071,Z2071⟩,⟨(R u121 Z2964 121),(R Z5812 u117 117),(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨(R u12 Z452 12),Z4352,Z6918,(R u12 Z452 12)⟩,⟨Z1386,(R Z5113 u93 93),Z1386,Z1386⟩,⟨(R u12 Z2249 12),(R (R Z5520 u93 93) u127 127),(R u12 Z2249 12),(R u12 Z2249 12)⟩,⟨Z3351,Z5926,Z3351,Z3351⟩⟩,⟨⟨Z655,(R (R Z4503 u36 36) u100 100),Z7199,Z655⟩,⟨(R (R (R Z1604 u79 79) u87 87) u127 127),Z5197,(R (R (R Z1604 u79 79) u87 87) u127 127),(R (R (R Z1604 u79 79) u87 87) u127 127)⟩,⟨Z2507,(R Z5616 u127 127),Z2507,Z2507⟩,⟨Z3610,Z6232,Z3610,Z3610⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3866,Z6696,(R u65 Z29 65)⟩,⟨Z932,(R Z4913 u109 109),Z7466,Z932⟩,⟨Z1953,(R (R Z5340 u36 36) u100 100),Z1953,Z1953⟩,⟨Z2839,Z5715,Z2839,Z2839⟩⟩,⟨⟨Z295,(R (R Z4207 u36 36) u100 100),Z6812,Z295⟩,⟨(R u7 Z1146 7),(R Z5020 u127 127),Z7770,(R u7 Z1146 7)⟩,⟨(R u121 Z2123 121),(R (R Z5431 u36 36) u100 100),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u57 Z3032 57),(R Z5829 u109 109),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R Z492 u76 76),(R Z4396 u93 93),Z6977,(R Z492 u76 76)⟩,⟨(R u28 Z1405 28),(R (R (R Z5130 u36 36) u100 100) u109 109),(R u28 Z1405 28),(R u28 Z1405 28)⟩,⟨Z2306,(R Z5540 u93 93),Z2306,Z2306⟩,⟨Z3425,Z6005,Z3425,Z3425⟩⟩,⟨⟨(R Z703 u94 94),Z4556,Z7233,(R Z703 u94 94)⟩,⟨(R u1 Z1678 1),(R (R Z5227 u93 93) u109 109),(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨Z2623,(R (R Z5639 u114 114) u117 117),Z2623,Z2623⟩,⟨Z3677,Z6300,Z3677,Z3677⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z3927 u36 36) u100 100),Z6726,(R u65 Z64 65)⟩,⟨Z973,(R Z4936 u127 127),Z7500,Z973⟩,⟨(R u7 Z1984 7),(R (R Z5361 u36 36) u100 100),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u88 Z2908 88),(R Z5766 u109 109),(R u88 Z2908 88),(R u88 Z2908 88)⟩⟩,⟨⟨(R (R (R u71 Z333 71) u79 79) u87 87),(R Z4252 u127 127),Z6855,(R (R (R u71 Z333 71) u79 79) u87 87)⟩,⟨(R u88 (R Z1232 u87 87) 88),(R Z5056 u127 127),Z7821,(R u88 (R Z1232 u87 87) 88)⟩,⟨Z2186,(R Z5456 u109 109),Z2186,Z2186⟩,⟨(R (R Z3123 u92 92) u128 128),(R Z5848 u117 117),(R (R Z3123 u92 92) u128 128),(R (R Z3123 u92 92) u128 128)⟩⟩,⟨⟨(R u12 Z551 12),Z4432,Z7054,(R u12 Z551 12)⟩,⟨Z1461,(R Z5153 u117 117),Z1461,Z1461⟩,⟨Z2404,(R Z5569 u93 93),Z2404,Z2404⟩,⟨Z3488,Z6052,Z3488,Z3488⟩⟩,⟨⟨Z773,(R Z4630 u109 109),Z7278,Z773⟩,⟨(R Z1735 u36 36),Z5245,(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨Z2658,(R (R Z5658 u36 36) u100 100),Z2658,Z2658⟩,⟨Z3735,Z6392,Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4100 u114 114),Z6752,(R u71 (R u65 Z126 65) 71)⟩,⟨(R u88 Z1015 88),(R Z4968 u93 93),Z7577,(R u88 Z1015 88)⟩,⟨(R u71 Z2021 71),Z5387,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u57 Z2946 57),(R Z5787 u127 127),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u71 Z369 71),(R Z4298 u117 117),Z6879,(R u71 Z369 71)⟩,⟨Z1322,Z5081,Z1322,Z1322⟩,⟨Z2222,(R Z5503 u117 117),Z2222,Z2222⟩,⟨(R Z3233 u64 64),(R (R Z5865 u117 117) u127 127),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨Z603,(R (R Z4480 u36 36) u100 100),Z7158,Z603⟩,⟨Z1553,(R Z5172 u114 114),Z1553,Z1553⟩,⟨Z2463,(R (R Z5588 u36 36) u100 100),Z2463,Z2463⟩,⟨Z3531,Z6152,Z3531,Z3531⟩⟩,⟨⟨(R u1 Z823 1),(R Z4674 u114 114),Z7325,(R u1 Z823 1)⟩,⟨Z1802,Z5275,Z1802,Z1802⟩,⟨Z2679,(R (R (R Z5674 u36 36) u100 100) u114 114),Z2679,Z2679⟩,⟨Z3782,Z6472,Z3782,Z3782⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3830,Z6640,(R u1 Z17 1)⟩,⟨Z892,(R (R Z4720 u117 117) u127 127),Z7397,Z892⟩,⟨(R Z1920 u117 117),Z5325,(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨(R Z2744 u54 54),(R (R (R (R Z5697 u36 36) u100 100) u114 114) u127 127),(R Z2744 u54 54),(R Z2744 u54 54)⟩⟩,⟨⟨Z259,(R Z4160 u109 109),Z6790,Z259⟩,⟨(R Z1101 u54 54),(R (R Z5000 u36 36) u100 100),Z7653,(R Z1101 u54 54)⟩,⟨(R Z2079 u100 100),(R Z5416 u127 127),(R Z2079 u100 100),(R Z2079 u100 100)⟩,⟨(R u62 (R u57 Z2972 57) 62),(R (R Z5817 u109 109) u114 114),(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩⟩,⟨⟨Z465,Z4360,Z6931,Z465⟩,⟨(R Z1391 u92 92),Z5117,(R Z1391 u92 92),(R Z1391 u92 92)⟩,⟨(R u12 Z2258 12),(R (R (R (R Z5524 u36 36) u93 93) u100 100) u109 109),(R u12 Z2258 12),(R u12 Z2258 12)⟩,⟨Z3372,Z5950,Z3372,Z3372⟩⟩,⟨⟨(R Z677 u46 46),(R (R (R Z4510 u36 36) u100 100) u127 127),Z7206,(R Z677 u46 46)⟩,⟨(R u28 Z1612 28),(R Z5202 u114 114),(R u28 Z1612 28),(R u28 Z1612 28)⟩,⟨(R u121 Z2547 121),Z5622,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3620,Z6245,Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3875,Z6709,(R u65 Z33 65)⟩,⟨Z942,Z4918,Z7475,Z942⟩,⟨Z1962,Z5349,Z1962,Z1962⟩,⟨Z2851,(R Z5738 u114 114),Z2851,Z2851⟩⟩,⟨⟨(R u7 Z302 7),Z4216,Z6820,(R u7 Z302 7)⟩,⟨(R u88 Z1220 88),(R Z5038 u117 117),Z7782,(R u88 Z1220 88)⟩,⟨(R Z2157 u46 46),(R (R Z5443 u36 36) u100 100),(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨(R u121 Z3047 121),(R (R Z5833 u109 109) u117 117),(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨(R u12 Z503 12),(R (R Z4405 u93 93) u117 117),Z7003,(R u12 Z503 12)⟩,⟨(R u28 Z1409 28),(R (R (R Z5134 u36 36) u100 100) u117 117),(R u28 Z1409 28),(R u28 Z1409 28)⟩,⟨(R Z2316 u46 46),(R (R Z5545 u93 93) u114 114),(R Z2316 u46 46),(R Z2316 u46 46)⟩,⟨Z3443,Z6012,Z3443,Z3443⟩⟩,⟨⟨(R u7 Z713 7),Z4584,Z7259,(R u7 Z713 7)⟩,⟨(R u65 Z1695 65),(R (R Z5231 u93 93) u117 117),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2634,Z5644,Z2634,Z2634⟩,⟨Z3696,Z6328,Z3696,Z3696⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4060,Z6735,(R u65 Z68 65)⟩,⟨(R u28 Z984 28),Z4942,Z7538,(R u28 Z984 28)⟩,⟨(R u7 Z1992 7),Z5373,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z2916,(R (R Z5775 u114 114) u117 117),Z2916,Z2916⟩⟩,⟨⟨(R u7 Z338 7),(R Z4260 u93 93),Z6862,(R u7 Z338 7)⟩,⟨(R u57 Z1248 57),(R (R Z5061 u36 36) u100 100),Z7832,(R u57 Z1248 57)⟩,⟨Z2198,(R Z5463 u127 127),Z2198,Z2198⟩,⟨(R u62 (R u57 Z3130 57) 62),(R (R Z5853 u114 114) u117 117),(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨(R u12 Z555 12),(R Z4447 u114 114),Z7068,(R u12 Z555 12)⟩,⟨Z1471,(R Z5157 u109 109),Z1471,Z1471⟩,⟨Z2423,(R (R (R Z5576 u93 93) u114 114) u127 127),Z2423,Z2423⟩,⟨Z3500,Z6080,Z3500,Z3500⟩⟩,⟨⟨Z782,(R Z4640 u109 109),Z7289,Z782⟩,⟨(R Z1760 u100 100),(R (R (R Z5250 u36 36) u100 100) u109 109),(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨Z2662,(R (R (R Z5662 u36 36) u100 100) u127 127),Z2662,Z2662⟩,⟨Z3750,Z6424,Z3750,Z3750⟩⟩⟩,⟨⟨⟨(R Z164 u36 36),Z4110,Z6759,(R Z164 u36 36)⟩,⟨Z1032,(R (R Z4975 u93 93) u117 117),Z7602,Z1032⟩,⟨Z2030,(R (R Z5396 u109 109) u127 127),Z2030,Z2030⟩,⟨(R u121 Z2951 121),(R (R Z5792 u109 109) u117 117),(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u1 Z398 1),Z4308,Z6887,(R u1 Z398 1)⟩,⟨(R (R Z1340 u92 92) u94 94),Z5085,(R (R Z1340 u92 92) u94 94),(R (R Z1340 u92 92) u94 94)⟩,⟨Z2230,(R Z5508 u127 127),Z2230,Z2230⟩,⟨Z3318,(R Z5869 u117 117),Z3318,Z3318⟩⟩,⟨⟨Z615,(R (R Z4487 u36 36) u100 100),Z7179,Z615⟩,⟨Z1563,(R Z5178 u114 114),Z1563,Z1563⟩,⟨Z2484,(R (R (R Z5592 u36 36) u100 100) u114 114),Z2484,Z2484⟩,⟨Z3566,Z6176,Z3566,Z3566⟩⟩,⟨⟨(R u65 Z843 65),(R Z4683 u114 114),Z7330,(R u65 Z843 65)⟩,⟨(R Z1813 u100 100),(R Z5292 u114 114),(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨Z2699,(R (R (R Z5679 u36 36) u100 100) u127 127),Z2699,Z2699⟩,⟨Z3787,Z6488,Z3787,Z3787⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3837,Z6656,(R u65 Z21 65)⟩,⟨Z907,(R Z4732 u127 127),Z7405,Z907⟩,⟨Z1924,(R Z5331 u93 93),Z1924,Z1924⟩,⟨(R (R Z2821 u114 114) u117 117),(R (R (R Z5701 u36 36) u100 100) u127 127),(R (R Z2821 u114 114) u117 117),(R (R Z2821 u114 114) u117 117)⟩⟩,⟨⟨Z270,(R Z4176 u117 117),Z6800,Z270⟩,⟨(R u88 Z1114 88),Z5007,Z7661,(R u88 Z1114 88)⟩,⟨Z2083,(R Z5422 u93 93),Z2083,Z2083⟩,⟨Z3018,(R Z5821 u109 109),Z3018,Z3018⟩⟩,⟨⟨Z483,(R Z4368 u127 127),Z6940,Z483⟩,⟨(R u28 (R u12 Z1397 12) 28),(R Z5121 u114 114),(R u28 (R u12 Z1397 12) 28),(R u28 (R u12 Z1397 12) 28)⟩,⟨Z2274,(R (R (R (R Z5528 u36 36) u93 93) u100 100) u117 117),Z2274,Z2274⟩,⟨Z3380,Z5968,Z3380,Z3380⟩⟩,⟨⟨Z683,Z4528,Z7220,Z683⟩,⟨(R (R (R Z1655 u92 92) u94 94) u128 128),(R Z5207 u127 127),(R (R (R Z1655 u92 92) u94 94) u128 128),(R (R (R Z1655 u92 92) u94 94) u128 128)⟩,⟨Z2576,(R Z5630 u109 109),Z2576,Z2576⟩,⟨Z3645,Z6268,Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3879,Z6715,(R u1 Z38 1)⟩,⟨Z958,Z4922,Z7483,Z958⟩,⟨Z1971,(R (R Z5353 u36 36) u100 100),Z1971,Z1971⟩,⟨(R (R (R Z2875 u87 87) u117 117) u127 127),(R Z5746 u127 127),(R (R (R Z2875 u87 87) u117 117) u127 127),(R (R (R Z2875 u87 87) u117 117) u127 127)⟩⟩,⟨⟨(R u7 Z310 7),Z4228,Z6824,(R u7 Z310 7)⟩,⟨(R u88 Z1224 88),(R (R Z5043 u114 114) u117 117),Z7790,(R u88 Z1224 88)⟩,⟨Z2166,(R (R Z5447 u36 36) u100 100),Z2166,Z2166⟩,⟨(R u121 Z3060 121),(R Z5838 u114 114),(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨(R (R Z541 u76 76) u79 79),(R Z4412 u93 93),Z7036,(R (R Z541 u76 76) u79 79)⟩,⟨(R u28 (R u12 Z1413 12) 28),Z5139,(R u28 (R u12 Z1413 12) 28),(R u28 (R u12 Z1413 12) 28)⟩,⟨(R u126 Z2386 126),(R Z5552 u93 93),(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3449,Z6028,Z3449,Z3449⟩⟩,⟨⟨(R u7 Z720 7),Z4596,Z7263,(R u7 Z720 7)⟩,⟨(R u65 Z1703 65),(R (R Z5235 u36 36) u100 100),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2645,(R (R Z5649 u117 117) u127 127),Z2645,Z2645⟩,⟨Z3712,Z6344,Z3712,Z3712⟩⟩⟩,⟨⟨⟨Z87,(R (R Z4076 u36 36) u100 100),Z6743,Z87⟩,⟨Z999,(R Z4948 u117 117),Z7560,Z999⟩,⟨(R u7 Z1997 7),(R Z5378 u117 117),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R Z2925 u128 128),(R Z5779 u117 117),(R Z2925 u128 128),(R Z2925 u128 128)⟩⟩,⟨⟨(R u71 Z361 71),(R (R Z4268 u36 36) u100 100),Z6869,(R u71 Z361 71)⟩,⟨(R u121 Z1271 121),(R Z5072 u127 127),Z7843,(R u121 Z1271 121)⟩,⟨Z2207,(R Z5483 u109 109),Z2207,Z2207⟩,⟨(R u126 Z3198 126),(R (R Z5857 u114 114) u117 117),(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨(R u28 (R u12 Z560 12) 28),Z4464,Z7089,(R u28 (R u12 Z560 12) 28)⟩,⟨(R u62 Z1509 62),Z5162,(R u62 Z1509 62),(R u62 Z1509 62)⟩,⟨Z2432,(R (R Z5580 u93 93) u127 127),Z2432,Z2432⟩,⟨Z3506,Z6103,Z3506,Z3506⟩⟩,⟨⟨Z804,(R (R Z4648 u109 109) u127 127),Z7293,Z804⟩,⟨(R (R Z1764 u100 100) u114 114),(R (R (R Z5254 u36 36) u100 100) u117 117),(R (R Z1764 u100 100) u114 114),(R (R Z1764 u100 100) u114 114)⟩,⟨Z2666,(R (R (R Z5666 u36 36) u100 100) u114 114),Z2666,Z2666⟩,⟨Z3759,Z6436,Z3759,Z3759⟩⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u100 100),(R Z4120 u127 127),Z6764,(R (R Z191 u76 76) u100 100)⟩,⟨Z1044,(R (R Z4979 u36 36) u100 100),Z7612,Z1044⟩,⟨(R Z2052 u36 36),(R Z5403 u114 114),(R Z2052 u36 36),(R Z2052 u36 36)⟩,⟨(R u121 Z2956 121),(R Z5796 u114 114),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4316 u93 93),Z6896,(R u65 Z418 65)⟩,⟨(R u28 Z1349 28),(R (R Z5090 u36 36) u100 100),(R u28 Z1349 28),(R u28 Z1349 28)⟩,⟨Z2238,(R Z5512 u93 93),Z2238,Z2238⟩,⟨Z3323,Z5874,Z3323,Z3323⟩⟩,⟨⟨Z623,(R (R (R Z4492 u36 36) u100 100) u114 114),Z7187,Z623⟩,⟨Z1569,Z5185,Z1569,Z1569⟩,⟨Z2491,(R (R Z5596 u36 36) u100 100),Z2491,Z2491⟩,⟨Z3583,Z6200,Z3583,Z3583⟩⟩,⟨⟨(R u65 Z851 65),(R (R Z4691 u114 114) u127 127),Z7363,(R u65 Z851 65)⟩,⟨Z1817,(R Z5303 u117 117),Z1817,Z1817⟩,⟨(R Z2714 u114 114),(R (R (R (R Z5683 u36 36) u100 100) u109 109) u117 117),(R Z2714 u114 114),(R Z2714 u114 114)⟩,⟨Z3806,Z6576,Z3806,Z3806⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3823,Z6596,(R u1 Z5 1)⟩,⟨Z864,(R Z4706 u127 127),Z7377,Z864⟩,⟨Z1888,Z5310,Z1888,Z1888⟩,⟨Z2731,(R (R (R Z5689 u36 36) u100 100) u117 117),Z2731,Z2731⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z4132,Z6779,(R u7 (R u1 Z206 1) 7)⟩,⟨(R (R (R Z1073 u87 87) u93 93) u117 117),(R (R Z4992 u36 36) u100 100),Z7621,(R (R (R Z1073 u87 87) u93 93) u117 117)⟩,⟨Z2059,(R Z5408 u117 117),Z2059,Z2059⟩,⟨(R u121 Z2961 121),(R (R Z5806 u114 114) u127 127),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u65 Z428 65),Z4334,Z6912,(R u65 Z428 65)⟩,⟨Z1378,(R (R Z5107 u93 93) u109 109),Z1378,Z1378⟩,⟨Z2243,(R (R Z5517 u93 93) u117 117),Z2243,Z2243⟩,⟨Z3335,Z5902,Z3335,Z3335⟩⟩,⟨⟨Z652,(R (R (R Z4499 u36 36) u100 100) u117 117),Z7196,Z652⟩,⟨(R (R (R Z1600 u79 79) u87 87) u93 93),(R Z5192 u127 127),(R (R (R Z1600 u79 79) u87 87) u93 93),(R (R (R Z1600 u79 79) u87 87) u93 93)⟩,⟨(R Z2503 u128 128),Z5612,(R Z2503 u128 128),(R Z2503 u128 128)⟩,⟨Z3595,Z6220,Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3861,Z6680,(R u65 Z26 65)⟩,⟨(R Z916 u114 114),(R (R Z4909 u36 36) u100 100),Z7457,(R Z916 u114 114)⟩,⟨(R (R Z1948 u46 46) u54 54),(R Z5337 u93 93),(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,⟨Z2833,(R (R (R Z5706 u36 36) u100 100) u127 127),Z2833,Z2833⟩⟩,⟨⟨Z291,(R Z4200 u93 93),Z6809,Z291⟩,⟨(R u7 Z1141 7),(R Z5017 u117 117),Z7675,(R u7 Z1141 7)⟩,⟨(R u121 Z2112 121),(R Z5428 u93 93),(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u57 Z3029 57),(R (R Z5826 u109 109) u114 114),(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R Z488 u76 76),(R Z4384 u93 93),Z6973,(R Z488 u76 76)⟩,⟨(R u28 (R u12 Z1402 12) 28),(R (R Z5127 u36 36) u100 100),(R u28 (R u12 Z1402 12) 28),(R u28 (R u12 Z1402 12) 28)⟩,⟨(R (R Z2292 u76 76) u100 100),(R Z5535 u93 93),(R (R Z2292 u76 76) u100 100),(R (R Z2292 u76 76) u100 100)⟩,⟨Z3388,Z5996,Z3388,Z3388⟩⟩,⟨⟨(R Z699 u94 94),Z4543,Z7226,(R Z699 u94 94)⟩,⟨(R u1 Z1674 1),(R (R (R Z5223 u36 36) u93 93) u100 100),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨Z2613,Z5636,Z2613,Z2613⟩,⟨Z3665,Z6288,Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3884,Z6722,(R u1 Z43 1)⟩,⟨(R Z969 u87 87),(R Z4933 u117 117),Z7495,(R Z969 u87 87)⟩,⟨Z1976,(R (R Z5358 u36 36) u100 100),Z1976,Z1976⟩,⟨(R (R Z2899 u54 54) u64 64),Z5758,(R (R Z2899 u54 54) u64 64),(R (R Z2899 u54 54) u64 64)⟩⟩,⟨⟨(R u71 Z322 71),Z4243,Z6851,(R u71 Z322 71)⟩,⟨(R u88 (R Z1229 u87 87) 88),(R Z5052 u117 117),Z7808,(R u88 (R Z1229 u87 87) 88)⟩,⟨Z2180,(R (R Z5452 u36 36) u100 100),Z2180,Z2180⟩,⟨(R (R Z3119 u92 92) u128 128),Z5845,(R (R Z3119 u92 92) u128 128),(R (R Z3119 u92 92) u128 128)⟩⟩,⟨⟨(R u12 Z548 12),(R (R Z4423 u36 36) u100 100),Z7047,(R u12 Z548 12)⟩,⟨Z1455,Z5148,Z1455,Z1455⟩,⟨(R u126 Z2394 126),(R (R Z5563 u93 93) u109 109),(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3458,Z6043,Z3458,Z3458⟩⟩,⟨⟨(R u12 Z765 12),(R Z4623 u109 109),Z7269,(R u12 Z765 12)⟩,⟨Z1729,Z5242,Z1729,Z1729⟩,⟨Z2651,(R (R (R Z5655 u36 36) u100 100) u109 109),Z2651,Z2651⟩,⟨Z3719,Z6376,Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4096,Z6749,(R u7 (R u1 Z101 1) 7)⟩,⟨(R u88 Z1008 88),(R Z4962 u117 117),Z7573,(R u88 Z1008 88)⟩,⟨(R u71 Z2016 71),Z5383,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u57 Z2942 57),(R Z5784 u117 117),(R u57 Z2942 57),(R u57 Z2942 57)⟩⟩,⟨⟨(R u88 (R u71 Z366 71) 88),(R Z4284 u109 109),Z6875,(R u88 (R u71 Z366 71) 88)⟩,⟨(R u28 Z1290 28),Z5078,Z7851,(R u28 Z1290 28)⟩,⟨Z2217,(R Z5499 u117 117),Z2217,Z2217⟩,⟨Z3230,(R (R Z5862 u114 114) u127 127),Z3230,Z3230⟩⟩,⟨⟨(R u28 (R u12 Z566 12) 28),(R (R Z4475 u36 36) u100 100),Z7139,(R u28 (R u12 Z566 12) 28)⟩,⟨(R u62 Z1518 62),(R (R Z5168 u109 109) u117 117),(R u62 Z1518 62),(R u62 Z1518 62)⟩,⟨(R (R (R Z2453 u79 79) u109 109) u127 127),(R (R Z5585 u93 93) u127 127),(R (R (R Z2453 u79 79) u109 109) u127 127),(R (R (R Z2453 u79 79) u109 109) u127 127)⟩,⟨Z3524,Z6136,Z3524,Z3524⟩⟩,⟨⟨Z811,(R Z4670 u127 127),Z7314,Z811⟩,⟨(R Z1789 u36 36),Z5266,(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨Z2673,(R (R (R Z5671 u36 36) u100 100) u127 127),Z2673,Z2673⟩,⟨Z3776,Z6460,Z3776,Z3776⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3827,Z6628,(R u1 Z14 1)⟩,⟨Z882,(R Z4712 u117 117),Z7385,Z882⟩,⟨Z1898,(R (R Z5315 u36 36) u100 100),Z1898,Z1898⟩,⟨(R Z2740 u54 54),(R (R (R (R Z5694 u36 36) u100 100) u114 114) u117 117),(R Z2740 u54 54),(R Z2740 u54 54)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R (R Z4144 u36 36) u100 100),Z6787,(R u71 (R u65 Z232 65) 71)⟩,⟨Z1081,(R (R (R Z4996 u36 36) u100 100) u114 114),Z7628,Z1081⟩,⟨Z2072,(R Z5413 u117 117),Z2072,Z2072⟩,⟨(R u62 (R u57 Z2966 57) 62),Z5814,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨(R u12 Z453 12),(R Z4354 u117 117),Z6919,(R u12 Z453 12)⟩,⟨(R Z1388 u92 92),(R (R Z5114 u93 93) u127 127),(R Z1388 u92 92),(R Z1388 u92 92)⟩,⟨(R u12 Z2252 12),(R (R (R Z5521 u36 36) u93 93) u100 100),(R u12 Z2252 12),(R u12 Z2252 12)⟩,⟨Z3352,Z5930,Z3352,Z3352⟩⟩,⟨⟨Z657,(R (R Z4504 u36 36) u100 100),Z7200,Z657⟩,⟨(R (R (R (R Z1605 u79 79) u87 87) u93 93) u127 127),Z5198,(R (R (R (R Z1605 u79 79) u87 87) u93 93) u127 127),(R (R (R (R Z1605 u79 79) u87 87) u93 93) u127 127)⟩,⟨(R u57 Z2509 57),(R Z5619 u114 114),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3611,Z6236,Z3611,Z3611⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3868,Z6700,(R u65 Z30 65)⟩,⟨Z935,Z4914,Z7468,Z935⟩,⟨Z1954,Z5342,Z1954,Z1954⟩,⟨Z2840,(R Z5717 u109 109),Z2840,Z2840⟩⟩,⟨⟨Z296,(R (R Z4208 u36 36) u100 100),Z6813,Z296⟩,⟨(R u7 Z1148 7),(R Z5031 u109 109),Z7775,(R u7 Z1148 7)⟩,⟨(R u121 Z2125 121),(R Z5435 u109 109),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u57 Z3033 57),(R Z5830 u109 109),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z493,(R (R Z4400 u93 93) u114 114),Z6979,Z493⟩,⟨(R u28 (R u12 Z1406 12) 28),(R (R Z5131 u36 36) u100 100),(R u28 (R u12 Z1406 12) 28),(R u28 (R u12 Z1406 12) 28)⟩,⟨Z2308,(R (R Z5541 u93 93) u127 127),Z2308,Z2308⟩,⟨Z3427,Z6006,Z3427,Z3427⟩⟩,⟨⟨(R Z704 u94 94),(R Z4560 u109 109),Z7235,(R Z704 u94 94)⟩,⟨(R u65 Z1689 65),(R Z5228 u93 93),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2629,(R Z5640 u114 114),Z2629,Z2629⟩,⟨Z3689,Z6304,Z3689,Z3689⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4052,Z6731,(R u65 Z65 65)⟩,⟨(R u28 Z978 28),Z4939,Z7506,(R u28 Z978 28)⟩,⟨(R u7 Z1986 7),(R (R (R Z5362 u36 36) u100 100) u127 127),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨Z2910,(R Z5768 u114 114),Z2910,Z2910⟩⟩,⟨⟨Z334,Z4254,Z6857,Z334⟩,⟨(R u88 (R Z1233 u87 87) 88),Z5057,Z7822,(R u88 (R Z1233 u87 87) 88)⟩,⟨Z2187,Z5459,Z2187,Z2187⟩,⟨Z3124,Z5850,Z3124,Z3124⟩⟩,⟨⟨(R u28 (R u12 Z552 12) 28),Z4436,Z7055,(R u28 (R u12 Z552 12) 28)⟩,⟨Z1464,Z5154,Z1464,Z1464⟩,⟨Z2407,(R (R Z5571 u93 93) u127 127),Z2407,Z2407⟩,⟨Z3489,Z6056,Z3489,Z3489⟩⟩,⟨⟨Z774,(R Z4632 u109 109),Z7284,Z774⟩,⟨Z1743,(R (R Z5247 u36 36) u100 100),Z1743,Z1743⟩,⟨Z2659,(R (R (R Z5659 u36 36) u100 100) u117 117),Z2659,Z2659⟩,⟨Z3737,Z6400,Z3737,Z3737⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4102,Z6755,(R u71 (R u65 Z127 65) 71)⟩,⟨(R Z1020 u92 92),(R (R Z4971 u93 93) u109 109),Z7598,(R Z1020 u92 92)⟩,⟨(R u71 Z2022 71),(R Z5389 u127 127),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u57 Z2947 57),(R Z5788 u127 127),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u88 (R u71 Z370 71) 88),(R Z4300 u117 117),Z6880,(R u88 (R u71 Z370 71) 88)⟩,⟨(R (R Z1336 u92 92) u94 94),(R Z5082 u114 114),(R (R Z1336 u92 92) u94 94),(R (R Z1336 u92 92) u94 94)⟩,⟨Z2223,(R Z5504 u117 117),Z2223,Z2223⟩,⟨(R Z3234 u64 64),Z5866,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨Z606,(R (R (R Z4482 u36 36) u100 100) u109 109),Z7173,Z606⟩,⟨Z1554,(R Z5174 u117 117),Z1554,Z1554⟩,⟨(R (R Z2475 u46 46) u64 64),(R (R Z5589 u36 36) u100 100),(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,⟨Z3534,Z6160,Z3534,Z3534⟩⟩,⟨⟨(R u1 Z828 1),(R (R Z4679 u114 114) u117 117),Z7326,(R u1 Z828 1)⟩,⟨Z1803,Z5283,Z1803,Z1803⟩,⟨Z2681,(R (R (R Z5676 u36 36) u100 100) u117 117),Z2681,Z2681⟩,⟨Z3783,Z6476,Z3783,Z3783⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3831,Z6644,(R u1 Z18 1)⟩,⟨Z895,Z4722,Z7398,Z895⟩,⟨(R (R Z1921 u109 109) u117 117),(R (R (R Z5328 u36 36) u93 93) u100 100),(R (R Z1921 u109 109) u117 117),(R (R Z1921 u109 109) u117 117)⟩,⟨(R u126 Z2812 126),(R (R (R Z5698 u36 36) u100 100) u117 117),(R u126 Z2812 126),(R u126 Z2812 126)⟩⟩,⟨⟨Z267,(R Z4168 u114 114),Z6791,Z267⟩,⟨(R (R Z1102 u24 24) u54 54),(R (R (R Z5001 u36 36) u100 100) u127 127),Z7654,(R (R Z1102 u24 24) u54 54)⟩,⟨Z2080,(R Z5417 u127 127),Z2080,Z2080⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z5818 u109 109),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨Z472,Z4362,Z6932,Z472⟩,⟨(R Z1392 u92 92),Z5118,(R Z1392 u92 92),(R Z1392 u92 92)⟩,⟨(R u12 Z2261 12),(R (R (R Z5525 u36 36) u93 93) u100 100),(R u12 Z2261 12),(R u12 Z2261 12)⟩,⟨Z3373,Z5956,Z3373,Z3373⟩⟩,⟨⟨(R Z678 u46 46),(R (R (R Z4511 u36 36) u100 100) u127 127),Z7210,(R Z678 u46 46)⟩,⟨(R u28 Z1618 28),Z5203,(R u28 Z1618 28),(R u28 Z1618 28)⟩,⟨(R u121 Z2548 121),Z5623,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3632,Z6248,Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3876,Z6712,(R u65 Z34 65)⟩,⟨Z943,Z4919,Z7476,Z943⟩,⟨Z1965,Z5350,Z1965,Z1965⟩,⟨Z2857,(R Z5741 u114 114),Z2857,Z2857⟩⟩,⟨⟨(R u7 Z304 7),Z4220,Z6821,(R u7 Z304 7)⟩,⟨(R u88 Z1221 88),Z5040,Z7783,(R u88 Z1221 88)⟩,⟨(R Z2159 u46 46),(R (R Z5444 u36 36) u100 100),(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨(R u121 Z3048 121),(R (R (R Z5834 u109 109) u117 117) u127 127),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨Z519,(R (R Z4406 u93 93) u117 117),Z7008,Z519⟩,⟨(R u28 (R u12 Z1410 12) 28),(R (R Z5135 u36 36) u100 100),(R u28 (R u12 Z1410 12) 28),(R u28 (R u12 Z1410 12) 28)⟩,⟨(R Z2318 u46 46),(R (R Z5547 u93 93) u117 117),(R Z2318 u46 46),(R Z2318 u46 46)⟩,⟨Z3445,Z6016,Z3445,Z3445⟩⟩,⟨⟨(R u7 Z714 7),(R Z4588 u127 127),Z7260,(R u7 Z714 7)⟩,⟨(R u65 Z1698 65),(R Z5232 u93 93),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2635,Z5645,Z2635,Z2635⟩,⟨Z3707,Z6332,Z3707,Z3707⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4063,Z6739,(R u65 Z69 65)⟩,⟨Z986,Z4943,Z7547,Z986⟩,⟨(R u7 Z1993 7),(R Z5374 u109 109),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u88 Z2917 88),(R Z5776 u114 114),(R u88 Z2917 88),(R u88 Z2917 88)⟩⟩,⟨⟨(R u7 Z339 7),Z4264,Z6863,(R u7 Z339 7)⟩,⟨(R u57 Z1251 57),(R Z5065 u109 109),Z7837,(R u57 Z1251 57)⟩,⟨Z2200,(R Z5469 u117 117),Z2200,Z2200⟩,⟨(R u62 (R u57 Z3131 57) 62),(R Z5854 u114 114),(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨(R u28 (R u12 Z556 12) 28),(R Z4448 u114 114),Z7070,(R u28 (R u12 Z556 12) 28)⟩,⟨Z1472,Z5158,Z1472,Z1472⟩,⟨Z2425,(R (R Z5577 u93 93) u117 117),Z2425,Z2425⟩,⟨Z3501,Z6084,Z3501,Z3501⟩⟩,⟨⟨Z798,(R Z4643 u109 109),Z7290,Z798⟩,⟨(R (R Z1761 u100 100) u114 114),(R (R Z5251 u36 36) u100 100),(R (R Z1761 u100 100) u114 114),(R (R Z1761 u100 100) u114 114)⟩,⟨Z2663,(R (R Z5663 u36 36) u100 100),Z2663,Z2663⟩,⟨Z3752,Z6426,Z3752,Z3752⟩⟩⟩,⟨⟨⟨(R Z188 u76 76),Z4112,Z6760,(R Z188 u76 76)⟩,⟨Z1034,(R Z4976 u93 93),Z7603,Z1034⟩,⟨Z2038,(R Z5397 u114 114),Z2038,Z2038⟩,⟨(R u121 Z2953 121),(R Z5793 u109 109),(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u1 Z404 1),(R Z4310 u127 127),Z6889,(R u1 Z404 1)⟩,⟨Z1341,Z5086,Z1341,Z1341⟩,⟨Z2233,(R (R (R Z5509 u36 36) u93 93) u100 100),Z2233,Z2233⟩,⟨Z3319,(R (R Z5870 u117 117) u127 127),Z3319,Z3319⟩⟩,⟨⟨Z618,(R (R Z4488 u36 36) u100 100),Z7182,Z618⟩,⟨Z1565,(R (R Z5179 u114 114) u117 117),Z1565,Z1565⟩,⟨Z2485,(R (R Z5593 u36 36) u100 100),Z2485,Z2485⟩,⟨Z3568,Z6180,Z3568,Z3568⟩⟩,⟨⟨(R u65 Z845 65),(R Z4684 u114 114),Z7334,(R u65 Z845 65)⟩,⟨(R Z1814 u100 100),Z5295,(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨Z2701,(R (R (R Z5680 u36 36) u100 100) u109 109),Z2701,Z2701⟩,⟨Z3801,Z6489,Z3801,Z3801⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3854,Z6660,(R u65 Z22 65)⟩,⟨(R Z912 u114 114),Z4904,Z7406,(R Z912 u114 114)⟩,⟨Z1925,(R (R Z5332 u93 93) u109 109),Z1925,Z1925⟩,⟨Z2825,(R (R (R Z5702 u36 36) u100 100) u117 117),Z2825,Z2825⟩⟩,⟨⟨Z271,Z4180,Z6801,Z271⟩,⟨(R u88 Z1115 88),(R Z5008 u117 117),Z7667,(R u88 Z1115 88)⟩,⟨(R u57 Z2086 57),(R (R Z5423 u93 93) u109 109),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u57 Z3019 57),(R (R Z5822 u109 109) u127 127),(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨Z484,(R Z4372 u93 93),Z6947,Z484⟩,⟨(R u28 Z1398 28),(R Z5123 u117 117),(R u28 Z1398 28),(R u28 Z1398 28)⟩,⟨Z2280,(R (R (R Z5529 u36 36) u93 93) u100 100),Z2280,Z2280⟩,⟨Z3382,Z5972,Z3382,Z3382⟩⟩,⟨⟨Z689,(R Z4531 u114 114),Z7221,Z689⟩,⟨Z1659,(R Z5208 u93 93),Z1659,Z1659⟩,⟨(R Z2581 u54 54),(R (R Z5631 u109 109) u127 127),(R Z2581 u54 54),(R Z2581 u54 54)⟩,⟨Z3649,Z6272,Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3880,Z6716,(R u1 Z39 1)⟩,⟨(R Z964 u87 87),(R (R Z4925 u36 36) u100 100),Z7484,(R Z964 u87 87)⟩,⟨Z1972,(R (R Z5354 u36 36) u100 100),Z1972,Z1972⟩,⟨(R (R Z2876 u87 87) u127 127),(R Z5752 u127 127),(R (R Z2876 u87 87) u127 127),(R (R Z2876 u87 87) u127 127)⟩⟩,⟨⟨(R u7 Z314 7),(R Z4231 u114 114),Z6827,(R u7 Z314 7)⟩,⟨(R u88 Z1225 88),(R (R Z5046 u114 114) u127 127),Z7791,(R u88 Z1225 88)⟩,⟨Z2171,(R (R (R Z5448 u36 36) u100 100) u114 114),Z2171,Z2171⟩,⟨(R Z3069 u127 127),(R Z5840 u114 114),(R Z3069 u127 127),(R Z3069 u127 127)⟩⟩,⟨⟨(R Z543 u76 76),(R Z4416 u93 93),Z7037,(R Z543 u76 76)⟩,⟨(R u28 (R u12 Z1414 12) 28),(R Z5142 u114 114),(R u28 (R u12 Z1414 12) 28),(R u28 (R u12 Z1414 12) 28)⟩,⟨(R u126 Z2388 126),(R (R Z5558 u93 93) u127 127),(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3451,Z6032,Z3451,Z3451⟩⟩,⟨⟨(R u7 Z722 7),(R Z4608 u117 117),Z7264,(R u7 Z722 7)⟩,⟨(R u65 Z1704 65),Z5236,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2646,Z5650,Z2646,Z2646⟩,⟨Z3713,Z6348,Z3713,Z3713⟩⟩⟩,⟨⟨⟨Z88,Z4080,Z6744,Z88⟩,⟨Z1000,Z4949,Z7566,Z1000⟩,⟨(R u71 Z2007 71),Z5379,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u57 Z2933 57),Z5780,(R u57 Z2933 57),(R u57 Z2933 57)⟩⟩,⟨⟨(R u71 Z362 71),Z4272,Z6870,(R u71 Z362 71)⟩,⟨(R u121 Z1276 121),(R Z5074 u93 93),Z7847,(R u121 Z1276 121)⟩,⟨Z2208,(R (R Z5484 u109 109) u117 117),Z2208,Z2208⟩,⟨(R u126 Z3207 126),(R (R Z5858 u114 114) u117 117),(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R u28 (R u12 Z562 12) 28),(R Z4468 u127 127),Z7092,(R u28 (R u12 Z562 12) 28)⟩,⟨(R u62 Z1510 62),Z5163,(R u62 Z1510 62),(R u62 Z1510 62)⟩,⟨(R (R Z2449 u79 79) u109 109),(R (R Z5581 u93 93) u117 117),(R (R Z2449 u79 79) u109 109),(R (R Z2449 u79 79) u109 109)⟩,⟨Z3517,Z6104,Z3517,Z3517⟩⟩,⟨⟨(R (R Z805 u76 76) u79 79),(R Z4651 u114 114),Z7294,(R (R Z805 u76 76) u79 79)⟩,⟨Z1765,(R (R Z5255 u36 36) u100 100),Z1765,Z1765⟩,⟨Z2667,(R (R Z5667 u36 36) u100 100),Z2667,Z2667⟩,⟨Z3760,Z6440,Z3760,Z3760⟩⟩⟩,⟨⟨⟨(R (R Z192 u76 76) u100 100),Z4124,Z6766,(R (R Z192 u76 76) u100 100)⟩,⟨Z1046,(R Z4987 u117 117),Z7615,Z1046⟩,⟨(R Z2053 u36 36),(R (R Z5404 u114 114) u117 117),(R Z2053 u36 36),(R Z2053 u36 36)⟩,⟨(R u121 Z2957 121),Z5797,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u65 Z421 65),Z4320,Z6901,(R u65 Z421 65)⟩,⟨Z1352,(R Z5098 u117 117),Z1352,Z1352⟩,⟨Z2239,(R (R Z5513 u93 93) u109 109),Z2239,Z2239⟩,⟨Z3325,Z5878,Z3325,Z3325⟩⟩,⟨⟨Z625,(R (R Z4494 u36 36) u100 100),Z7188,Z625⟩,⟨Z1574,(R Z5188 u117 117),Z1574,Z1574⟩,⟨Z2493,(R (R (R Z5597 u36 36) u100 100) u127 127),Z2493,Z2493⟩,⟨Z3585,Z6207,Z3585,Z3585⟩⟩,⟨⟨(R u65 Z853 65),(R (R Z4692 u114 114) u127 127),Z7364,(R u65 Z853 65)⟩,⟨Z1871,Z5305,Z1871,Z1871⟩,⟨(R (R Z2715 u100 100) u114 114),(R (R (R Z5684 u36 36) u100 100) u109 109),(R (R Z2715 u100 100) u114 114),(R (R Z2715 u100 100) u114 114)⟩,⟨Z3808,Z6580,Z3808,Z3808⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3824,Z6600,(R u1 Z6 1)⟩,⟨Z875,(R Z4707 u127 127),Z7382,Z875⟩,⟨Z1893,(R Z5312 u127 127),Z1893,Z1893⟩,⟨Z2732,(R (R Z5691 u36 36) u100 100),Z2732,Z2732⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4136 u93 93),Z6780,(R u7 (R u1 Z207 1) 7)⟩,⟨(R (R Z1074 u93 93) u117 117),(R (R Z4993 u36 36) u100 100),Z7622,(R (R Z1074 u93 93) u117 117)⟩,⟨Z2064,Z5410,Z2064,Z2064⟩,⟨(R u121 Z2962 121),Z5809,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4340 u109 109),Z6915,(R u65 Z430 65)⟩,⟨Z1379,(R (R Z5111 u93 93) u117 117),Z1379,Z1379⟩,⟨Z2245,(R Z5518 u93 93),Z2245,Z2245⟩,⟨Z3337,Z5906,Z3337,Z3337⟩⟩,⟨⟨Z653,(R (R (R Z4500 u36 36) u100 100) u117 117),Z7197,Z653⟩,⟨(R (R (R Z1602 u79 79) u93 93) u127 127),Z5195,(R (R (R Z1602 u79 79) u93 93) u127 127),(R (R (R Z1602 u79 79) u93 93) u127 127)⟩,⟨(R Z2504 u128 128),(R Z5613 u117 117),(R Z2504 u128 128),(R Z2504 u128 128)⟩,⟨Z3608,Z6224,Z3608,Z3608⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3862,Z6684,(R u65 Z27 65)⟩,⟨Z917,Z4910,Z7458,Z917⟩,⟨(R (R Z1949 u46 46) u54 54),(R Z5338 u93 93),(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨Z2834,(R (R (R Z5707 u36 36) u100 100) u127 127),Z2834,Z2834⟩⟩,⟨⟨Z293,Z4204,Z6810,Z293⟩,⟨(R u7 Z1143 7),Z5018,Z7683,(R u7 Z1143 7)⟩,⟨(R u121 Z2117 121),(R Z5429 u93 93),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u57 Z3030 57),(R (R (R Z5827 u109 109) u114 114) u127 127),(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨(R Z489 u76 76),(R (R Z4392 u93 93) u109 109),Z6975,(R Z489 u76 76)⟩,⟨(R u28 Z1403 28),(R (R Z5128 u36 36) u100 100),(R u28 Z1403 28),(R u28 Z1403 28)⟩,⟨(R (R Z2293 u76 76) u100 100),(R Z5537 u93 93),(R (R Z2293 u76 76) u100 100),(R (R Z2293 u76 76) u100 100)⟩,⟨Z3390,Z6000,Z3390,Z3390⟩⟩,⟨⟨(R Z701 u94 94),Z4548,Z7229,(R Z701 u94 94)⟩,⟨(R u1 Z1675 1),(R Z5224 u93 93),(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨Z2619,(R Z5637 u127 127),Z2619,Z2619⟩,⟨Z3670,Z6292,Z3670,Z3670⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3885,Z6723,(R u65 Z62 65)⟩,⟨Z970,Z4934,Z7496,Z970⟩,⟨Z1977,(R (R (R Z5359 u36 36) u100 100) u117 117),Z1977,Z1977⟩,⟨(R (R (R Z2900 u24 24) u54 54) u64 64),Z5759,(R (R (R Z2900 u24 24) u54 54) u64 64),(R (R (R Z2900 u24 24) u54 54) u64 64)⟩⟩,⟨⟨(R u71 Z326 71),Z4244,Z6852,(R u71 Z326 71)⟩,⟨(R u88 (R Z1230 u87 87) 88),(R (R Z5053 u117 117) u127 127),Z7813,(R u88 (R Z1230 u87 87) 88)⟩,⟨Z2183,(R (R (R Z5453 u36 36) u100 100) u127 127),Z2183,Z2183⟩,⟨(R (R Z3120 u92 92) u128 128),(R Z5846 u127 127),(R (R Z3120 u92 92) u128 128),(R (R Z3120 u92 92) u128 128)⟩⟩,⟨⟨(R u28 (R u12 Z549 12) 28),(R (R Z4424 u36 36) u100 100),Z7049,(R u28 (R u12 Z549 12) 28)⟩,⟨Z1458,(R Z5149 u109 109),Z1458,Z1458⟩,⟨Z2401,(R (R Z5564 u93 93) u109 109),Z2401,Z2401⟩,⟨Z3469,Z6044,Z3469,Z3469⟩⟩,⟨⟨(R u12 Z770 12),(R Z4624 u109 109),Z7271,(R u12 Z770 12)⟩,⟨Z1732,(R Z5243 u117 117),Z1732,Z1732⟩,⟨Z2655,(R (R Z5656 u36 36) u100 100),Z2655,Z2655⟩,⟨Z3722,Z6380,Z3722,Z3722⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4098 u114 114),Z6750,(R u71 (R u65 Z115 65) 71)⟩,⟨(R u88 Z1009 88),(R Z4966 u93 93),Z7575,(R u88 Z1009 88)⟩,⟨(R u71 Z2018 71),(R Z5384 u114 114),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u57 Z2943 57),(R (R Z5785 u117 117) u127 127),(R u57 Z2943 57),(R u57 Z2943 57)⟩⟩,⟨⟨(R u71 Z367 71),(R Z4292 u114 114),Z6877,(R u71 Z367 71)⟩,⟨(R u28 Z1302 28),Z5079,(R u28 Z1302 28),(R u28 Z1302 28)⟩,⟨Z2219,Z5500,Z2219,Z2219⟩,⟨Z3231,(R Z5863 u117 117),Z3231,Z3231⟩⟩,⟨⟨Z599,(R (R Z4476 u36 36) u100 100),Z7146,Z599⟩,⟨(R u62 Z1519 62),(R Z5170 u109 109),(R u62 Z1519 62),(R u62 Z1519 62)⟩,⟨Z2454,(R (R Z5586 u93 93) u127 127),Z2454,Z2454⟩,⟨Z3527,Z6144,Z3527,Z3527⟩⟩,⟨⟨(R u1 Z814 1),(R Z4671 u127 127),Z7320,(R u1 Z814 1)⟩,⟨(R Z1790 u36 36),Z5270,(R Z1790 u36 36),(R Z1790 u36 36)⟩,⟨Z2675,(R (R (R Z5672 u36 36) u100 100) u109 109),Z2675,Z2675⟩,⟨Z3778,Z6464,Z3778,Z3778⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3828,Z6632,(R u1 Z15 1)⟩,⟨Z885,(R Z4715 u117 117),Z7386,Z885⟩,⟨(R (R Z1918 u109 109) u117 117),(R Z5321 u114 114),(R (R Z1918 u109 109) u117 117),(R (R Z1918 u109 109) u117 117)⟩,⟨(R Z2741 u54 54),(R (R (R Z5695 u36 36) u100 100) u114 114),(R Z2741 u54 54),(R Z2741 u54 54)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z4148,Z6788,(R u71 (R u65 Z233 65) 71)⟩,⟨Z1082,(R (R (R Z4998 u36 36) u100 100) u117 117),Z7631,Z1082⟩,⟨(R Z2077 u100 100),(R (R Z5414 u117 117) u127 127),(R Z2077 u100 100),(R Z2077 u100 100)⟩,⟨(R u62 (R u57 Z2970 57) 62),(R Z5815 u127 127),(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨(R u12 Z456 12),(R Z4356 u117 117),Z6920,(R u12 Z456 12)⟩,⟨(R Z1389 u92 92),(R (R Z5115 u36 36) u100 100),(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨Z2254,(R (R (R Z5522 u36 36) u93 93) u100 100),Z2254,Z2254⟩,⟨Z3353,Z5934,Z3353,Z3353⟩⟩,⟨⟨Z663,(R (R Z4506 u36 36) u100 100),Z7201,Z663⟩,⟨Z1606,Z5199,Z1606,Z1606⟩,⟨(R u57 Z2512 57),Z5620,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3613,Z6240,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3873,Z6704,(R u65 Z31 65)⟩,⟨Z938,(R Z4915 u114 114),Z7472,Z938⟩,⟨Z1957,Z5345,Z1957,Z1957⟩,⟨Z2848,(R Z5730 u109 109),Z2848,Z2848⟩⟩,⟨⟨Z297,Z4211,Z6815,Z297⟩,⟨(R u7 Z1149 7),(R (R Z5032 u109 109) u117 117),Z7776,(R u7 Z1149 7)⟩,⟨(R Z2131 u109 109),(R Z5439 u117 117),(R Z2131 u109 109),(R Z2131 u109 109)⟩,⟨(R u57 Z3034 57),(R (R Z5831 u109 109) u127 127),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u12 Z496 12),(R Z4402 u93 93),Z6980,(R u12 Z496 12)⟩,⟨(R u28 Z1407 28),(R (R (R Z5132 u36 36) u100 100) u114 114),(R u28 Z1407 28),(R u28 Z1407 28)⟩,⟨Z2310,(R Z5542 u93 93),Z2310,Z2310⟩,⟨Z3428,Z6007,Z3428,Z3428⟩⟩,⟨⟨(R u7 Z707 7),Z4563,Z7237,(R u7 Z707 7)⟩,⟨(R u65 Z1692 65),(R (R Z5229 u93 93) u114 114),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2630,(R Z5641 u114 114),Z2630,Z2630⟩,⟨Z3690,Z6316,Z3690,Z3690⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4055,Z6732,(R u65 Z66 65)⟩,⟨(R u28 Z979 28),(R (R Z4940 u36 36) u100 100),Z7532,(R u28 Z979 28)⟩,⟨(R u7 Z1987 7),Z5364,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u88 Z2911 88),(R Z5770 u117 117),(R u88 Z2911 88),(R u88 Z2911 88)⟩⟩,⟨⟨(R u7 Z335 7),(R Z4257 u93 93),Z6858,(R u7 Z335 7)⟩,⟨Z1235,(R Z5059 u93 93),Z7824,Z1235⟩,⟨Z2188,(R Z5460 u117 117),Z2188,Z2188⟩,⟨(R u62 (R u57 Z3125 57) 62),(R Z5851 u127 127),(R u62 (R u57 Z3125 57) 62),(R u62 (R u57 Z3125 57) 62)⟩⟩,⟨⟨(R u12 Z553 12),(R Z4439 u109 109),Z7056,(R u12 Z553 12)⟩,⟨Z1469,Z5155,Z1469,Z1469⟩,⟨Z2409,(R (R (R Z5573 u93 93) u114 114) u117 117),Z2409,Z2409⟩,⟨Z3491,Z6068,Z3491,Z3491⟩⟩,⟨⟨(R u12 Z776 12),(R (R Z4633 u109 109) u117 117),Z7287,(R u12 Z776 12)⟩,⟨Z1756,(R (R Z5248 u36 36) u100 100),Z1756,Z1756⟩,⟨Z2660,(R (R Z5660 u36 36) u100 100),Z2660,Z2660⟩,⟨Z3738,Z6404,Z3738,Z3738⟩⟩⟩,⟨⟨⟨Z141,Z4104,Z6757,Z141⟩,⟨Z1023,(R Z4972 u93 93),Z7599,Z1023⟩,⟨(R u71 Z2023 71),(R Z5390 u109 109),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u57 Z2948 57),(R (R Z5790 u109 109) u114 114),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z387,Z4304,Z6882,Z387⟩,⟨(R (R Z1337 u92 92) u94 94),Z5083,(R (R Z1337 u92 92) u94 94),(R (R Z1337 u92 92) u94 94)⟩,⟨Z2224,(R (R Z5505 u117 117) u127 127),Z2224,Z2224⟩,⟨(R Z3235 u64 64),(R Z5867 u127 127),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨Z609,(R (R (R Z4484 u36 36) u100 100) u109 109),Z7174,Z609⟩,⟨Z1557,Z5175,Z1557,Z1557⟩,⟨(R (R Z2477 u46 46) u64 64),(R (R (R Z5590 u36 36) u100 100) u109 109),(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,⟨Z3563,Z6168,Z3563,Z3563⟩⟩,⟨⟨(R u1 Z830 1),(R (R Z4680 u114 114) u117 117),Z7327,(R u1 Z830 1)⟩,⟨Z1805,(R Z5285 u109 109),Z1805,Z1805⟩,⟨Z2684,(R (R Z5677 u36 36) u100 100),Z2684,Z2684⟩,⟨Z3784,Z6480,Z3784,Z3784⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3833,Z6648,(R u65 Z19 65)⟩,⟨Z901,Z4724,Z7403,Z901⟩,⟨(R (R Z1922 u109 109) u117 117),(R Z5329 u93 93),(R (R Z1922 u109 109) u117 117),(R (R Z1922 u109 109) u117 117)⟩,⟨(R u126 Z2813 126),(R (R Z5699 u36 36) u100 100),(R u126 Z2813 126),(R u126 Z2813 126)⟩⟩,⟨⟨Z268,Z4172,Z6792,Z268⟩,⟨(R u88 Z1103 88),Z5005,Z7658,(R u88 Z1103 88)⟩,⟨(R Z2081 u100 100),(R (R (R Z5419 u36 36) u93 93) u100 100),(R Z2081 u100 100),(R Z2081 u100 100)⟩,⟨(R u126 (R u121 Z2997 121) 126),(R (R Z5819 u109 109) u117 117),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨Z473,Z4364,Z6933,Z473⟩,⟨Z1393,(R Z5119 u109 109),Z1393,Z1393⟩,⟨Z2269,(R (R (R (R Z5526 u36 36) u93 93) u100 100) u114 114),Z2269,Z2269⟩,⟨Z3375,Z5960,Z3375,Z3375⟩⟩,⟨⟨Z679,(R (R (R Z4512 u36 36) u100 100) u127 127),Z7218,Z679⟩,⟨(R (R Z1630 u24 24) u64 64),Z5205,(R (R Z1630 u24 24) u64 64),(R (R Z1630 u24 24) u64 64)⟩,⟨(R (R Z2556 u114 114) u117 117),(R Z5627 u109 109),(R (R Z2556 u114 114) u117 117),(R (R Z2556 u114 114) u117 117)⟩,⟨Z3642,Z6260,Z3642,Z3642⟩⟩⟩,⟨⟨⟨Z35,Z3877,Z6713,Z35⟩,⟨Z945,(R Z4920 u127 127),Z7477,Z945⟩,⟨Z1966,(R Z5351 u127 127),Z1966,Z1966⟩,⟨(R (R (R Z2873 u87 87) u117 117) u127 127),(R (R Z5742 u114 114) u127 127),(R (R (R Z2873 u87 87) u117 117) u127 127),(R (R (R Z2873 u87 87) u117 117) u127 127)⟩⟩,⟨⟨(R u7 Z305 7),(R Z4224 u109 109),Z6822,(R u7 Z305 7)⟩,⟨(R u88 Z1222 88),(R Z5041 u127 127),Z7784,(R u88 Z1222 88)⟩,⟨(R Z2161 u46 46),(R (R Z5445 u36 36) u100 100),(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨(R u121 Z3058 121),(R (R Z5836 u109 109) u127 127),(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨Z535,(R (R Z4407 u93 93) u117 117),Z7022,Z535⟩,⟨(R u28 (R u12 Z1411 12) 28),(R (R Z5136 u36 36) u100 100),(R u28 (R u12 Z1411 12) 28),(R u28 (R u12 Z1411 12) 28)⟩,⟨(R Z2319 u46 46),(R Z5549 u93 93),(R Z2319 u46 46),(R Z2319 u46 46)⟩,⟨Z3446,Z6020,Z3446,Z3446⟩⟩,⟨⟨(R u7 Z716 7),(R Z4590 u109 109),Z7261,(R u7 Z716 7)⟩,⟨(R u65 Z1700 65),(R Z5233 u93 93),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2640,(R Z5647 u117 117),Z2640,Z2640⟩,⟨Z3708,Z6336,Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4068 u93 93),Z6741,(R u65 Z70 65)⟩,⟨(R u28 Z990 28),(R Z4946 u114 114),Z7551,(R u28 Z990 28)⟩,⟨(R u7 Z1995 7),(R Z5376 u114 114),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u88 Z2920 88),(R Z5777 u114 114),(R u88 Z2920 88),(R u88 Z2920 88)⟩⟩,⟨⟨(R u7 Z341 7),(R (R Z4266 u36 36) u100 100),Z6866,(R u7 Z341 7)⟩,⟨(R u121 Z1265 121),Z5066,Z7838,(R u121 Z1265 121)⟩,⟨Z2202,(R Z5473 u109 109),Z2202,Z2202⟩,⟨(R (R u62 (R (R Z3194 u46 46) u54 54) 62) u64 64),(R Z5855 u114 114),(R (R u62 (R (R Z3194 u46 46) u54 54) 62) u64 64),(R (R u62 (R (R Z3194 u46 46) u54 54) 62) u64 64)⟩⟩,⟨⟨(R u12 Z557 12),Z4452,Z7076,(R u12 Z557 12)⟩,⟨(R u62 Z1504 62),(R Z5159 u114 114),(R u62 Z1504 62),(R u62 Z1504 62)⟩,⟨Z2426,(R Z5578 u93 93),Z2426,Z2426⟩,⟨Z3503,Z6092,Z3503,Z3503⟩⟩,⟨⟨Z799,(R Z4644 u109 109),Z7291,Z799⟩,⟨(R (R Z1762 u100 100) u114 114),(R (R (R Z5252 u36 36) u100 100) u114 114),(R (R Z1762 u100 100) u114 114),(R (R Z1762 u100 100) u114 114)⟩,⟨Z2664,(R (R (R Z5664 u36 36) u100 100) u109 109),Z2664,Z2664⟩,⟨Z3754,Z6428,Z3754,Z3754⟩⟩⟩,⟨⟨⟨(R (R Z189 u76 76) u100 100),Z4115,Z6761,(R (R Z189 u76 76) u100 100)⟩,⟨Z1038,(R Z4977 u93 93),Z7604,Z1038⟩,⟨Z2044,Z5400,Z2044,Z2044⟩,⟨(R u121 Z2954 121),(R Z5794 u109 109),(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨(R u1 Z405 1),(R Z4312 u127 127),Z6893,(R u1 Z405 1)⟩,⟨(R u28 Z1346 28),(R Z5087 u127 127),(R u28 Z1346 28),(R u28 Z1346 28)⟩,⟨Z2236,(R Z5510 u93 93),Z2236,Z2236⟩,⟨Z3321,(R (R Z5871 u117 117) u127 127),Z3321,Z3321⟩⟩,⟨⟨Z620,(R (R (R Z4490 u36 36) u100 100) u114 114),Z7183,Z620⟩,⟨Z1566,(R Z5181 u114 114),Z1566,Z1566⟩,⟨Z2487,(R (R (R Z5594 u36 36) u100 100) u117 117),Z2487,Z2487⟩,⟨Z3570,Z6184,Z3570,Z3570⟩⟩,⟨⟨(R u65 Z847 65),(R Z4686 u114 114),Z7337,(R u65 Z847 65)⟩,⟨(R Z1815 u100 100),(R (R Z5299 u114 114) u117 117),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨Z2710,(R (R (R (R Z5681 u36 36) u100 100) u109 109) u114 114),Z2710,Z2710⟩,⟨Z3803,Z6492,Z3803,Z3803⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3858,Z6664,(R u65 Z23 65)⟩,⟨(R Z913 u114 114),Z4905,Z7411,(R Z913 u114 114)⟩,⟨Z1928,(R Z5333 u93 93),Z1928,Z1928⟩,⟨Z2826,(R (R (R Z5703 u36 36) u100 100) u117 117),Z2826,Z2826⟩⟩,⟨⟨Z287,Z4184,Z6803,Z287⟩,⟨(R u88 Z1118 88),Z5010,Z7672,(R u88 Z1118 88)⟩,⟨(R u57 Z2089 57),(R Z5424 u93 93),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u57 Z3020 57),(R (R Z5823 u109 109) u114 114),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z485,(R (R (R Z4374 u36 36) u93 93) u100 100),Z6953,Z485⟩,⟨(R u28 Z1399 28),Z5124,(R u28 Z1399 28),(R u28 Z1399 28)⟩,⟨(R Z2289 u100 100),(R (R (R Z5530 u36 36) u93 93) u100 100),(R Z2289 u100 100),(R Z2289 u100 100)⟩,⟨Z3384,Z5976,Z3384,Z3384⟩⟩,⟨⟨Z691,(R Z4532 u114 114),Z7222,Z691⟩,⟨(R u1 Z1663 1),(R (R Z5210 u36 36) u100 100),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R Z2582 u54 54),Z5633,(R Z2582 u54 54),(R Z2582 u54 54)⟩,⟨Z3651,Z6276,Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3881,Z6717,(R u1 Z40 1)⟩,⟨(R Z966 u87 87),Z4927,Z7488,(R Z966 u87 87)⟩,⟨Z1973,(R (R (R Z5355 u36 36) u100 100) u109 109),Z1973,Z1973⟩,⟨(R (R (R Z2877 u87 87) u117 117) u127 127),Z5754,(R (R (R Z2877 u87 87) u117 117) u127 127),(R (R (R Z2877 u87 87) u117 117) u127 127)⟩⟩,⟨⟨(R u7 Z317 7),(R Z4232 u114 114),Z6828,(R u7 Z317 7)⟩,⟨(R u88 Z1226 88),(R Z5047 u117 117),Z7793,(R u88 Z1226 88)⟩,⟨Z2173,(R (R Z5449 u36 36) u100 100),Z2173,Z2173⟩,⟨Z3071,(R Z5841 u114 114),Z3071,Z3071⟩⟩,⟨⟨(R (R Z544 u76 76) u79 79),(R (R Z4418 u93 93) u127 127),Z7038,(R (R Z544 u76 76) u79 79)⟩,⟨(R u28 Z1416 28),(R Z5144 u117 117),(R u28 Z1416 28),(R u28 Z1416 28)⟩,⟨(R u126 Z2390 126),(R (R Z5559 u93 93) u109 109),(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3452,Z6036,Z3452,Z3452⟩⟩,⟨⟨(R u7 Z723 7),Z4614,Z7265,(R u7 Z723 7)⟩,⟨Z1706,Z5237,Z1706,Z1706⟩,⟨Z2647,(R Z5651 u127 127),Z2647,Z2647⟩,⟨Z3715,Z6352,Z3715,Z3715⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4084,Z6745,(R u7 (R u1 Z89 1) 7)⟩,⟨(R u88 Z1002 88),(R Z4951 u127 127),Z7569,(R u88 Z1002 88)⟩,⟨(R u71 Z2010 71),Z5380,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u57 Z2938 57),Z5781,(R u57 Z2938 57),(R u57 Z2938 57)⟩⟩,⟨⟨(R u88 (R u71 Z363 71) 88),Z4276,Z6871,(R u88 (R u71 Z363 71) 88)⟩,⟨(R u121 Z1277 121),Z5075,Z7848,(R u121 Z1277 121)⟩,⟨Z2210,(R (R Z5487 u109 109) u127 127),Z2210,Z2210⟩,⟨(R (R u126 (R Z3210 u94 94) 126) u128 128),(R (R (R Z5859 u114 114) u117 117) u127 127),(R (R u126 (R Z3210 u94 94) 126) u128 128),(R (R u126 (R Z3210 u94 94) 126) u128 128)⟩⟩,⟨⟨(R u28 (R u12 Z563 12) 28),(R (R Z4471 u36 36) u100 100),Z7101,(R u28 (R u12 Z563 12) 28)⟩,⟨(R u62 Z1513 62),(R Z5164 u127 127),(R u62 Z1513 62),(R u62 Z1513 62)⟩,⟨(R (R (R Z2450 u79 79) u109 109) u127 127),(R (R Z5582 u93 93) u117 117),(R (R (R Z2450 u79 79) u109 109) u127 127),(R (R (R Z2450 u79 79) u109 109) u127 127)⟩,⟨Z3519,Z6108,Z3519,Z3519⟩⟩,⟨⟨(R (R Z806 u76 76) u79 79),(R Z4660 u117 117),Z7295,(R (R Z806 u76 76) u79 79)⟩,⟨Z1779,(R (R Z5256 u36 36) u100 100),Z1779,Z1779⟩,⟨Z2668,(R (R (R Z5668 u36 36) u100 100) u117 117),Z2668,Z2668⟩,⟨Z3762,Z6444,Z3762,Z3762⟩⟩⟩,⟨⟨⟨Z194,Z4126,Z6772,Z194⟩,⟨Z1047,Z4989,Z7618,Z1047⟩,⟨Z2054,(R Z5405 u114 114),Z2054,Z2054⟩,⟨(R u121 Z2958 121),Z5799,(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨(R u65 Z422 65),(R (R Z4322 u36 36) u100 100),Z6902,(R u65 Z422 65)⟩,⟨Z1358,(R Z5102 u93 93),Z1358,Z1358⟩,⟨Z2240,(R Z5514 u93 93),Z2240,Z2240⟩,⟨Z3326,Z5890,Z3326,Z3326⟩⟩,⟨⟨(R (R (R Z649 u79 79) u93 93) u109 109),(R (R Z4495 u36 36) u100 100),Z7189,(R (R (R Z649 u79 79) u93 93) u109 109)⟩,⟨Z1577,(R (R Z5189 u117 117) u127 127),Z1577,Z1577⟩,⟨Z2495,Z5606,Z2495,Z2495⟩,⟨Z3589,Z6208,Z3589,Z3589⟩⟩,⟨⟨(R u65 Z854 65),(R Z4696 u117 117),Z7367,(R u65 Z854 65)⟩,⟨Z1876,(R Z5307 u117 117),Z1876,Z1876⟩,⟨(R (R Z2716 u100 100) u114 114),(R (R (R Z5685 u36 36) u100 100) u109 109),(R (R Z2716 u100 100) u114 114),(R (R Z2716 u100 100) u114 114)⟩,⟨Z3809,Z6584,Z3809,Z3809⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3825,Z6604,(R u1 Z7 1)⟩,⟨Z877,(R Z4708 u127 127),Z7383,Z877⟩,⟨Z1894,(R Z5313 u93 93),Z1894,Z1894⟩,⟨Z2735,(R (R (R Z5692 u36 36) u100 100) u127 127),Z2735,Z2735⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z4140,Z6784,(R u71 (R u65 Z221 65) 71)⟩,⟨(R (R (R Z1075 u87 87) u93 93) u117 117),(R (R (R Z4994 u36 36) u100 100) u109 109),Z7624,(R (R (R Z1075 u87 87) u93 93) u117 117)⟩,⟨Z2070,(R Z5411 u127 127),Z2070,Z2070⟩,⟨(R u121 Z2963 121),(R Z5810 u127 127),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z440,Z4350,Z6917,Z440⟩,⟨Z1384,(R Z5112 u93 93),Z1384,Z1384⟩,⟨(R u12 Z2246 12),(R Z5519 u93 93),(R u12 Z2246 12),(R u12 Z2246 12)⟩,⟨Z3341,Z5918,Z3341,Z3341⟩⟩,⟨⟨Z654,(R (R Z4502 u36 36) u100 100),Z7198,Z654⟩,⟨(R (R (R (R Z1603 u79 79) u87 87) u93 93) u127 127),(R (R Z5196 u36 36) u100 100),(R (R (R (R Z1603 u79 79) u87 87) u93 93) u127 127),(R (R (R (R Z1603 u79 79) u87 87) u93 93) u127 127)⟩,⟨(R Z2506 u128 128),Z5615,(R Z2506 u128 128),(R Z2506 u128 128)⟩,⟨Z3609,Z6228,Z3609,Z3609⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3863,Z6688,(R u65 Z28 65)⟩,⟨Z928,Z4911,Z7459,Z928⟩,⟨Z1951,(R (R Z5339 u93 93) u127 127),Z1951,Z1951⟩,⟨Z2836,(R Z5711 u114 114),Z2836,Z2836⟩⟩,⟨⟨Z294,(R (R Z4205 u36 36) u100 100),Z6811,Z294⟩,⟨(R u7 Z1145 7),Z5019,Z7687,(R u7 Z1145 7)⟩,⟨(R u121 Z2119 121),(R (R Z5430 u93 93) u127 127),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u57 Z3031 57),(R (R Z5828 u109 109) u117 117),(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R Z490 u76 76),(R Z4393 u93 93),Z6976,(R Z490 u76 76)⟩,⟨(R u28 (R u12 Z1404 12) 28),(R (R Z5129 u36 36) u100 100),(R u28 (R u12 Z1404 12) 28),(R u28 (R u12 Z1404 12) 28)⟩,⟨(R (R Z2294 u76 76) u100 100),(R (R Z5538 u93 93) u117 117),(R (R Z2294 u76 76) u100 100),(R (R Z2294 u76 76) u100 100)⟩,⟨Z3415,Z6004,Z3415,Z3415⟩⟩,⟨⟨(R Z702 u94 94),(R Z4552 u127 127),Z7232,(R Z702 u94 94)⟩,⟨(R u1 Z1677 1),(R Z5225 u93 93),(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨Z2620,(R Z5638 u114 114),Z2620,Z2620⟩,⟨Z3675,Z6296,Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z3918 u93 93),Z6725,(R u65 Z63 65)⟩,⟨(R u28 Z972 28),Z4935,Z7498,(R u28 Z972 28)⟩,⟨(R u7 Z1981 7),(R (R Z5360 u36 36) u100 100),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R (R (R Z2904 u24 24) u54 54) u64 64),(R Z5760 u127 127),(R (R (R Z2904 u24 24) u54 54) u64 64),(R (R (R Z2904 u24 24) u54 54) u64 64)⟩⟩,⟨⟨(R u71 Z329 71),Z4248,Z6853,(R u71 Z329 71)⟩,⟨(R u88 (R Z1231 u87 87) 88),Z5054,Z7817,(R u88 (R Z1231 u87 87) 88)⟩,⟨Z2185,Z5455,Z2185,Z2185⟩,⟨(R Z3121 u92 92),(R Z5847 u117 117),(R Z3121 u92 92),(R Z3121 u92 92)⟩⟩,⟨⟨(R u12 Z550 12),Z4428,Z7052,(R u12 Z550 12)⟩,⟨Z1459,(R Z5151 u114 114),Z1459,Z1459⟩,⟨Z2402,(R (R (R Z5565 u93 93) u109 109) u127 127),Z2402,Z2402⟩,⟨Z3475,Z6048,Z3475,Z3475⟩⟩,⟨⟨(R u12 Z771 12),(R (R Z4628 u109 109) u114 114),Z7275,(R u12 Z771 12)⟩,⟨(R Z1734 u36 36),Z5244,(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨Z2656,(R (R (R Z5657 u36 36) u100 100) u114 114),Z2656,Z2656⟩,⟨Z3733,Z6384,Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4099 u114 114),Z6751,(R u71 (R u65 Z125 65) 71)⟩,⟨Z1012,(R (R (R Z4967 u36 36) u93 93) u100 100),Z7576,Z1012⟩,⟨(R u71 Z2019 71),Z5385,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u57 Z2945 57),Z5786,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u88 (R u71 Z368 71) 88),Z4296,Z6878,(R u88 (R u71 Z368 71) 88)⟩,⟨Z1313,(R Z5080 u109 109),Z1313,Z1313⟩,⟨Z2220,(R Z5502 u127 127),Z2220,Z2220⟩,⟨(R Z3232 u64 64),(R Z5864 u117 117),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨Z602,(R (R Z4478 u36 36) u100 100),Z7147,Z602⟩,⟨(R u62 Z1520 62),(R (R Z5171 u109 109) u127 127),(R u62 Z1520 62),(R u62 Z1520 62)⟩,⟨Z2459,(R (R Z5587 u36 36) u100 100),Z2459,Z2459⟩,⟨Z3530,Z6148,Z3530,Z3530⟩⟩,⟨⟨(R u1 Z817 1),(R Z4672 u127 127),Z7323,(R u1 Z817 1)⟩,⟨Z1791,(R Z5271 u114 114),Z1791,Z1791⟩,⟨Z2677,(R (R Z5673 u36 36) u100 100),Z2677,Z2677⟩,⟨Z3780,Z6468,Z3780,Z3780⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3829,Z6636,(R u1 Z16 1)⟩,⟨Z888,(R Z4716 u117 117),Z7387,Z888⟩,⟨(R Z1919 u109 109),(R Z5323 u117 117),(R Z1919 u109 109),(R Z1919 u109 109)⟩,⟨(R Z2743 u54 54),(R (R (R Z5696 u36 36) u100 100) u114 114),(R Z2743 u54 54),(R Z2743 u54 54)⟩⟩,⟨⟨Z247,Z4156,Z6789,Z247⟩,⟨(R (R Z1098 u24 24) u54 54),(R (R Z4999 u36 36) u100 100),Z7632,(R (R Z1098 u24 24) u54 54)⟩,⟨(R Z2078 u100 100),Z5415,(R Z2078 u100 100),(R Z2078 u100 100)⟩,⟨(R u62 (R u57 Z2971 57) 62),(R Z5816 u127 127),(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨Z459,Z4358,Z6926,Z459⟩,⟨(R Z1390 u92 92),Z5116,(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨(R u12 Z2255 12),(R (R (R Z5523 u36 36) u93 93) u100 100),(R u12 Z2255 12),(R u12 Z2255 12)⟩,⟨Z3359,Z5942,Z3359,Z3359⟩⟩,⟨⟨(R Z675 u46 46),(R (R Z4508 u36 36) u100 100),Z7202,(R Z675 u46 46)⟩,⟨(R u28 Z1607 28),Z5201,(R u28 Z1607 28),(R u28 Z1607 28)⟩,⟨(R u57 Z2518 57),(R Z5621 u117 117),(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3615,Z6244,Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3874,Z6708,(R u65 Z32 65)⟩,⟨Z940,(R Z4917 u117 117),Z7474,Z940⟩,⟨Z1960,(R Z5346 u114 114),Z1960,Z1960⟩,⟨Z2850,(R (R Z5731 u109 109) u127 127),Z2850,Z2850⟩⟩,⟨⟨Z298,Z4212,Z6817,Z298⟩,⟨(R u88 Z1219 88),(R (R Z5035 u109 109) u127 127),Z7779,(R u88 Z1219 88)⟩,⟨Z2136,Z5441,Z2136,Z2136⟩,⟨(R u121 Z3046 121),(R (R Z5832 u109 109) u117 117),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u12 Z499 12),(R Z4404 u93 93),Z6981,(R u12 Z499 12)⟩,⟨(R u28 (R u12 Z1408 12) 28),(R (R Z5133 u36 36) u100 100),(R u28 (R u12 Z1408 12) 28),(R u28 (R u12 Z1408 12) 28)⟩,⟨Z2313,(R Z5544 u93 93),Z2313,Z2313⟩,⟨Z3441,Z6008,Z3441,Z3441⟩⟩,⟨⟨(R u7 Z710 7),(R Z4576 u117 117),Z7257,(R u7 Z710 7)⟩,⟨(R u65 Z1694 65),(R Z5230 u93 93),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2632,(R Z5643 u117 117),Z2632,Z2632⟩,⟨Z3691,Z6324,Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4056,Z6733,(R u65 Z67 65)⟩,⟨Z980,Z4941,Z7533,Z980⟩,⟨(R u7 Z1990 7),Z5368,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u88 Z2914 88),Z5772,(R u88 Z2914 88),(R u88 Z2914 88)⟩⟩,⟨⟨(R u7 Z336 7),(R Z4259 u93 93),Z6859,(R u7 Z336 7)⟩,⟨(R u57 Z1242 57),Z5060,Z7831,(R u57 Z1242 57)⟩,⟨Z2189,Z5462,Z2189,Z2189⟩,⟨(R u62 (R u57 Z3129 57) 62),(R Z5852 u127 127),(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩⟩,⟨⟨(R u28 (R u12 Z554 12) 28),(R Z4440 u109 109),Z7062,(R u28 (R u12 Z554 12) 28)⟩,⟨Z1470,(R Z5156 u127 127),Z1470,Z1470⟩,⟨Z2413,(R (R Z5575 u93 93) u114 114),Z2413,Z2413⟩,⟨Z3498,Z6076,Z3498,Z3498⟩⟩,⟨⟨(R u12 Z777 12),(R (R Z4636 u109 109) u117 117),Z7288,(R u12 Z777 12)⟩,⟨(R (R Z1759 u100 100) u114 114),(R (R Z5249 u36 36) u100 100),(R (R Z1759 u100 100) u114 114),(R (R Z1759 u100 100) u114 114)⟩,⟨Z2661,(R (R Z5661 u36 36) u100 100),Z2661,Z2661⟩,⟨Z3739,Z6416,Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R u12 Z158 12),(R Z4108 u117 117),Z6758,(R u12 Z158 12)⟩,⟨Z1027,(R (R Z4973 u93 93) u114 114),Z7601,Z1027⟩,⟨Z2024,(R Z5394 u109 109),Z2024,Z2024⟩,⟨(R u121 Z2950 121),(R Z5791 u109 109),(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨(R u1 Z392 1),Z4306,Z6883,(R u1 Z392 1)⟩,⟨(R Z1339 u94 94),(R Z5084 u117 117),(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨Z2225,(R Z5507 u127 127),Z2225,Z2225⟩,⟨Z3317,(R Z5868 u127 127),Z3317,Z3317⟩⟩,⟨⟨Z612,(R (R Z4486 u36 36) u100 100),Z7175,Z612⟩,⟨Z1560,Z5176,Z1560,Z1560⟩,⟨(R (R Z2480 u46 46) u64 64),(R (R Z5591 u36 36) u100 100),(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,⟨Z3564,Z6172,Z3564,Z3564⟩⟩,⟨⟨(R u65 Z840 65),(R Z4682 u114 114),Z7329,(R u65 Z840 65)⟩,⟨Z1808,(R Z5290 u109 109),Z1808,Z1808⟩,⟨Z2697,(R (R Z5678 u36 36) u100 100),Z2697,Z2697⟩,⟨Z3786,Z6484,Z3786,Z3786⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3835,Z6652,(R u65 Z20 65)⟩,⟨Z904,(R Z4730 u127 127),Z7404,Z904⟩,⟨(R (R Z1923 u109 109) u117 117),(R Z5330 u93 93),(R (R Z1923 u109 109) u117 117),(R (R Z1923 u109 109) u117 117)⟩,⟨(R u126 Z2818 126),(R (R Z5700 u36 36) u100 100),(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨Z269,(R Z4174 u117 117),Z6798,Z269⟩,⟨(R u88 Z1105 88),(R Z5006 u114 114),Z7659,(R u88 Z1105 88)⟩,⟨(R Z2082 u100 100),(R Z5420 u93 93),(R Z2082 u100 100),(R Z2082 u100 100)⟩,⟨(R u126 (R u121 Z2998 121) 126),(R Z5820 u109 109),(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨Z476,(R Z4366 u127 127),Z6934,Z476⟩,⟨(R u28 Z1395 28),Z5120,(R u28 Z1395 28),(R u28 Z1395 28)⟩,⟨Z2271,(R (R (R Z5527 u36 36) u93 93) u100 100),Z2271,Z2271⟩,⟨Z3378,Z5964,Z3378,Z3378⟩⟩,⟨⟨Z680,(R Z4524 u109 109),Z7219,Z680⟩,⟨(R u88 Z1640 88),Z5206,(R u88 Z1640 88),(R u88 Z1640 88)⟩,⟨Z2563,(R Z5629 u109 109),Z2563,Z2563⟩,⟨Z3644,Z6264,Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3878,Z6714,(R u1 Z36 1)⟩,⟨Z952,Z4921,Z7478,Z952⟩,⟨Z1969,(R (R Z5352 u36 36) u100 100),Z1969,Z1969⟩,⟨(R (R Z2874 u87 87) u117 117),Z5745,(R (R Z2874 u87 87) u117 117),(R (R Z2874 u87 87) u117 117)⟩⟩,⟨⟨(R u7 Z306 7),Z4227,Z6823,(R u7 Z306 7)⟩,⟨(R u88 Z1223 88),(R Z5042 u114 114),Z7785,(R u88 Z1223 88)⟩,⟨(R Z2162 u46 46),(R (R (R Z5446 u36 36) u100 100) u109 109),(R Z2162 u46 46),(R Z2162 u46 46)⟩,⟨(R u121 Z3059 121),(R (R Z5837 u109 109) u127 127),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R (R Z540 u76 76) u79 79),(R (R Z4408 u93 93) u117 117),Z7023,(R (R Z540 u76 76) u79 79)⟩,⟨(R u28 Z1412 28),(R (R (R Z5137 u36 36) u100 100) u127 127),(R u28 Z1412 28),(R u28 Z1412 28)⟩,⟨(R Z2320 u46 46),(R (R Z5551 u93 93) u109 109),(R Z2320 u46 46),(R Z2320 u46 46)⟩,⟨Z3447,Z6024,Z3447,Z3447⟩⟩,⟨⟨(R u7 Z719 7),(R Z4592 u109 109),Z7262,(R u7 Z719 7)⟩,⟨(R u65 Z1701 65),(R (R Z5234 u93 93) u127 127),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2643,(R Z5648 u117 117),Z2643,Z2643⟩,⟨Z3710,Z6340,Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4074 u36 36) u100 100),Z6742,(R u65 Z71 65)⟩,⟨(R u88 Z997 88),Z4947,Z7552,(R u88 Z997 88)⟩,⟨(R u7 Z1996 7),Z5377,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u88 Z2923 88),(R (R Z5778 u114 114) u127 127),(R u88 Z2923 88),(R u88 Z2923 88)⟩⟩,⟨⟨(R u7 Z343 7),(R (R Z4267 u36 36) u100 100),Z6868,(R u7 Z343 7)⟩,⟨(R u121 Z1270 121),Z5071,Z7842,(R u121 Z1270 121)⟩,⟨Z2206,(R Z5480 u127 127),Z2206,Z2206⟩,⟨(R u126 Z3197 126),(R (R Z5856 u114 114) u127 127),(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨(R u28 (R u12 Z558 12) 28),(R Z4456 u117 117),Z7079,(R u28 (R u12 Z558 12) 28)⟩,⟨(R u62 Z1507 62),Z5160,(R u62 Z1507 62),(R u62 Z1507 62)⟩,⟨Z2427,(R Z5579 u93 93),Z2427,Z2427⟩,⟨Z3505,Z6100,Z3505,Z3505⟩⟩,⟨⟨Z800,(R (R Z4646 u109 109) u127 127),Z7292,Z800⟩,⟨(R Z1763 u114 114),(R (R Z5253 u36 36) u100 100),(R Z1763 u114 114),(R Z1763 u114 114)⟩,⟨Z2665,(R (R Z5665 u36 36) u100 100),Z2665,Z2665⟩,⟨Z3756,Z6432,Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R Z190 u100 100),Z4116,Z6763,(R Z190 u100 100)⟩,⟨Z1041,(R (R Z4978 u93 93) u127 127),Z7609,Z1041⟩,⟨Z2050,(R Z5402 u127 127),Z2050,Z2050⟩,⟨(R u121 Z2955 121),(R (R Z5795 u109 109) u127 127),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4313 u93 93),Z6895,(R u65 Z415 65)⟩,⟨(R u28 Z1347 28),Z5089,(R u28 Z1347 28),(R u28 Z1347 28)⟩,⟨Z2237,(R Z5511 u93 93),Z2237,Z2237⟩,⟨Z3322,(R Z5872 u127 127),Z3322,Z3322⟩⟩,⟨⟨Z621,(R (R (R Z4491 u36 36) u100 100) u114 114),Z7185,Z621⟩,⟨Z1568,(R (R Z5182 u114 114) u127 127),Z1568,Z1568⟩,⟨Z2489,(R (R Z5595 u36 36) u100 100),Z2489,Z2489⟩,⟨Z3572,Z6188,Z3572,Z3572⟩⟩,⟨⟨(R u65 Z849 65),(R Z4688 u114 114),Z7342,(R u65 Z849 65)⟩,⟨(R Z1816 u100 100),(R Z5301 u114 114),(R Z1816 u100 100),(R Z1816 u100 100)⟩,⟨(R (R Z2713 u100 100) u114 114),(R (R (R Z5682 u36 36) u100 100) u109 109),(R (R Z2713 u100 100) u114 114),(R (R Z2713 u100 100) u114 114)⟩,⟨Z3805,Z6572,Z3805,Z3805⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3859,Z6668,(R u65 Z24 65)⟩,⟨(R Z914 u114 114),(R Z4907 u93 93),Z7417,(R Z914 u114 114)⟩,⟨Z1931,(R (R Z5334 u93 93) u114 114),Z1931,Z1931⟩,⟨Z2827,(R (R (R (R Z5704 u36 36) u100 100) u117 117) u127 127),Z2827,Z2827⟩⟩,⟨⟨Z288,(R Z4188 u127 127),Z6805,Z288⟩,⟨Z1121,(R Z5015 u114 114),Z7673,Z1121⟩,⟨(R u57 Z2093 57),(R Z5426 u93 93),(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R u57 Z3021 57),(R (R (R Z5824 u109 109) u114 114) u117 117),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨Z486,(R (R (R Z4376 u36 36) u93 93) u100 100),Z6959,Z486⟩,⟨(R u28 (R u12 Z1400 12) 28),Z5125,(R u28 (R u12 Z1400 12) 28),(R u28 (R u12 Z1400 12) 28)⟩,⟨(R (R Z2290 u76 76) u100 100),(R (R (R (R Z5531 u36 36) u93 93) u100 100) u127 127),(R (R Z2290 u76 76) u100 100),(R (R Z2290 u76 76) u100 100)⟩,⟨Z3385,Z5980,Z3385,Z3385⟩⟩,⟨⟨Z693,(R Z4539 u117 117),Z7223,Z693⟩,⟨(R u1 Z1666 1),(R Z5218 u117 117),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R Z2585 u54 54),(R Z5634 u117 117),(R Z2585 u54 54),(R Z2585 u54 54)⟩,⟨Z3661,Z6280,Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3882,Z6718,(R u1 Z41 1)⟩,⟨Z967,(R Z4929 u109 109),Z7489,Z967⟩,⟨Z1974,(R (R Z5356 u36 36) u100 100),Z1974,Z1974⟩,⟨Z2878,(R Z5755 u114 114),Z2878,Z2878⟩⟩,⟨⟨(R u71 Z318 71),Z4236,Z6849,(R u71 Z318 71)⟩,⟨(R u88 Z1227 88),Z5049,Z7795,(R u88 Z1227 88)⟩,⟨Z2175,(R (R (R Z5450 u36 36) u100 100) u117 117),Z2175,Z2175⟩,⟨(R Z3092 u64 64),(R (R Z5842 u114 114) u127 127),(R Z3092 u64 64),(R Z3092 u64 64)⟩⟩,⟨⟨(R Z545 u79 79),(R (R Z4420 u93 93) u127 127),Z7040,(R Z545 u79 79)⟩,⟨Z1449,Z5146,Z1449,Z1449⟩,⟨(R u126 Z2391 126),(R (R Z5561 u93 93) u109 109),(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3454,Z6040,Z3454,Z3454⟩⟩,⟨⟨(R u7 Z725 7),(R Z4618 u127 127),Z7266,(R u7 Z725 7)⟩,⟨Z1712,Z5240,Z1712,Z1712⟩,⟨Z2648,(R Z5652 u127 127),Z2648,Z2648⟩,⟨Z3716,Z6356,Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4088,Z6747,(R u7 (R u1 Z99 1) 7)⟩,⟨(R u88 Z1003 88),(R Z4952 u93 93),Z7571,(R u88 Z1003 88)⟩,⟨(R u71 Z2012 71),(R Z5381 u127 127),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u57 Z2939 57),(R Z5782 u127 127),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u71 Z364 71),Z4278,Z6872,(R u71 Z364 71)⟩,⟨(R Z1282 u93 93),(R (R Z5076 u36 36) u100 100),Z7849,(R Z1282 u93 93)⟩,⟨Z2212,(R Z5490 u117 117),Z2212,Z2212⟩,⟨Z3228,(R Z5860 u114 114),Z3228,Z3228⟩⟩,⟨⟨(R u12 Z564 12),(R (R Z4472 u36 36) u100 100),Z7112,(R u12 Z564 12)⟩,⟨(R u62 Z1515 62),(R Z5165 u109 109),(R u62 Z1515 62),(R u62 Z1515 62)⟩,⟨(R (R (R Z2451 u79 79) u109 109) u127 127),(R (R (R Z5583 u93 93) u117 117) u127 127),(R (R (R Z2451 u79 79) u109 109) u127 127),(R (R (R Z2451 u79 79) u109 109) u127 127)⟩,⟨Z3521,Z6112,Z3521,Z3521⟩⟩,⟨⟨(R (R Z807 u76 76) u79 79),Z4667,Z7301,(R (R Z807 u76 76) u79 79)⟩,⟨(R Z1787 u36 36),(R (R (R Z5257 u36 36) u100 100) u127 127),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨Z2670,(R (R Z5669 u36 36) u100 100),Z2670,Z2670⟩,⟨Z3763,Z6448,Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4128,Z6773,(R u7 (R u1 Z195 1) 7)⟩,⟨Z1049,(R Z4990 u127 127),Z7619,Z1049⟩,⟨(R Z2055 u36 36),(R Z5406 u114 114),(R Z2055 u36 36),(R Z2055 u36 36)⟩,⟨(R u121 Z2959 121),Z5800,(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z4324 u36 36) u100 100),Z6909,(R u65 Z424 65)⟩,⟨Z1359,(R (R (R Z5103 u36 36) u93 93) u100 100),Z1359,Z1359⟩,⟨Z2241,(R (R Z5515 u93 93) u114 114),Z2241,Z2241⟩,⟨Z3328,Z5894,Z3328,Z3328⟩⟩,⟨⟨(R (R Z650 u93 93) u109 109),(R (R Z4496 u36 36) u100 100),Z7193,(R (R Z650 u93 93) u109 109)⟩,⟨Z1578,Z5190,Z1578,Z1578⟩,⟨Z2498,(R Z5609 u109 109),Z2498,Z2498⟩,⟨Z3591,Z6212,Z3591,Z3591⟩⟩,⟨⟨(R u65 Z856 65),Z4698,Z7369,(R u65 Z856 65)⟩,⟨Z1879,(R Z5308 u117 117),Z1879,Z1879⟩,⟨(R Z2717 u100 100),(R (R (R (R Z5686 u36 36) u100 100) u109 109) u127 127),(R Z2717 u100 100),(R Z2717 u100 100)⟩,⟨Z3820,Z6588,Z3820,Z3820⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38889 ok38889)
