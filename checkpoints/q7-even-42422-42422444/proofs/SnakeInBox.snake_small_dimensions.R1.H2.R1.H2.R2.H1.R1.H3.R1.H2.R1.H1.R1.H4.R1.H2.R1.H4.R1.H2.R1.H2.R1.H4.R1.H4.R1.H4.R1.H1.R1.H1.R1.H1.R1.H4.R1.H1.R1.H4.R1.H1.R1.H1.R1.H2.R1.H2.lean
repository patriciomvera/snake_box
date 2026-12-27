import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H4_R1_H1_R1_H1_R1_H2_R1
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
private def s34606 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 125351036977163) (lf 57349) (lf 57349)) (node (lf 15302172834) (lf 136347495350324) (lf 15302172834) (lf 15302172834)) (node (lf 15101206673) (lf 9150666049822886068324) (lf 15101206673) (lf 15101206673)) (node (lf 7986798647) (lf 7305766428382346068006) (lf 7986798647) (lf 7986798647))) (node (node (lf 1433759) (lf 7895981166252251250712) (lf 1433759) (lf 1433759)) (node (lf 3288719403) (lf 1035953265466703924) (lf 3288719403) (lf 3288719403)) (node (lf 122610245066955) (lf 5682263784414951669772) (lf 122610245066955) (lf 122610245066955)) (node (lf 3326241) (lf 8560226103384309628990) (lf 3326241) (lf 3326241))) (node (node (lf 711652314142883974) (lf 1008889887871205400) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 105015911211163) (lf 1053944574500143162) (lf 105015911211163) (lf 105015911211163)) (node (lf 1892455) (lf 8781695095570539806740) (lf 1892455) (lf 1892455)) (lf 3244383)) (node (node (lf 87971467526284) (lf 1008900880973856812) (lf 87971467526284) (lf 87971467526284)) (node (lf 14430036163) (lf 1117018059967332416) (lf 14430036163) (lf 14430036163)) (node (lf 62129856929895) (lf 8560027928508030550048) (lf 62129856929895) (lf 62129856929895)) (lf 85765396856843))) (node (node (node (lf 1597587) (lf 1026937269984591883) (lf 1597587) (lf 1597587)) (node (lf 3288653833) (lf 117653516058676) (lf 3288653833) (lf 3288653833)) (node (lf 14698569875) (lf 828743704423596040) (lf 14698569875) (lf 14698569875)) (node (lf 1720444884026638398) (lf 8560181056392919564330) (lf 1720444884026638398) (lf 1720444884026638398))) (node (node (lf 14026940557) (lf 1053925882802372632) (lf 14026940557) (lf 14026940557)) (node (lf 16040452267) (lf 918836583665713206) (lf 16040452267) (lf 16040452267)) (node (lf 105785658228184424664186958) (lf 6272568601973985820684) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (lf 3326257)) (node (node (lf 88520954929301) (lf 954848888547082268) (lf 88520954929301) (lf 88520954929301)) (node (lf 368669) (lf 8486529196882861523002) (lf 368669) (lf 368669)) (node (lf 128108608413863) (lf 7674593214670058078230) (lf 128108608413863) (lf 128108608413863)) (lf 3424615)) (node (node (lf 10671579287) (lf 8412553061706957799468) (lf 10671579287) (lf 10671579287)) (node (lf 1663051) (lf 8855446073854818779212) (lf 1663051) (lf 1663051)) (node (lf 132507192058031) (lf 936849888300892192) (lf 132507192058031) (lf 132507192058031)) (lf 112155286732811))) (node (node (node (lf 1122313) (lf 1053962166686400523) (lf 1122313) (lf 1122313)) (node (lf 102816082665643) (lf 1117004865827602484) (lf 102816082665643) (lf 102816082665643)) (node (lf 135804653068487) (lf 8191093033839028895752) (lf 135804653068487) (lf 135804653068487)) (node (lf 3326217) (lf 8560181059691454447664) (lf 3326217) (lf 3326217))) (node (node (lf 10403111059) (lf 963853888912883736) (lf 10403111059) (lf 10403111059)) (node (lf 91882494649641645491191824) (lf 128649974513718) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 6510338081) (lf 828753600296828940) (lf 6510338081) (lf 6510338081)) (lf 3547567)) (node (node (lf 85231410240267290920763402) (lf 1116978477548355612) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 4362592289) (lf 981901273039798336) (lf 4362592289) (lf 4362592289)) (node (lf 66528037642343) (lf 7305766419586253045782) (lf 66528037642343) (lf 66528037642343)) (lf 3506545)) (node (node (lf 88521357631641) (lf 8265096202707324796972) (lf 88521357631641) (lf 88521357631641)) (node (lf 182524299550794) (lf 8486529211176512684116) (lf 182524299550794) (lf 182524299550794)) (node (lf 16175194345) (lf 8191102056431446442020) (lf 16175194345) (lf 16175194345)) (lf 4295409675))) (node (node (node (lf 112710479126669) (lf 6346382606463792283672) (lf 112710479126669) (lf 112710479126669)) (node (lf 3020251173) (lf 1080981565829988404) (lf 3020251173) (lf 3020251173)) (node (lf 8120967253) (lf 855785093397463048) (lf 8120967253) (lf 8120967253)) (node (lf 3162391) (lf 936859785516154954) (lf 3162391) (lf 3162391))) (node (node (lf 117108525670547) (lf 8855392002071987912728) (lf 117108525670547) (lf 117108525670547)) (node (lf 1387137825643986964) (lf 1117015860944044086) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 15369789603) (lf 7010456383720266088468) (lf 15369789603) (lf 15369789603)) (lf 3260753)) (node (node (lf 1286173) (lf 8265096193911231774748) (lf 1286173) (lf 1286173)) (node (lf 1679555) (lf 1008926169741606976) (lf 1679555) (lf 1679555)) (node (lf 1117024664621465828) (lf 7674593216869081333786) (lf 1117024664621465828) (lf 1117024664621465828)) (lf 3383707)) (node (node (lf 11476967587) (lf 1026915281496997932) (lf 11476967587) (lf 11476967587)) (node (lf 7449731143) (lf 1117010363788755030) (lf 7449731143) (lf 7449731143)) (node (lf 1666396739890462770) (lf 8560226089090658467876) (lf 1666396739890462770) (lf 1666396739890462770)) (lf 1008908580172857402)))) (node (node (node (node (lf 548869) (lf 131950455947328) (lf 548869) (lf 548869)) (node (lf 3691372583) (lf 954865381221548084) (lf 3691372583) (lf 3691372583)) (node (lf 1728595) (lf 1080990362862747750) (lf 1728595) (lf 1728595)) (node (lf 16577781975) (lf 8191246172719034187814) (lf 16577781975) (lf 16577781975))) (node (node (lf 2214731789) (lf 8633850929201975492632) (lf 2214731789) (lf 2214731789)) (node (lf 3154468903) (lf 125352782102580) (lf 3154468903) (lf 3154468903)) (node (lf 122060489244874) (lf 6272559594774731063308) (lf 122060489244874) (lf 122060489244874)) (node (lf 3408169) (lf 8560226107782356140102) (lf 3408169) (lf 3408169))) (node (node (lf 963857191810515078) (lf 774704901304713244) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 104466155389082) (lf 7822338323837052616762) (lf 104466155389082) (lf 104466155389082)) (node (lf 61029808136231) (lf 7010483406417541988374) (lf 61029808136231) (lf 61029808136231)) (lf 3375457)) (node (node (lf 4228128799) (lf 1080958476085526572) (lf 4228128799) (lf 4228128799)) (node (lf 1035945575395639430) (lf 1117019159478976576) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 62129856897071) (lf 8191102054232423186464) (lf 62129856897071) (lf 62129856897071)) (lf 954848891969896476))) (node (node (node (lf 1409359877) (lf 116556688949259) (lf 1409359877) (lf 1409359877)) (node (lf 7046832165) (lf 126450682822708) (lf 7046832165) (lf 7046832165)) (node (lf 14295916693) (lf 7674539163777948139528) (lf 14295916693) (lf 14295916693)) (node (lf 16644964576) (lf 8560226092389193351210) (lf 16644964576) (lf 16644964576))) (node (node (lf 11879587985) (lf 83567179120664) (lf 11879587985) (lf 11879587985)) (node (lf 1450033) (lf 1008908577555300406) (lf 1450033) (lf 1450033)) (node (lf 105785658223678075989245982) (lf 828747003226963980) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (lf 3506485)) (node (node (lf 101715631349911) (lf 1026906483658752028) (lf 101715631349911) (lf 101715631349911)) (node (lf 35738356211759) (lf 1116994970625966138) (lf 35738356211759) (lf 35738356211759)) (node (lf 135805726941351) (lf 828759098526138390) (lf 135805726941351) (lf 135805726941351)) (lf 3441003)) (node (node (lf 14966579351) (lf 918828887084367916) (lf 14966579351) (lf 14966579351)) (node (lf 99740291233317385788735498) (lf 8265105231896812109908) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 131957436268718) (lf 7674701306558673305632) (lf 131957436268718) (lf 131957436268718)) (lf 117653515960331))) (node (node (node (lf 10268844169) (lf 1053965465221333003) (lf 10268844169) (lf 10268844169)) (node (lf 129205167038635) (lf 1008922871206674484) (lf 129205167038635) (lf 129205167038635)) (node (lf 1108007568553951430) (lf 828753600028393480) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 3293453) (lf 8781650074967428808752) (lf 3293453) (lf 3293453))) (node (node (lf 14161240211) (lf 1035911484024553496) (lf 14161240211) (lf 14161240211)) (node (lf 131953275027628) (lf 954875276826345526) (lf 131953275027628) (lf 131953275027628)) (node (lf 15101321425) (lf 828759097855049740) (lf 15101321425) (lf 15101321425)) (lf 3260743)) (node (node (lf 102815008792731) (lf 837755301054070812) (lf 102815008792731) (lf 102815008792731)) (node (lf 1597507) (lf 1053958868151468096) (lf 1597507) (lf 1597507)) (node (lf 7584161893) (lf 8560181045397803286550) (lf 7584161893) (lf 7584161893)) (lf 3473779)) (node (node (lf 123705863938193) (lf 8043744281021662281772) (lf 123705863938193) (lf 123705863938193)) (node (lf 114912724082829) (lf 9150666041026793046100) (lf 114912724082829) (lf 114912724082829)) (node (lf 16175194289) (lf 7674638258362913259556) (lf 16175194289) (lf 16175194289)) (lf 123151745204235))) (node (node (node (lf 112160656195725) (lf 7526974227183351070744) (lf 112160656195725) (lf 112160656195725)) (node (lf 26941055082509) (lf 1026940568519524404) (lf 26941055082509) (lf 26941055082509)) (node (lf 1549304248956272724) (lf 1044936277747367944) (lf 1549304248956272724) (lf 1549304248956272724)) (node (lf 3293463) (lf 1044949475108126800) (lf 3293463) (lf 3293463))) (node (node (lf 116558434312338) (lf 8265105198911463276568) (lf 116558434312338) (lf 116558434312338)) (node (lf 11437512780695877238806) (lf 1080990361923141686) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 15772442819) (lf 7674566191972782178324) (lf 15772442819) (lf 15772442819)) (lf 3490133)) (node (node (lf 1946378253) (lf 8265105201110486532124) (lf 1946378253) (lf 1946378253)) (node (lf 15369609411) (lf 1080983764853276736) (lf 15369609411) (lf 15369609411)) (node (lf 1630363545429098538) (lf 7674638252865355120666) (lf 1630363545429098538) (lf 1630363545429098538)) (lf 3506559)) (node (node (lf 12013854883) (lf 1080958477025542188) (lf 12013854883) (lf 12013854883)) (node (lf 62128917192781) (lf 8855473106447699329120) (lf 62128917192781) (lf 62128917192781)) (node (lf 1859795) (lf 828755801064947750) (lf 1859795) (lf 1859795)) (lf 1116994971229945914)))) (node (node (node (node (lf 548875) (lf 9060728896) (lf 548875) (lf 548875)) (node (lf 95668720124038) (lf 1026922976333217844) (lf 95668720124038) (lf 95668720124038)) (node (lf 14430150867) (lf 1117021358905032810) (lf 14430150867) (lf 14430150867)) (node (lf 16712130793) (lf 8560289140584953397286) (lf 16712130793) (lf 16712130793))) (node (node (lf 3288473609) (lf 83567179104280) (lf 3288473609) (lf 3288473609)) (node (lf 7449468967) (lf 126452293746740) (lf 7449468967) (lf 7449468967)) (node (lf 999919527894007962) (lf 7305577262904345001996) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3195179) (lf 8560289163674697580624) (lf 3195179) (lf 3195179))) (node (node (lf 1677910037) (lf 7895981168451274506268) (lf 1677910037) (lf 1677910037)) (node (lf 483381) (lf 9150539925943575281722) (lf 483381) (lf 483381)) (node (lf 131407277777123) (lf 8560009908611962896406) (lf 131407277777123) (lf 131407277777123)) (lf 3375461)) (node (node (lf 6375596059) (lf 94562295398444) (lf 6375596059) (lf 6375596059)) (node (lf 15638077639) (lf 128651317035072) (lf 15638077639) (lf 15638077639)) (node (lf 61030076833839) (lf 7305703374689027883040) (lf 61030076833839) (lf 61030076833839)) (lf 94562295316491))) (node (node (node (lf 73735) (lf 1026938369496236043) (lf 73735) (lf 73735)) (node (lf 1333122666856742920) (lf 8456241204) (lf 1333122666856742920) (lf 1333122666856742920)) (node (lf 6376054855) (lf 7010483398720960593928) (lf 6376054855) (lf 6376054855)) (node (lf 3350935) (lf 999900284157935664) (lf 3350935) (lf 3350935))) (node (node (lf 1204243) (lf 1116976278525100056) (lf 1204243) (lf 1204243)) (node (lf 7583703087) (lf 1116994970222805046) (lf 7583703087) (lf 7583703087)) (node (lf 122610245099679) (lf 7674539165976971395084) (lf 122610245099679) (lf 122610245099679)) (lf 3424567)) (node (node (lf 101715094446217) (lf 1116978477548339228) (lf 101715094446217) (lf 101715094446217)) (node (lf 96111964126363120197550110) (lf 1008918473160097856) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 8781695141208057757862) (lf 8560081966206000955414) (lf 8781695141208057757862) (lf 8781695141208057757862)) (lf 3285391)) (node (node (lf 35736342732825) (lf 1008900880973955116) (lf 35736342732825) (lf 35736342732825)) (node (lf 129207314768067) (lf 9150548947436481200212) (lf 129207314768067) (lf 129207314768067)) (node (lf 62129856913489) (lf 8191291205416773091360) (lf 62129856913489) (lf 62129856913489)) (lf 125351036878859))) (node (node (node (lf 352267) (lf 123153758814219) (lf 352267) (lf 352267)) (node (lf 837765199746654370) (lf 1080980466318344244) (lf 837765199746654370) (lf 837765199746654370)) (node (lf 1108007568553853078) (lf 8560036922513145774088) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 3244303) (lf 999903583229689918) (lf 3244303) (lf 3244303))) (node (node (lf 46731190542357) (lf 7896125281440327368728) (lf 46731190542357) (lf 46731190542357)) (node (lf 131953275011216) (lf 1117009263874179126) (lf 131953275011216) (lf 131953275011216)) (node (lf 123709957996704) (lf 999900281742016524) (lf 123709957996704) (lf 123709957996704)) (lf 3342667)) (node (node (lf 120409073885339) (lf 981870486714056732) (lf 120409073885339) (lf 120409073885339)) (node (lf 1663171) (lf 981902372551442496) (lf 1663171) (lf 1663171)) (node (lf 136904835916005) (lf 8560226081394077073430) (lf 136904835916005) (lf 136904835916005)) (lf 3424633)) (node (node (lf 1008894837821505688) (lf 8634040091381441675308) (lf 1008894837821505688) (lf 1008894837821505688)) (node (lf 5436465227) (lf 8486511197877514797142) (lf 5436465227) (lf 5436465227)) (node (lf 16174948529) (lf 891813892295540772) (lf 16174948529) (lf 16174948529)) (lf 131948911968267))) (node (node (node (lf 647199) (lf 8412417942723020161048) (lf 647199) (lf 647199)) (node (lf 95119232770189) (lf 1117012562409111604) (lf 95119232770189) (lf 95119232770189)) (node (lf 1549304248956256280) (lf 8560145008904202862600) (lf 1549304248956256280) (lf 1549304248956256280)) (node (lf 3244315) (lf 1071984267011932264) (lf 3244315) (lf 3244315))) (node (node (lf 84022336846697872777953286) (lf 9150548914451132366872) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 16644513944) (lf 136347898544182) (lf 16644513944) (lf 16644513944)) (node (lf 195720049893474) (lf 8560081965106489327636) (lf 195720049893474) (lf 195720049893474)) (lf 3342681)) (node (node (lf 88521223397525) (lf 8855473069064303984668) (lf 88521223397525) (lf 88521223397525)) (node (lf 1876181) (lf 1035951066443415616) (lf 1876181) (lf 1876181)) (node (lf 131407411962027) (lf 999900282681540634) (lf 131407411962027) (lf 131407411962027)) (lf 83567178874887)) (node (node (lf 8338730055520019054755) (lf 116553870131252) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 12396716473473078771728) (lf 1080987064327864416) (lf 12396716473473078771728) (lf 12396716473473078771728)) (node (lf 2023543) (lf 8560081975002093977638) (lf 2023543) (lf 2023543)) (lf 116553870213131)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1080976068271767563) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1035923583015338118) (lf 1116994970222805044) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 14698602707) (lf 6124949611188743929864) (lf 14698602707) (lf 14698602707)) (node (lf 69826438225983) (lf 891813892698193962) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 5436219409) (lf 981868287690702872) (lf 5436219409) (lf 5436219409)) (node (lf 12819243183) (lf 1117024657037197364) (lf 12819243183) (lf 12819243183)) (node (lf 69825498701911) (lf 8559955859918876213260) (lf 69825498701911) (lf 69825498701911)) (lf 3326251)) (node (node (lf 18143619751945) (lf 85765531271196) (lf 18143619751945) (lf 18143619751945)) (node (lf 532525) (lf 963872583295090746) (lf 532525) (lf 532525)) (node (lf 131407277777095) (lf 8191093041535610290198) (lf 131407277777095) (lf 131407277777095)) (lf 3506533)) (node (node (lf 10805829787) (lf 94566456148012) (lf 10805829787) (lf 10805829787)) (node (lf 1712265) (lf 8486457149184428113996) (lf 1712265) (lf 1712265)) (node (lf 110621361578709332299202606) (lf 8781442900588476366880) (lf 110621361578709332299202606) (lf 110621361578709332299202606)) (lf 102263641554996))) (node (node (node (lf 1122439) (lf 117656804900950) (lf 1122439) (lf 1122439)) (node (lf 90067113590792198824411146) (lf 1026932871938015284) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 52232641372183) (lf 6272631650169745866760) (lf 52232641372183) (lf 52232641372183)) (node (lf 3178761) (lf 7674701315354766327856) (lf 3178761) (lf 3178761))) (node (node (lf 10134659219) (lf 8264979098121896673304) (lf 10134659219) (lf 10134659219)) (node (lf 62126769446957) (lf 119852807749686) (lf 62126769446957) (lf 62126769446957)) (node (lf 123160269340830) (lf 7010483400919983849484) (lf 123160269340830) (lf 123160269340830)) (lf 3309887)) (node (node (lf 828746454143238280) (lf 954848888547098652) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 105015844126878) (lf 1080976068271767616) (lf 105015844126878) (lf 105015844126878)) (node (lf 1908841) (lf 936849887629803542) (lf 1908841) (lf 1908841)) (lf 3408241)) (node (node (lf 87045020344130017658339344) (lf 1080958476085624876) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 1053962173263995074) (lf 8486511196778003169364) (lf 1053962173263995074) (lf 1053962173263995074)) (node (lf 1657386792662138960) (lf 8781695102167609573408) (lf 1657386792662138960) (lf 1657386792662138960)) (lf 136348502523956))) (node (node (node (lf 81000833945388945089052676) (lf 1080992560946429959) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 1417261) (lf 1008923970718318644) (lf 1417261) (lf 1417261)) (node (lf 5839167513) (lf 7010555456314998652936) (lf 5839167513) (lf 5839167513)) (node (lf 3178773) (lf 936857586492899398) (lf 3178773) (lf 3178773))) (node (node (lf 83418980732527781374738436) (lf 7896161310237346398232) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 12550824099) (lf 1117010363385823286) (lf 12550824099) (lf 12550824099)) (node (lf 7181492323) (lf 8191264172823892541452) (lf 7181492323) (lf 7181492323)) (lf 3490125)) (node (node (lf 120409073868947) (lf 1053928081825726492) (lf 120409073868947) (lf 120409073868947)) (node (lf 14161600707) (lf 1053959967663112256) (lf 14161600707) (lf 14161600707)) (node (lf 16712016103) (lf 828750302701420570) (lf 16712016103) (lf 16712016103)) (lf 3187075)) (node (node (lf 1335331) (lf 8855419034664868462636) (lf 1335331) (lf 1335331)) (node (lf 5302214727) (lf 8486529212276024311894) (lf 5302214727) (lf 5302214727)) (node (lf 974899) (lf 1071957877390688292) (lf 974899) (lf 974899)) (lf 918836583665713163))) (node (node (node (lf 1302673) (lf 774702702281457688) (lf 1302673) (lf 1302673)) (node (lf 96768634470540) (lf 1053965465221333044) (lf 96768634470540) (lf 96768634470540)) (node (lf 1558297154224275530) (lf 8560226073697495678984) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3178785) (lf 8781541996272953114686) (lf 3178785) (lf 3178785))) (node (node (lf 84023517546408279781031942) (lf 8412724187497681911832) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 1531963) (lf 981886979388473402) (lf 1531963) (lf 1531963)) (node (lf 195720049893412) (lf 7674701299961603538964) (lf 195720049893412) (lf 195720049893412)) (lf 3473755)) (node (node (lf 720662262378037388) (lf 918828887084269612) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 12027664488512300269574) (lf 123153758814272) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 130857656139946) (lf 8191291202118238208026) (lf 130857656139946) (lf 130857656139946)) (lf 1008889885857349643)) (node (node (lf 6778429477) (lf 125351036895284) (lf 6778429477) (lf 6778429477)) (node (lf 14027432081) (lf 9150621013826612281444) (lf 14027432081) (lf 14027432081)) (node (lf 8121147447) (lf 936849888703545382) (lf 8121147447) (lf 8121147447)) (lf 123151745286151))))) (node (node (node (node (node (lf 90117) (lf 126452897726528) (lf 90117) (lf 90117)) (node (lf 125355869642914) (lf 8456159284) (lf 125355869642914) (lf 125355869642914)) (node (lf 16174948497) (lf 1080989263351119972) (lf 16174948497) (lf 16174948497)) (node (lf 7986667575) (lf 7674701309857208188966) (lf 7986667575) (lf 7986667575))) (node (node (lf 95668115996806) (lf 8264916047727113371672) (lf 95668115996806) (lf 95668115996806)) (node (lf 3288719399) (lf 1053967664244621364) (lf 3288719399) (lf 3288719399)) (node (lf 122610245066907) (lf 5903624713299868942348) (lf 122610245066907) (lf 122610245066907)) (node (lf 3227943) (lf 8560289153779092930622) (lf 3227943) (lf 3227943))) (node (node (lf 7895918115861830975622) (lf 8486529178191163850776) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 102816351084699) (lf 1080966172667019322) (lf 102816351084699) (lf 102816351084699)) (node (lf 61029942616135) (lf 828747003898052630) (lf 61029942616135) (lf 61029942616135)) (lf 3277151)) (node (node (lf 1302559) (lf 1026915279751774252) (lf 1302559) (lf 1302559)) (node (lf 15503777987) (lf 125352782102592) (lf 15503777987) (lf 15503777987)) (node (lf 69826572574827) (lf 6494001599448057430048) (lf 69826572574827) (lf 69826572574827)) (lf 85770967187484))) (node (node (node (lf 1597603) (lf 1117009263874179079) (lf 1597603) (lf 1597603)) (node (lf 7046832167) (lf 119852807749684) (lf 7046832167) (lf 7046832167)) (node (lf 8043744303020015894674) (lf 828744803935240200) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 2040049) (lf 8191264189316566958122) (lf 2040049) (lf 2040049))) (node (node (lf 10805715081) (lf 1080947480969248792) (lf 10805715081) (lf 10805715081)) (node (lf 12819226791) (lf 954865381221548086) (lf 12819226791) (lf 12819226791)) (node (lf 105784551419033653416149022) (lf 6493929530858903093260) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 3391797)) (node (node (lf 84122774184073) (lf 963856087936040988) (lf 84122774184073) (lf 84122774184073)) (node (lf 1564735) (lf 8855464078357723643962) (lf 1564735) (lf 1564735)) (node (lf 131407143526599) (lf 8191102048734865047574) (lf 131407143526599) (lf 131407143526599)) (lf 3457383)) (node (node (lf 12819095707) (lf 8486340038001930223660) (lf 12819095707) (lf 12819095707)) (node (lf 58829979623499) (lf 9150666036628746534988) (lf 58829979623499) (lf 58829979623499)) (node (lf 131407411994799) (lf 999900283084193824) (lf 131407411994799) (lf 131407411994799)) (lf 116557292929076))) (node (node (node (lf 1140924421) (lf 1080983764853276683) (lf 1140924421) (lf 1140924421)) (node (lf 129204361732267) (lf 112158642372660) (lf 129204361732267) (lf 129204361732267)) (node (lf 122609976533143) (lf 8560027915313891016712) (lf 122609976533143) (lf 122609976533143)) (node (lf 3178765) (lf 8781560002974881234992) (lf 3178765) (lf 3178765))) (node (node (lf 12013723795) (lf 981868287690801176) (lf 12013723795) (lf 12013723795)) (node (lf 132503030849709) (lf 131948912050230) (lf 132503030849709) (lf 132503030849709)) (node (lf 53332689952801) (lf 8560036924712169029644) (lf 53332689952801) (lf 53332689952801)) (lf 3162439)) (node (node (lf 85232590831888008332066826) (lf 85770363125788) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 35738356162593) (lf 1008922871206674496) (lf 35738356162593) (lf 35738356162593)) (node (lf 7584161895) (lf 7674701301061115166742) (lf 7584161895) (lf 7584161895)) (lf 3359091)) (node (node (lf 123705863954589) (lf 8634031084182186917932) (lf 123705863954589) (lf 123705863954589)) (node (lf 1495239061920104460) (lf 9150611997831264501844) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 132507192074449) (lf 8560036937906308562980) (lf 132507192074449) (lf 132507192074449)) (lf 112155286749195))) (node (node (node (lf 112711552868493) (lf 702645108243398680) (lf 112711552868493) (lf 112711552868493)) (node (lf 24741897609229) (lf 1117010363385823284) (lf 24741897609229) (lf 24741897609229)) (node (lf 6510256153) (lf 891813890416492552) (lf 6510256153) (lf 6510256153)) (node (lf 3211543) (lf 999910180299456586) (lf 3211543) (lf 3211543))) (node (node (lf 117108525703317) (lf 9150539907251877609496) (lf 117108525703317) (lf 117108525703317)) (node (lf 34638307581975) (lf 123153758814262) (lf 34638307581975) (lf 34638307581975)) (node (lf 15772475619) (lf 7674539170375017906196) (lf 15772475619) (lf 15772475619)) (lf 3342673)) (node (node (lf 18143888236565) (lf 8412670146501176623132) (lf 18143888236565) (lf 18143888236565)) (node (lf 1745091) (lf 1026940568519524416) (lf 1745091) (lf 1745091)) (node (lf 1925227) (lf 7674611231267590848538) (lf 1925227) (lf 1925227)) (lf 3408255)) (node (node (lf 12013838499) (lf 8855473077860397006892) (lf 12013838499) (lf 12013838499)) (node (lf 7449862223) (lf 9150593986731289870426) (lf 7449862223) (lf 7449862223)) (node (lf 2023651) (lf 8781587017975575740452) (lf 2023651) (lf 2023651)) (lf 1026922976333217803)))) (node (node (node (node (lf 155655) (lf 131948912050187) (lf 155655) (lf 155655)) (node (lf 6912663591) (lf 963872580610506804) (lf 6912663591) (lf 6912663591)) (node (lf 5839167571) (lf 1117019159881777254) (lf 5839167571) (lf 5839167571)) (node (lf 136356019618006) (lf 8781559997477323096102) (lf 136356019618006) (lf 136356019618006))) (node (node (lf 3288473613) (lf 774702707247513624) (lf 3288473613) (lf 3288473613)) (node (lf 4228243499) (lf 1053968763756265524) (lf 4228243499) (lf 4228243499)) (node (lf 122060489244826) (lf 6493920523659648335884) (lf 122060489244826) (lf 122060489244826)) (node (lf 3457321) (lf 8560289158177139441734) (lf 3457321) (lf 3457321))) (node (node (lf 1253401) (lf 6862963500321660567580) (lf 1253401) (lf 1253401)) (node (lf 102816283967642) (lf 7896161328929044070458) (lf 102816283967642) (lf 102816283967642)) (node (lf 108203214782563847118798918) (lf 7305631311597431685142) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3408225)) (node (node (lf 6375612447) (lf 1116987273641361452) (lf 6375612447) (lf 6375612447)) (node (lf 1712327) (lf 126452293746752) (lf 1712327) (lf 1712327)) (node (lf 69826572574799) (lf 8560036935707285307424) (lf 69826572574799) (lf 69826572574799)) (lf 963856091224653852))) (node (node (node (lf 2483101701) (lf 981902375571374166) (lf 2483101701) (lf 2483101701)) (node (lf 7046733833) (lf 128649974513716) (lf 7046733833) (lf 7046733833)) (node (lf 14295908500) (lf 6051252706886319079432) (lf 14295908500) (lf 14295908500)) (node (lf 3195139) (lf 855785096081817648) (lf 3195139) (lf 3195139))) (node (node (lf 14027071633) (lf 954846689523843096) (lf 14027071633) (lf 14027071633)) (node (lf 3288719405) (lf 1026922976333217846) (lf 3288719405) (lf 3288719405)) (node (lf 123710025195735) (lf 7010456379322219577356) (lf 123710025195735) (lf 123710025195735)) (lf 3522869)) (node (node (lf 101715094462601) (lf 1035913683047710748) (lf 101715094462601) (lf 101715094462601)) (node (lf 69823350956087) (lf 954875276826345536) (lf 69823350956087) (lf 69823350956087)) (node (lf 131407143297191) (lf 7305703369191469744150) (lf 131407143297191) (lf 131407143297191)) (lf 3457387)) (node (node (lf 14966841503) (lf 954857684640202796) (lf 14966841503) (lf 14966841503)) (node (lf 120410282221763) (lf 8412679184486756958292) (lf 120410282221763) (lf 120410282221763)) (node (lf 131957436235950) (lf 8191210140623480274976) (lf 131957436235950) (lf 131957436235950)) (lf 119852807651339))) (node (node (node (lf 83572548509830) (lf 1080987063388209163) (lf 83572548509830) (lf 83572548509830)) (node (lf 129204361715875) (lf 1026937269984591924) (lf 129204361715875) (lf 129204361715875)) (node (lf 999917328870719638) (lf 7010510420318724866056) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 3326221) (lf 891817192172601406) (lf 3326221) (lf 3326221))) (node (node (lf 7748434236364146507923) (lf 1053925882802470936) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1080961229026328720) (lf 1117004865827602486) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 123710025113761) (lf 855785093665898508) (lf 123710025113761) (lf 123710025113761)) (lf 3293511)) (node (node (lf 120407194837147) (lf 918820090991345692) (lf 120407194837147) (lf 120407194837147)) (node (lf 5033746499) (lf 1080980466318344256) (lf 5033746499) (lf 5033746499)) (node (lf 8121032805) (lf 8781541974282720559126) (lf 8121032805) (lf 8121032805)) (lf 3252619)) (node (node (lf 123705863905425) (lf 8265105209906579554348) (lf 123705863905425) (lf 123705863905425)) (node (lf 13758980237) (lf 1117009264277127252) (lf 13758980237) (lf 13758980237)) (node (lf 132507191877809) (lf 8191147092427720228900) (lf 132507191877809) (lf 132507191877809)) (lf 126452897726518))) (node (node (node (lf 112161729937549) (lf 7895909108658213191704) (lf 112161729937549) (lf 112161729937549)) (node (lf 3288702989) (lf 1035947767908483124) (lf 3288702989) (lf 3288702989)) (node (lf 1549291054145634328) (lf 1071957875511640072) (lf 1549291054145634328) (lf 1549291054145634328)) (node (lf 3326231) (lf 1071971072872398928) (lf 3326231) (lf 3326231))) (node (node (lf 116558702747794) (lf 8412679151501408124952) (lf 116558702747794) (lf 116558702747794)) (node (lf 93696104730988573316399126) (lf 126452293746742) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 15772442787) (lf 828753600833699860) (lf 15772442787) (lf 15772442787)) (lf 3178841)) (node (node (lf 18143888187405) (lf 8412724189696705167388) (lf 18143888187405) (lf 18143888187405)) (node (lf 15369674947) (lf 1117012562409111616) (lf 15369674947) (lf 15369674947)) (node (lf 1630363545428901930) (lf 855785094605422618) (lf 1630363545428901930) (lf 1630363545428901930)) (lf 3539327)) (node (node (lf 15235080355) (lf 102258474139700) (lf 15235080355) (lf 15235080355)) (node (lf 62127843418129) (lf 1035951068054077536) (lf 62127843418129) (lf 62127843418129)) (node (lf 1859763) (lf 828759099599880230) (lf 1859763) (lf 1859763)) (lf 102263642112058)))) (node (node (node (node (lf 286739) (lf 8456241163) (lf 286739) (lf 286739)) (node (lf 1035923583015338118) (lf 1035930175722176564) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 14698586323) (lf 1117024657439916144) (lf 14698586323) (lf 14698586323)) (node (lf 16712130745) (lf 8781650069469870669862) (lf 16712130745) (lf 16712130745))) (node (node (lf 5435957257) (lf 918817891967991832) (lf 5435957257) (lf 5435957257)) (node (lf 7449600047) (lf 1080992560946430004) (lf 7449600047) (lf 7449600047)) (node (lf 1826911) (lf 7453151215494289850380) (lf 1826911) (lf 1826911)) (node (lf 3244331) (lf 8781650092559614853200) (lf 3244331) (lf 3244331))) (node (node (lf 18143619768329) (lf 8264916049926136627228) (lf 18143619768329) (lf 18143619768329)) (node (lf 483373) (lf 954865384040333370) (lf 483373) (lf 483373)) (node (lf 128108608643271) (lf 6272631657866327261206) (lf 128108608643271) (lf 128108608643271)) (lf 3391845)) (node (node (lf 4228112407) (lf 981879282806997036) (lf 4228112407) (lf 4228112407)) (node (lf 14027382921) (lf 1117024657037197376) (lf 14027382921) (lf 14027382921)) (node (lf 69826438324303) (lf 7674638256163890004000) (lf 69826438324303) (lf 69826438324303)) (lf 1026915279751708683))) (node (node (node (lf 188423) (lf 1053959967663112203) (lf 188423) (lf 188423)) (node (lf 1333122667527847944) (lf 954875276826345524) (lf 1333122667527847944) (lf 1333122667527847944)) (node (lf 6376054807) (lf 7674566185375712411656) (lf 6376054807) (lf 6376054807)) (node (lf 3449251) (lf 1044936280431722544) (lf 3449251) (lf 3449251))) (node (node (lf 1543675923) (lf 837753097870065688) (lf 1543675923) (lf 1543675923)) (node (lf 62126769446959) (lf 112155286831158) (lf 62126769446959) (lf 62126769446959)) (node (lf 123160269373654) (lf 8191048000041778364428) (lf 123160269373654) (lf 123160269373654)) (lf 3473719)) (node (node (lf 101715631349897) (lf 85770363109404) (lf 101715631349897) (lf 101715631349897)) (node (lf 105015844126878) (lf 1026932871938015296) (lf 105015844126878) (lf 105015844126878)) (node (lf 9076843046387410583718) (lf 855785094336987158) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 3309935)) (node (node (lf 53328528777241) (lf 1026915279751872556) (lf 53328528777241) (lf 53328528777241)) (node (lf 119860459299010) (lf 963886876946251860) (lf 119860459299010) (lf 119860459299010)) (node (lf 62129856913457) (lf 8560226086891635212320) (lf 62129856913457) (lf 62129856913457)) (lf 126452897726516))) (node (node (node (lf 614411) (lf 1117018060974129252) (lf 614411) (lf 614411)) (node (lf 1053937981860438178) (lf 1117009263874179124) (lf 1053937981860438178) (lf 1053937981860438178)) (node (lf 9076798001593970114710) (lf 8781397851398063046664) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3260687) (lf 1044939579503476798) (lf 3260687) (lf 3260687))) (node (node (lf 46732801155093) (lf 8412634115505134338072) (lf 46732801155093) (lf 46732801155093)) (node (lf 1466419) (lf 116556688949302) (lf 1466419) (lf 1466419)) (node (lf 1859683) (lf 1044936278015803404) (lf 1859683) (lf 1859683)) (lf 3375437)) (node (node (lf 102815008776339) (lf 1008892084880932892) (lf 102815008776339) (lf 102815008776339)) (node (lf 1728707) (lf 1008923970718318656) (lf 1728707) (lf 1728707)) (node (lf 15638257893) (lf 8560289131788860375062) (lf 15638257893) (lf 15638257893)) (lf 3449251)) (node (node (lf 1008894837821505680) (lf 8855401020266358947884) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 5436465223) (lf 8855446079352376918102) (lf 5436465223) (lf 5436465223)) (node (lf 1085498367650955440) (lf 936849888569327652) (lf 1085498367650955440) (lf 1085498367650955440)) (lf 9060728886))) (node (node (node (lf 647215) (lf 8486204919017992585240) (lf 647215) (lf 647215)) (node (lf 97318390243469) (lf 119855223881780) (lf 97318390243469) (lf 97318390243469)) (node (lf 1794139) (lf 8191246156226359771144) (lf 1794139) (lf 1794139)) (node (lf 3277083) (lf 7674737351848366751806) (lf 3277083) (lf 3277083))) (node (node (lf 84023517438318590189256710) (lf 963853891597418520) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 16644513944) (lf 918836583665762362) (lf 16644513944) (lf 16644513944)) (node (lf 1603338648727339044) (lf 855785094202769428) (lf 1603338648727339044) (lf 1603338648727339044)) (lf 3359067)) (node (node (lf 88521223397517) (lf 94561624293420) (lf 88521223397517) (lf 88521223397517)) (node (lf 15369674957) (lf 1053965465221333056) (lf 15369674957) (lf 15369674957)) (node (lf 131407411765419) (lf 7674701303260138422298) (lf 131407411765419) (lf 131407411765419)) (lf 83571943931928)) (node (node (lf 1351717) (lf 117653515976756) (lf 1351717) (lf 1351717)) (node (lf 12396716473473078755344) (lf 1117015861346893920) (lf 12396716473473078755344) (lf 12396716473473078755344)) (node (lf 8523817079) (lf 855785095410728998) (lf 8523817079) (lf 8523817079)) (lf 117656804573248)))) (node (node (node (node (lf 1204359) (lf 112158642372619) (lf 1204359) (lf 1204359)) (node (lf 3288653861) (lf 102263037575220) (lf 3288653861) (lf 3288653861)) (node (lf 14430134467) (lf 6272523563778688778248) (lf 14430134467) (lf 14430134467)) (node (lf 1720444884563640414) (lf 936849888971980842) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 9731940489) (lf 1008889885857579032) (lf 9731940489) (lf 9731940489)) (node (lf 16040468655) (lf 131949851967540) (lf 16040468655) (lf 16040468655)) (node (lf 69825364451415) (lf 8781316788803793485836) (lf 69825364451415) (lf 69825364451415)) (lf 3178801)) (node (node (lf 2214797333) (lf 837755296490618908) (lf 2214797333) (lf 2214797333)) (node (lf 532509) (lf 8486484160886587736122) (lf 532509) (lf 532509)) (node (lf 131407277777063) (lf 8560027923010472411158) (lf 131407277777063) (lf 131407277777063)) (lf 3539301)) (node (node (lf 10805829783) (lf 837764092986343468) (lf 10805829783) (lf 10805829783)) (node (lf 1908873) (lf 8855392030659290234956) (lf 1908873) (lf 1908873)) (node (lf 110621361574202983892762670) (lf 855785095008075808) (lf 110621361574202983892762670) (lf 110621361574202983892762670)) (lf 102258474123275))) (node (node (node (lf 1237127) (lf 117656200593419) (lf 1237127) (lf 1237127)) (node (lf 90068884478223274941366282) (lf 1035940071326974004) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 122609976631495) (lf 6493992579054663139336) (lf 122609976631495) (lf 122609976631495)) (node (lf 3211529) (lf 8191210149419573297200) (lf 3211529) (lf 3211529))) (node (node (lf 10403094675) (lf 8486340027006813945880) (lf 10403094675) (lf 10403094675)) (node (lf 7583834161) (lf 123151745286198) (lf 7583834161) (lf 7583834161)) (node (lf 122610177982622) (lf 7674566187574735667212) (lf 122610177982622) (lf 122610177982622)) (lf 3350935)) (node (node (lf 828750302635278472) (lf 963856087936057372) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 12819218590) (lf 1117004865827602496) (lf 12819218590) (lf 12819218590)) (node (lf 62129454243941) (lf 999900282413105174) (lf 62129454243941) (lf 62129454243941)) (lf 3441009)) (node (node (lf 87046200935750735069642768) (lf 1116987273641459756) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 128657491845314) (lf 8855446078252865290324) (lf 128657491845314) (lf 128657491845314)) (node (lf 1657386792662138928) (lf 6494001601647080685604) (lf 1657386792662138928) (lf 1657386792662138928)) (lf 136347495333899))) (node (node (node (lf 81000834017446539126980612) (lf 131950456062064) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 26941055131685) (lf 1026938369496236084) (lf 26941055131685) (lf 26941055131685)) (node (lf 8120967255) (lf 7674638242969750470664) (lf 8120967255) (lf 8120967255)) (node (lf 3195157) (lf 999907981276201030) (lf 3195157) (lf 3195157))) (node (node (lf 83418980840616371656237074) (lf 8265096191712208519192) (lf 83418980840616371656237074) (lf 83418980840616371656237074)) (node (lf 12550824083) (lf 117656200593462) (lf 12550824083) (lf 12550824083)) (node (lf 15504023779) (lf 8781559983183671934988) (lf 15504023779) (lf 15504023779)) (lf 3178833)) (node (node (lf 837756402579759250) (lf 1080949679992602652) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 15235342531) (lf 1080981565829988416) (lf 15235342531) (lf 15235342531)) (node (lf 16175145189) (lf 7010483408616565243930) (lf 16175145189) (lf 16175145189)) (lf 3219847)) (node (node (lf 2885984291) (lf 8412724198492798189612) (lf 2885984291) (lf 2885984291)) (node (lf 6375989323) (lf 8855491115348650704982) (lf 6375989323) (lf 6375989323)) (node (lf 811091) (lf 7674701308757696561188) (lf 811091) (lf 811091)) (lf 954865384644313146))) (node (node (node (lf 1433745) (lf 6862963498122637312024) (lf 1433745) (lf 1433745)) (node (lf 95119165653132) (lf 1080987063388209204) (lf 95119165653132) (lf 95119165653132)) (node (lf 1558297154224275482) (lf 8560289124092278980616) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3211553) (lf 7674755366246876266558) (lf 3211553) (lf 3211553))) (node (node (lf 87421443301523) (lf 8486511163792654336024) (lf 87421443301523) (lf 87421443301523)) (node (lf 34638576050203) (lf 1008908577555349562) (lf 34638576050203) (lf 34638576050203)) (node (lf 15369789605) (lf 8560145015501272629268) (lf 15369789605) (lf 15369789605)) (lf 3490139)) (node (node (lf 87971467575444) (lf 954857684640104492) (lf 87971467575444) (lf 87971467575444)) (node (lf 12027736546106338197510) (lf 1035953265466703936) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 130857655943338) (lf 8560226083593100328986) (lf 130857655943338) (lf 130857655943338)) (lf 1116976279532273688)) (node (node (lf 125905692565667) (lf 126450682740788) (lf 125905692565667) (lf 125905692565667)) (node (lf 123709085556881) (lf 1035953267077333092) (lf 123709085556881) (lf 123709085556881)) (node (lf 8523800679) (lf 999900283486847014) (lf 8523800679) (lf 8523800679)) (lf 123154362794048))))) (node (node (node (node (node (lf 155653) (lf 126450682822667) (lf 155653) (lf 155653)) (node (lf 15302230181) (lf 102258876825652) (lf 15302230181) (lf 15302230181)) (node (lf 132506252353681) (lf 9150639029324633423974) (lf 132506252353681) (lf 132506252353681)) (node (lf 16712130791) (lf 8560145025396877279270) (lf 16712130791) (lf 16712130791))) (node (node (lf 1187857) (lf 8412490000317058220056) (lf 1187857) (lf 1187857)) (node (lf 4228259887) (lf 1080989262411497524) (lf 4228259887) (lf 4228259887)) (node (lf 122610245001371) (lf 6051198665889813790732) (lf 122610245001371) (lf 122610245001371)) (node (lf 3260711) (lf 8781695118660283990078) (lf 3260711) (lf 3260711))) (node (node (lf 963853893275631750) (lf 9150666008041444212760) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 104466155454634) (lf 1116994970222854202) (lf 104466155454634) (lf 104466155454634)) (node (lf 61029942616103) (lf 6493974572352735019030) (lf 61029942616103) (lf 61029942616103)) (lf 3318163)) (node (node (lf 2214846491) (lf 1035922479140732972) (lf 2214846491) (lf 2214846491)) (node (lf 15503909063) (lf 1053968763756265536) (lf 15503909063) (lf 15503909063)) (node (lf 69826572574823) (lf 828753601639006240) (lf 69826572574823) (lf 69826572574823)) (lf 85766202163211))) (node (node (node (lf 106663500726406) (lf 1117009264881107028) (lf 106663500726406) (lf 106663500726406)) (node (lf 7046750217) (lf 123151745286196) (lf 7046750217) (lf 7046750217)) (node (lf 1744981) (lf 7010438362724686807048) (lf 1744981) (lf 1744981)) (node (lf 2040033) (lf 8781559999676346351658) (lf 2040033) (lf 2040033))) (node (node (lf 11879456905) (lf 1116976278525083672) (lf 11879456905) (lf 11879456905)) (node (lf 16040452263) (lf 963872580610506806) (lf 16040452263) (lf 16040452263)) (node (lf 105785658228184424664121374) (lf 828744804203675660) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (lf 3424565)) (node (node (lf 101715094462613) (lf 981870486713958428) (lf 101715094462613) (lf 101715094462613)) (node (lf 35738356244535) (lf 1026922978078392378) (lf 35738356244535) (lf 35738356244535)) (node (lf 131407143526567) (lf 6494019608349008805910) (lf 131407143526567) (lf 131407143526567)) (lf 3359083)) (node (node (lf 14966579355) (lf 9150422824656682041388) (lf 14966579355) (lf 14966579355)) (node (lf 99739700883462732043010058) (lf 1117004866230616140) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 131957436268774) (lf 1044936279357980704) (lf 131957436268774) (lf 131957436268774)) (lf 116553870114827))) (node (node (node (lf 1677860873) (lf 119855828156506) (lf 1677860873) (lf 1677860873)) (node (lf 102815948431523) (lf 963886874261880884) (lf 102815948431523) (lf 102815948431523)) (node (lf 135804653068439) (lf 8781388844198808289288) (lf 135804653068439) (lf 135804653068439)) (node (lf 3195149) (lf 8191291214212866113584) (lf 3195149) (lf 3195149))) (node (node (lf 14161207443) (lf 1008889885857677336) (lf 14161207443) (lf 14161207443)) (node (lf 132503030833297) (lf 136347495432246) (lf 132503030833297) (lf 132503030833297)) (node (lf 6510223393) (lf 828755799320117260) (lf 6510223393) (lf 6510223393)) (lf 3211591)) (node (node (lf 85232590957989897410068490) (lf 837755296893321244) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 4362477601) (lf 1026937269984591936) (lf 4362477601) (lf 4362477601)) (node (lf 8121032807) (lf 8191210135125922136086) (lf 8121032807) (lf 8121032807)) (lf 3391859)) (node (node (lf 88521223381137) (lf 8855392013067104190508) (lf 88521223381137) (lf 88521223381137)) (node (lf 182524098199564) (lf 1035944470984310868) (lf 182524098199564) (lf 182524098199564)) (node (lf 132507192074417) (lf 8781397866791225835556) (lf 132507192074417) (lf 132507192074417)) (lf 117656804573238))) (node (node (node (lf 112711552966797) (lf 6862891440528599253016) (lf 112711552966797) (lf 112711552966797)) (node (lf 3020251149) (lf 117656200593460) (lf 3020251149) (lf 3020251149)) (node (lf 8120868889) (lf 936849886690279432) (lf 8120868889) (lf 8120868889)) (node (lf 3227927) (lf 1071967774337515594) (lf 3227927) (lf 3227927))) (node (node (lf 85772108734610) (lf 954846692342661144) (lf 85772108734610) (lf 85772108734610)) (node (lf 11437512784544503578662) (lf 1080989262411497526) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 15504007363) (lf 828750302298767380) (lf 15504007363) (lf 15504007363)) (lf 3391829)) (node (node (lf 18143888236557) (lf 8486457122796149047324) (lf 18143888236557) (lf 18143888236557)) (node (lf 1876163) (lf 1035947767908483136) (lf 1876163) (lf 1876163)) (node (lf 61030076604459) (lf 8191120065332397817882) (lf 61030076604459) (lf 61030076604459)) (lf 3441023)) (node (node (lf 15235063971) (lf 8855491092258906521644) (lf 15235063971) (lf 15235063971)) (node (lf 1712209) (lf 1117012562812010586) (lf 1712209) (lf 1712209)) (node (lf 2023635) (lf 8560289139485441769508) (lf 2023635) (lf 2023635)) (lf 1053944574500093963)))) (node (node (node (node (lf 155659) (lf 136348502523968) (lf 155659) (lf 155659)) (node (lf 88859811120685952352403462) (lf 981886979388424244) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 6107603027) (lf 9150666053121420951658) (lf 6107603027) (lf 6107603027)) (node (lf 2039929) (lf 8191291208715307974694) (lf 2039929) (lf 2039929))) (node (node (lf 5435957261) (lf 83566508015640) (lf 5435957261) (lf 5435957261)) (node (lf 7449468971) (lf 1080990361923141684) (lf 7449468971) (lf 7449468971)) (node (lf 122060489179290) (lf 828743704692031500) (lf 122060489179290) (lf 122060489179290)) (node (lf 3522857) (lf 8781650087062056714310) (lf 3522857) (lf 3522857))) (node (node (lf 18143619768341) (lf 774704902110019612) (lf 18143619768341) (lf 18143619768341)) (node (lf 855786745484361882) (lf 8265096210403906191418) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 108203214782563847118798886) (lf 7674566193072293806102) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3490145)) (node (node (lf 2080595991) (lf 94566456131628) (lf 2080595991) (lf 2080595991)) (node (lf 1908935) (lf 1080992560946430016) (lf 1908935) (lf 1908935)) (node (lf 69826572574767) (lf 8781397864592202580000) (lf 69826572574767) (lf 69826572574767)) (lf 1116978478555529244))) (node (node (node (lf 1409392645) (lf 1008923973335646294) (lf 1409392645) (lf 1409392645)) (node (lf 7046832137) (lf 131948912050228) (lf 7046832137) (lf 7046832137)) (node (lf 1761367) (lf 6125039683181291503624) (lf 1761367) (lf 1761367)) (node (lf 3260675) (lf 891813893100847152) (lf 3260675) (lf 3260675))) (node (node (lf 14027202705) (lf 963853888912801816) (lf 14027202705) (lf 14027202705)) (node (lf 35737416622125) (lf 1035930175722176566) (lf 35737416622125) (lf 35737416622125)) (node (lf 123710025195679) (lf 7305604284502109274124) (lf 123710025195679) (lf 123710025195679)) (lf 3359031)) (node (node (lf 88520954912905) (lf 1053928081825628188) (lf 88520954912905) (lf 88520954912905)) (node (lf 69823350956063) (lf 963882476215304256) (lf 69823350956063) (lf 69823350956063)) (node (lf 9076870068535266394310) (lf 7674638250666331865110) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3506539)) (node (node (lf 8191210140627843104918) (lf 963864884029161516) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 129206375243971) (lf 8486466160781729382484) (lf 129206375243971) (lf 129206375243971)) (node (lf 131407344877742) (lf 8560145022098342395936) (lf 131407344877742) (lf 131407344877742)) (lf 123154362794036))) (node (node (node (lf 106507) (lf 1117015861950873696) (lf 106507) (lf 106507)) (node (lf 129205167055019) (lf 1035944469373550644) (lf 129205167055019) (lf 129205167055019)) (node (lf 1108007568553951382) (lf 7674593206973476683784) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 3162383) (lf 909831590682116158) (lf 3162383) (lf 3162383))) (node (node (lf 1220629) (lf 1116976278525181976) (lf 1220629) (lf 1220629)) (node (lf 1080961229026328720) (lf 1008922871206674486) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 15101321377) (lf 891813890684928012) (lf 15101321377) (lf 15101321377)) (lf 3342663)) (node (node (lf 102814874558611) (lf 954848888547180572) (lf 102814874558611) (lf 102814874558611)) (node (lf 6644359235) (lf 1117009263874179136) (lf 6644359235) (lf 6644359235)) (node (lf 8121098345) (lf 8560199059796312801302) (lf 8121098345) (lf 8121098345)) (lf 3375481)) (node (node (lf 725166411895472272) (lf 8412679162496524402732) (lf 725166411895472272) (lf 725166411895472272)) (node (lf 14027432077) (lf 9150566962934502342742) (lf 14027432077) (lf 14027432077)) (node (lf 16175145137) (lf 8560081973902582349860) (lf 16175145137) (lf 16175145137)) (lf 128649974431755))) (node (node (node (lf 253969) (lf 8043483061248158040088) (lf 253969) (lf 253969)) (node (lf 97318390292645) (lf 1053962166686400564) (lf 97318390292645) (lf 97318390292645)) (node (lf 1549304248285167640) (lf 7674701293364533772296) (lf 1549304248285167640) (lf 1549304248285167640)) (node (lf 3162395) (lf 1044957171689521246) (lf 3162395) (lf 3162395))) (node (node (lf 116558702772373) (lf 8486466127796380549144) (lf 116558702772373) (lf 116558702772373)) (node (lf 1515672) (lf 128651317035062) (lf 1515672) (lf 1515672)) (node (lf 8634112179769926238370) (lf 8560054943508725055508) (lf 8634112179769926238370) (lf 8634112179769926238370)) (lf 3227993)) (node (node (lf 2214830093) (lf 8486511165991677591580) (lf 2214830093) (lf 2214830093)) (node (lf 1745101) (lf 119855223881792) (lf 1745101) (lf 1745101)) (node (lf 1630361895557480490) (lf 891813891624452122) (lf 1630361895557480490) (lf 1630361895557480490)) (lf 702645113813434392)) (node (node (lf 12013887651) (lf 4295409716) (lf 12013887651) (lf 12013887651)) (node (lf 12396644407632502292496) (lf 8855491120846208843872) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 1728691) (lf 7010555472807673069606) (lf 1728691) (lf 1728691)) (lf 112155286831115)))) (node (node (node (node (lf 548883) (lf 981896874993221643) (lf 548883) (lf 548883)) (node (lf 126455045701766) (lf 1053944574500094004) (lf 126455045701766) (lf 126455045701766)) (node (lf 14295916739) (lf 5460866824533992112136) (lf 14295916739) (lf 14295916739)) (node (lf 16712016057) (lf 8781695105466144456742) (lf 16712016057) (lf 16712016057))) (node (node (lf 3288604689) (lf 954846689523826712) (lf 3288604689) (lf 3288604689)) (node (lf 11879702699) (lf 1117021358502264884) (lf 11879702699) (lf 11879702699)) (node (lf 53332690034775) (lf 7674512144379207122956) (lf 53332690034775) (lf 53332690034775)) (node (lf 3260715) (lf 8781695128555888640080) (lf 3260715) (lf 3260715))) (node (node (lf 2214797335) (lf 8412490002516081475612) (lf 2214797335) (lf 2214797335)) (node (lf 483357) (lf 8265105217603160948794) (lf 483357) (lf 483357)) (node (lf 128108608643239) (lf 6493992586751244533782) (lf 128108608643239) (lf 128108608643239)) (lf 3424613)) (node (node (lf 6375596055) (lf 1026915279751790636) (lf 6375596055) (lf 6375596055)) (node (lf 15637995657) (lf 131949851967552) (lf 15637995657) (lf 15637995657)) (node (lf 69826438291503) (lf 8191147090228696973344) (lf 69826438291503) (lf 69826438291503)) (lf 1080958476085461003))) (node (node (node (lf 319495) (lf 1080981565829988363) (lf 319495) (lf 319495)) (node (lf 1333122667527831560) (lf 963882476215304244) (lf 1333122667527831560) (lf 1333122667527831560)) (node (lf 5839052823) (lf 8560009900915381501960) (lf 5839052823) (lf 5839052823)) (node (lf 3482023) (lf 1071957878195994672) (lf 3482023) (lf 3482023))) (node (node (lf 1812111379) (lf 7822257240352062128152) (lf 1812111379) (lf 1812111379)) (node (lf 4362477613) (lf 116553870213174) (lf 4362477613) (lf 4362477613)) (node (lf 1008928926708973726) (lf 8781343810401557757964) (lf 1008928926708973726) (lf 1008928926708973726)) (lf 3522871)) (node (node (lf 720660063086346376) (lf 837755296490635292) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 12819316910) (lf 1035940071326974016) (lf 12819316910) (lf 12819316910)) (node (lf 9076870068535266164902) (lf 891813891356016662) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3342703)) (node (node (lf 53330676293661) (lf 1035922479140831276) (lf 53330676293661) (lf 53330676293661)) (node (lf 128656552321218) (lf 8265123246295321624660) (lf 128656552321218) (lf 128656552321218)) (node (lf 62129856716849) (lf 8781587015776552484896) (lf 62129856716849) (lf 62129856716849)) (lf 126450682724363))) (node (node (node (lf 1155085) (lf 125352782102539) (lf 1155085) (lf 1155085)) (node (lf 1053944578930204834) (lf 116556688949300) (lf 1053944578930204834) (lf 1053944578930204834)) (node (lf 6510272597) (lf 6494019600652427411464) (lf 6510272597) (lf 6510272597)) (node (lf 3293455) (lf 1071961177267748926) (lf 3293455) (lf 3293455))) (node (node (lf 46732801187861) (lf 8486421091800106762264) (lf 46732801187861) (lf 46732801187861)) (node (lf 3691421747) (lf 1008923970718318646) (lf 3691421747) (lf 3691421747)) (node (lf 6913040483) (lf 7453340366678639755276) (lf 6913040483) (lf 6913040483)) (lf 3391821)) (node (node (lf 120407194820755) (lf 1026906483658850332) (lf 120407194820755) (lf 120407194820755)) (node (lf 1859779) (lf 1026938369496236096) (lf 1859779) (lf 1859779)) (node (lf 136905372803303) (lf 8781695096670051434518) (lf 136905372803303) (lf 136905372803303)) (lf 3473785)) (node (node (lf 1008894837821472912) (lf 963864886713696300) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 6376005711) (lf 9150593984532266614870) (lf 6376005711) (lf 6376005711)) (node (lf 974947) (lf 999900283352629284) (lf 974947) (lf 974947)) (lf 8456159243))) (node (node (node (lf 81605370723245044590002182) (lf 8633778871607937433624) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 792728653582860428) (lf 1026943867054456884) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 52232909905995) (lf 7674755336560062316552) (lf 52232909905995) (lf 52232909905995)) (node (lf 3293467) (lf 8191246185913173721150) (lf 3293467) (lf 3293467))) (node (node (lf 84023517546404981246148614) (lf 8265123213309972791320) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 16644513944) (lf 954865381221597242) (lf 16644513944) (lf 16644513944)) (node (lf 1603338648727339044) (lf 936849887495585812) (lf 1603338648727339044) (lf 1603338648727339044)) (lf 3391835)) (node (node (lf 86322065875085) (lf 837764092583641132) (lf 86322065875085) (lf 86322065875085)) (node (lf 125358554316994) (lf 1080987063388209216) (lf 125358554316994) (lf 125358554316994)) (node (lf 129207851638955) (lf 8560145018799807512602) (lf 129207851638955) (lf 129207851638955)) (lf 954846692946640920)) (node (node (lf 3557138469) (lf 119852807667764) (lf 3557138469) (lf 3557138469)) (node (lf 15101206733) (lf 8634112179761805312100) (lf 15101206733) (lf 15101206733)) (node (lf 8121147495) (lf 891813892429758502) (lf 8121147495) (lf 8121147495)) (lf 117653516058635)))) (node (node (node (node (lf 1335431) (lf 963886877550231636) (lf 1335431) (lf 1335431)) (node (lf 2617548809) (lf 112155286831156) (lf 2617548809) (lf 2617548809)) (node (lf 14430134419) (lf 6493884492663606050824) (lf 14430134419) (lf 14430134419)) (node (lf 1720444884563640382) (lf 999900283755282474) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 10805715085) (lf 1026904284635496472) (lf 10805715085) (lf 10805715085)) (node (lf 11745452199) (lf 136347898544180) (lf 11745452199) (lf 11745452199)) (node (lf 69825364451407) (lf 5682272791614206427148) (lf 69825364451407) (lf 69825364451407)) (lf 3244337)) (node (node (lf 1677893641) (lf 85766202359836) (lf 1677893641) (lf 1677893641)) (node (lf 434221) (lf 9150593969139103825978) (lf 434221) (lf 434221)) (node (lf 135805324288199) (lf 828753600967917590) (lf 135805324288199) (lf 135805324288199)) (lf 3359079)) (node (node (lf 12819112095) (lf 7822257251347178405932) (lf 12819112095) (lf 12819112095)) (node (lf 15638077577) (lf 954875279644983372) (lf 15638077577) (lf 15638077577)) (node (lf 132507192090855) (lf 891813892027105312) (lf 132507192090855) (lf 132507192090855)) (lf 9060220980))) (node (node (node (lf 1368199) (lf 1008926169741606923) (lf 1368199) (lf 1368199)) (node (lf 90068884532267570048622602) (lf 1053954470104891444) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 122609976631447) (lf 828752500516749320) (lf 122609976631447) (lf 122609976631447)) (node (lf 3227913) (lf 8560145030894435418160) (lf 3227913) (lf 3227913))) (node (node (lf 12013707411) (lf 9150422813661565763608) (lf 12013707411) (lf 12013707411)) (node (lf 7583703057) (lf 125351036977206) (lf 7583703057) (lf 7583703057)) (node (lf 1843297) (lf 6125057699778824273932) (lf 1843297) (lf 1843297)) (lf 3473729)) (node (node (lf 828750302635262088) (lf 1008892084880850972) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 105015844126878) (lf 112158642372672) (lf 105015844126878) (lf 105015844126878)) (node (lf 66527500755045) (lf 1044936278686892054) (lf 66527500755045) (lf 66527500755045)) (lf 3457393)) (node (node (lf 87046201075363972919820304) (lf 94566456229932) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 1679437) (lf 9150593983432754987092) (lf 1679437) (lf 1679437)) (node (lf 1657386792661942320) (lf 828753601907441700) (lf 1657386792661942320) (lf 1657386792661942320)) (lf 8456142859))) (node (node (node (lf 81000834017453136398098442) (lf 131949851967499) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 3288703019) (lf 1035945568885194804) (lf 3288703019) (lf 3288703019)) (node (lf 6510272537) (lf 8191147077034557440008) (lf 6510272537) (lf 6510272537)) (node (lf 3227925) (lf 1044943977549987910) (lf 3227925) (lf 3227925))) (node (node (lf 86321931657363) (lf 8412670144302153367576) (lf 86321931657363) (lf 86321931657363)) (node (lf 102266595197074) (lf 1035951066443415606) (lf 102266595197074) (lf 102266595197074)) (node (lf 15772459235) (lf 828744804740546580) (lf 15772459235) (lf 15772459235)) (lf 3211601)) (node (node (lf 981871590655615122) (lf 1116978477548437532) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 14161633475) (lf 1117010363385823296) (lf 14161633475) (lf 14161633475)) (node (lf 16712016101) (lf 7674566195271317061658) (lf 16712016101) (lf 16712016101)) (lf 3416479)) (node (node (lf 2886000675) (lf 8486529189186280128556) (lf 2886000675) (lf 2886000675)) (node (lf 7449731147) (lf 9150666042126304673878) (lf 7449731147) (lf 7449731147)) (node (lf 811059) (lf 8560145024297365651492) (lf 811059) (lf 811059)) (lf 963872583899070522))) (node (node (node (lf 1302663) (lf 774702703086764056) (lf 1302663) (lf 1302663)) (node (lf 96768634421388) (lf 1117015860944044084) (lf 96768634421388) (lf 96768634421388)) (node (lf 1558297154224209946) (lf 8781695088973470040072) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 3244321) (lf 8560199081786545356862) (lf 3244321) (lf 3244321))) (node (node (lf 118207768879251) (lf 8855446045267516456984) (lf 118207768879251) (lf 118207768879251)) (node (lf 105015911276715) (lf 1026922976333267002) (lf 105015911276715) (lf 105015911276715)) (node (lf 15638241445) (lf 8191291198819703324692) (lf 15638241445) (lf 15638241445)) (lf 3162463)) (node (node (lf 87971467575436) (lf 963864884029063212) (lf 87971467575436) (lf 87971467575436)) (node (lf 12027736550504854511622) (lf 1053967664244621376) (lf 12027736550504854511622) (lf 12027736550504854511622)) (node (lf 129207784521898) (lf 8781587012478017601562) (lf 129207784521898) (lf 129207784521898)) (lf 83571944439832)) (node (node (lf 11544076450) (lf 128649974431796) (lf 11544076450) (lf 11544076450)) (node (lf 132505178579089) (lf 8855491123045232099428) (lf 132505178579089) (lf 132505178579089)) (node (lf 8523800663) (lf 1044936279760633894) (lf 8523800663) (lf 8523800663)) (lf 123151745286155))))) (node (node (node (node (node (lf 286725) (lf 128649974513675) (lf 286725) (lf 286725)) (node (lf 1368103) (lf 918836583665713204) (lf 1368103) (lf 1368103)) (node (lf 1080987069898653840) (lf 9150666050922397696102) (lf 1080987069898653840) (lf 1080987069898653840)) (node (lf 16712130775) (lf 8781505954281794551846) (lf 16712130775) (lf 16712130775))) (node (node (lf 1140957193) (lf 8486276976612030644248) (lf 1140957193) (lf 1140957193)) (node (lf 7449485359) (lf 1117018059967332404) (lf 7449485359) (lf 7449485359)) (node (lf 120410684874907) (lf 6124985642184786214924) (lf 120410684874907) (lf 120410684874907)) (node (lf 3309863) (lf 8191291226307494019142) (lf 3309863) (lf 3309863))) (node (node (lf 963857191877664902) (lf 1116976278928293912) (lf 963857191877664902) (lf 963857191877664902)) (node (lf 104466155454618) (lf 102263037624378) (lf 104466155454618) (lf 104466155454618)) (node (lf 57731273252903) (lf 828750302432985110) (lf 57731273252903) (lf 57731273252903)) (lf 3342687)) (node (node (lf 2214846487) (lf 1053936877918650412) (lf 2214846487) (lf 2214846487)) (node (lf 127008023044291) (lf 1080990361923141696) (lf 127008023044291) (lf 127008023044291)) (node (lf 62129856897103) (lf 7674593220167616217120) (lf 62129856897103) (lf 62129856897103)) (lf 918820090991050763))) (node (node (node (lf 872488965) (lf 116557293273172) (lf 872488965) (lf 872488965)) (node (lf 3288637449) (lf 125351036977204) (lf 3288637449) (lf 3288637449)) (node (lf 186922681647124) (lf 8191029983444245594120) (lf 186922681647124) (lf 186922681647124)) (node (lf 1974497) (lf 8191291210914331230250) (lf 1974497) (lf 1974497))) (node (node (lf 14026940553) (lf 83571339853848) (lf 14026940553) (lf 14026940553)) (node (lf 16040583343) (lf 981886979388424246) (lf 16040583343) (lf 16040583343)) (node (lf 105785658228184424395685918) (lf 6272586616372495335436) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (lf 3473717)) (node (node (lf 88520954929289) (lf 1008892084880834588) (lf 88520954929289) (lf 88520954929289)) (node (lf 69823350956091) (lf 1035930177333149754) (lf 69823350956091) (lf 69823350956091)) (node (lf 135805726941383) (lf 8560054944608236683286) (lf 135805726941383) (lf 135805726941383)) (lf 3391851)) (node (node (lf 12819095703) (lf 837764097147093036) (lf 12819095703) (lf 12819095703)) (node (lf 99740291179273090748661770) (lf 8043744303011894837332) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 1080995317913796782) (lf 1071957877122252832) (lf 1080995317913796782) (lf 1080995317913796782)) (lf 117656804573236))) (node (node (node (lf 9739988966106397196292) (lf 119855223881739) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 129204227498147) (lf 981901273039798324) (lf 129204227498147) (lf 129204227498147)) (node (lf 135804116066455) (lf 6494001586253917896712) (lf 135804116066455) (lf 135804116066455)) (node (lf 3244301) (lf 8560226095687728234544) (lf 3244301) (lf 3244301))) (node (node (lf 12013756563) (lf 1026904284635594776) (lf 12013756563) (lf 12013756563)) (node (lf 97318457409680) (lf 8456241206) (lf 97318457409680) (lf 97318457409680)) (node (lf 1585320401457250336) (lf 7453250294686092181516) (lf 1585320401457250336) (lf 1585320401457250336)) (lf 3227975)) (node (node (lf 87421711769747) (lf 9150422815860589019164) (lf 87421711769747) (lf 87421711769747)) (node (lf 1441187619047604256) (lf 1035944469373550656) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 66528037642341) (lf 8560145016600784257046) (lf 66528037642341) (lf 66528037642341)) (lf 3424627)) (node (node (lf 123705863938201) (lf 954857687458938924) (lf 123705863938201) (lf 123705863938201)) (node (lf 14027432139) (lf 9150639019429028773972) (lf 14027432139) (lf 14027432139)) (node (lf 16175194321) (lf 828759099465662500) (lf 16175194321) (lf 16175194321)) (lf 117653515976715))) (node (node (node (lf 94568470151309) (lf 702645109048705048) (lf 94568470151309) (lf 94568470151309)) (node (lf 3288703013) (lf 1008926169741606964) (lf 3288703013) (lf 3288703013)) (node (lf 8120967193) (lf 999900281473581064) (lf 8120967193) (lf 8120967193)) (node (lf 3277079) (lf 999913478834339920) (lf 3277079) (lf 3277079))) (node (node (lf 954848893111279762) (lf 8043744270026546003992) (lf 954848893111279762) (lf 954848893111279762)) (node (lf 11437512784544503578646) (lf 125352782102582) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 15504007331) (lf 7010483405318030360596) (lf 15504007331) (lf 15504007331)) (lf 3424597)) (node (node (lf 15944730714125) (lf 9150539909450900865052) (lf 15944730714125) (lf 15944730714125)) (node (lf 14295867587) (lf 1053962166686400576) (lf 14295867587) (lf 14295867587)) (node (lf 1630363545429098570) (lf 7010555466210603302938) (lf 1630363545429098570) (lf 1630363545429098570)) (lf 3473791)) (node (node (lf 11476983971) (lf 9150666019036560490540) (lf 11476983971) (lf 11476983971)) (node (lf 62127843434573) (lf 8486529217773582450784) (lf 62127843434573) (lf 62127843434573)) (node (lf 2023603) (lf 8781695104366632828964) (lf 2023603) (lf 2023603)) (lf 1080966172666970123)))) (node (node (node (node (lf 286731) (lf 136347495432203) (lf 286731) (lf 286731)) (node (lf 127005338427555) (lf 1008908577555300404) (lf 127005338427555) (lf 127005338427555)) (node (lf 6107619411) (lf 1080992561886003306) (lf 6107619411) (lf 6107619411)) (node (lf 206716307161192) (lf 8560226090190170095654) (lf 206716307161192) (lf 206716307161192))) (node (node (lf 2214731785) (lf 837753097467363352) (lf 2214731785) (lf 2214731785)) (node (lf 4228243495) (lf 1117019159478976564) (lf 4228243495) (lf 4228243495)) (node (lf 120410617757850) (lf 7010429357724455305228) (lf 120410617757850) (lf 120410617757850)) (node (lf 3162411) (lf 8781695123058330501190) (lf 3162411) (lf 3162411))) (node (node (lf 13745439023113) (lf 7822194192156302082076) (lf 13745439023113) (lf 13745439023113)) (node (lf 532539) (lf 8855392020763685584954) (lf 532539) (lf 532539)) (node (lf 108203214755541699262988326) (lf 8191075027137100775446) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (lf 3514795)) (node (node (lf 4228112411) (lf 837764092583657516) (lf 4228112411) (lf 4228112411)) (node (lf 1630345) (lf 1117021358502264896) (lf 1630345) (lf 1630345)) (node (lf 69826438324327) (lf 828759099197227040) (lf 69826438324327) (lf 69826438324327)) (lf 94561490010123))) (node (node (node (lf 2483134469) (lf 1008923970718318603) (lf 2483134469) (lf 2483134469)) (node (lf 1333122667527847972) (lf 136347495432244) (lf 1333122667527847972) (lf 1333122667527847972)) (node (lf 5839151175) (lf 828750301493461000) (lf 5839151175) (lf 5839151175)) (node (lf 3318163) (lf 936849889374634032) (lf 3318163) (lf 3318163))) (node (node (lf 7674638256168252833928) (lf 1008889885857595416) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 4362477615) (lf 1080966172666970166) (lf 4362477615) (lf 4362477615)) (node (lf 123710025162911) (lf 7453178237092054122508) (lf 123710025162911) (lf 123710025162911)) (lf 3408183)) (node (node (lf 101715631349909) (lf 1080949679992504348) (lf 101715631349909) (lf 101715631349909)) (node (lf 69823216705591) (lf 981896874993221696) (lf 69823216705591) (lf 69823216705591)) (node (lf 9076870068535266394278) (lf 8191147084731138834454) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3162479)) (node (node (lf 1318945) (lf 981879282807078956) (lf 1318945) (lf 1318945)) (node (lf 129207314784459) (lf 8855401042256591503444) (lf 129207314784459) (lf 129207314784459)) (node (lf 1974385) (lf 8560181050895361425440) (lf 1974385) (lf 1974385)) (lf 125353386082356))) (node (node (node (lf 221195) (lf 123154363039840) (lf 221195) (lf 221195)) (node (lf 129205167022243) (lf 1053958868151468084) (lf 129205167022243) (lf 129205167022243)) (node (lf 1108003719927611542) (lf 8191102041038283653128) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 3211535) (lf 936853188446388286) (lf 3211535) (lf 3211535))) (node (node (lf 29139004497941) (lf 83571339952152) (lf 29139004497941) (lf 29139004497941)) (node (lf 131953275027600) (lf 1035944469373550646) (lf 131953275027600) (lf 131953275027600)) (node (lf 15101206689) (lf 936849886958714892) (lf 15101206689) (lf 15101206689)) (lf 3195211)) (node (node (lf 120407060603027) (lf 963856087936139292) (lf 120407060603027) (lf 120407060603027)) (node (lf 1630403) (lf 116556688949312) (lf 1630403) (lf 1630403)) (node (lf 132506789404901) (lf 8191291199919214952470) (lf 132506789404901) (lf 132506789404901)) (lf 3408249)) (node (node (lf 8264866511433774596240) (lf 8486466138791496826924) (lf 8264866511433774596240) (lf 8264866511433774596240)) (node (lf 114362968260748) (lf 8412724221582542372950) (lf 114362968260748) (lf 114362968260748)) (node (lf 132506789224625) (lf 855785095276511268) (lf 132506789224625) (lf 132506789224625)) (lf 131950455947318))) (node (node (node (lf 385055) (lf 8264843990133075312664) (lf 385055) (lf 385055)) (node (lf 97318390292621) (lf 1080983764853276724) (lf 97318390292621) (lf 97318390292621)) (node (lf 1549304248956272664) (lf 8191210127429340741640) (lf 1549304248956272664) (lf 1549304248956272664)) (node (lf 3195163) (lf 1071978769453793374) (lf 3195163) (lf 3195163))) (node (node (lf 1237015) (lf 8855401009271242670104) (lf 1237015) (lf 1237015)) (node (lf 2031801) (lf 131949851967542) (lf 2031801) (lf 2031801)) (node (lf 1876069) (lf 8191147083631627206676) (lf 1876069) (lf 1876069)) (lf 3277145)) (node (node (lf 1946329101) (lf 9150593952646429409308) (lf 1946329101) (lf 1946329101)) (node (lf 1876173) (lf 1026943867054456896) (lf 1876173) (lf 1876173)) (node (lf 131407411962059) (lf 936849887898239002) (lf 131407411962059) (lf 131407411962059)) (lf 83571943833624)) (node (node (lf 15235113123) (lf 112155286749236) (lf 15235113123) (lf 15235113123)) (node (lf 12396716465226540220432) (lf 9150666047623862812768) (lf 12396716465226540220432) (lf 12396716465226540220432)) (node (lf 135255098540210) (lf 7674638259462424887334) (lf 135255098540210) (lf 135255098540210)) (lf 116557292929088)))) (node (node (node (node (lf 548899) (lf 1053954470104891403) (lf 548899) (lf 548899)) (node (lf 126455515504774) (lf 1080966172666970164) (lf 126455515504774) (lf 126455515504774)) (node (lf 14295916691) (lf 6051162634893771505672) (lf 14295916691) (lf 14295916691)) (node (lf 136905708339384) (lf 855785095679164458) (lf 136905708339384) (lf 136905708339384))) (node (node (lf 5436088337) (lf 963853888912785432) (lf 5436088337) (lf 5436088337)) (node (lf 11879702695) (lf 128651317035060) (lf 11879702695) (lf 11879702695)) (node (lf 69825498701915) (lf 8191020978444014092300) (lf 69825498701915) (lf 69825498701915)) (node (lf 3309867) (lf 8781695136252470034526) (lf 3309867) (lf 3309867))) (node (node (lf 1677910025) (lf 8486276978811053899804) (lf 1677910025) (lf 1677910025)) (node (lf 532533) (lf 8855401027962940342330) (lf 532533) (lf 532533)) (node (lf 135805726957799) (lf 828752501456273430) (lf 135805726957799) (lf 135805726957799)) (lf 3457381)) (node (node (lf 6375858207) (lf 1053936877918666796) (lf 6375858207) (lf 6375858207)) (node (lf 1908945) (lf 136347898544192) (lf 1908945) (lf 1908945)) (node (lf 110620845065368920025317422) (lf 8560081971703559094304) (lf 110620845065368920025317422) (lf 110620845065368920025317422)) (lf 9060139060))) (node (node (node (lf 581639) (lf 1117010364392734806) (lf 581639) (lf 581639)) (node (lf 1400875) (lf 1008918473160097844) (lf 1400875) (lf 1400875)) (node (lf 47834326425623) (lf 6125057697579801018376) (lf 47834326425623) (lf 47834326425623)) (node (lf 3547567) (lf 7453340386469849055280) (lf 3547567) (lf 3547567))) (node (node (lf 1812127763) (lf 7896044216647034552344) (lf 1812127763) (lf 1812127763)) (node (lf 7583703085) (lf 117653516058678) (lf 7583703085) (lf 7583703085)) (node (lf 123160269373598) (lf 828750301761896460) (lf 123160269373598) (lf 123160269373598)) (lf 3244351)) (node (node (lf 828750302635278484) (lf 85766202376220) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 12819316894) (lf 1053954470104891456) (lf 12819316894) (lf 12819316894)) (node (lf 9076870067985174806694) (lf 909828289865531414) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3375473)) (node (node (lf 53330676293657) (lf 1053936877918748716) (lf 53330676293657) (lf 53330676293657)) (node (lf 128657491853515) (lf 8412724220483030745172) (lf 128657491853515) (lf 128657491853515)) (node (lf 62129454063665) (lf 8560289137286418513952) (lf 62129454063665) (lf 62129454063665)) (lf 136347495333895))) (node (node (node (lf 80999653353768227677749252) (lf 1080990363466727526) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 1053944579064422562) (lf 981902372551442484) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 8120885333) (lf 828759097586614280) (lf 8120885333) (lf 8120885333)) (node (lf 3326223) (lf 909835988728627270) (lf 3326223) (lf 3326223))) (node (node (lf 83417800140907063963435012) (lf 9150503878454858579992) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 3959873587) (lf 1053959967663112246) (lf 3959873587) (lf 3959873587)) (node (lf 7181475939) (lf 7674701295563557027852) (lf 7181475939) (lf 7181475939)) (lf 3457357)) (node (node (lf 120409073901723) (lf 1035913683047809052) (lf 120409073901723) (lf 120409073901723)) (node (lf 13624729795) (lf 1035945568885194816) (lf 13624729795) (lf 13624729795)) (node (lf 16175145191) (lf 6272613645666841002010) (lf 16175145191) (lf 16175145191)) (lf 3539321)) (node (node (lf 1008894837687255184) (lf 8412697176895033917484) (lf 1008894837687255184) (lf 1008894837687255184)) (node (lf 7449747535) (lf 1008923972731666518) (lf 7449747535) (lf 7449747535)) (node (lf 974931) (lf 1044936279626416164) (lf 974931) (lf 974931)) (lf 102258876825611))) (node (node (node (lf 1187975) (lf 9150287705672744402968) (lf 1187975) (lf 1187975)) (node (lf 96768634470564) (lf 1035951066443415604) (lf 96768634470564) (lf 96768634470564)) (node (lf 52232909840411) (lf 8191291192222633558024) (lf 52232909840411) (lf 52232909840411)) (node (lf 3326235) (lf 8560181067388035842110) (lf 3326235) (lf 3326235))) (node (node (lf 84023517546408279848181766) (lf 981868290106933272) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 16644513944) (lf 963872580610555962) (lf 16644513944) (lf 16644513944)) (node (lf 195719848542244) (lf 999900282278887444) (lf 195719848542244) (lf 195719848542244)) (lf 3440987)) (node (node (lf 88521223348365) (lf 94562295382060) (lf 88521223348365) (lf 88521223348365)) (node (lf 1630279) (lf 1117015860944044096) (lf 1630279) (lf 1630279)) (node (lf 130857656139978) (lf 7674755346455666966554) (lf 130857656139978) (lf 130857656139978)) (lf 963853892201398296)) (node (node (lf 6778363941) (lf 123151745204276) (lf 6778363941) (lf 6778363941)) (node (lf 16174948557) (lf 8855473108646722584676) (lf 16174948557) (lf 16174948557)) (node (lf 8121147479) (lf 909828290939273254) (lf 8121147479) (lf 8121147479)) (lf 119852807749643)))) (node (node (node (node (lf 1335443) (lf 1008922873824018516) (lf 1335443) (lf 1335443)) (node (lf 7046750245) (lf 116553870213172) (lf 7046750245) (lf 7046750245)) (node (lf 14698569923) (lf 8559919828922833928200) (lf 14698569923) (lf 14698569923)) (node (lf 1720444884563509310) (lf 1044936280029069354) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 11879456909) (lf 1035911484024455192) (lf 11879456909) (lf 11879456909)) (node (lf 12819226795) (lf 102258876825654) (lf 12819226795) (lf 12819226795)) (node (lf 69825364451359) (lf 6051207673089068548108) (lf 69825364451359) (lf 69825364451359)) (lf 3309873)) (node (node (lf 2214797321) (lf 918820090991247388) (lf 2214797321) (lf 2214797321)) (node (lf 434205) (lf 1008908579568877626) (lf 434205) (lf 434205)) (node (lf 135805324288167) (lf 7305658333195195957270) (lf 135805324288167) (lf 135805324288167)) (lf 3408231)) (node (node (lf 14966595743) (lf 8264979109117012951084) (lf 14966595743) (lf 14966595743)) (node (lf 127557309087880) (lf 9150548943038434689100) (lf 127557309087880) (lf 127557309087880)) (node (lf 132507192090799) (lf 909828290536620064) (lf 132507192090799) (lf 132507192090799)) (lf 4295393291))) (node (node (node (lf 1630343) (lf 1026940568519524363) (lf 1630343) (lf 1630343)) (node (lf 90068884532267569981440010) (lf 1080976068271767604) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 118211661586583) (lf 7674584199774221926408) (lf 118211661586583) (lf 118211661586583)) (node (lf 3260681) (lf 8191246178216592326704) (lf 3260681) (lf 3260681))) (node (node (lf 14161191059) (lf 954846689523925016) (lf 14161191059) (lf 14161191059)) (node (lf 62126769446929) (lf 126450682822710) (lf 62126769446929) (lf 62126769446929)) (node (lf 6510338129) (lf 8560027917512914272268) (lf 6510338129) (lf 6510338129)) (lf 3522881)) (node (node (lf 1269787) (lf 1026906483658768412) (lf 1269787) (lf 1269787)) (node (lf 4362592305) (lf 963886874261880896) (lf 4362592305) (lf 4362592305)) (node (lf 7047274597) (lf 1071957876451164182) (lf 7047274597) (lf 7047274597)) (lf 3482023)) (node (node (lf 87046201075363972919787536) (lf 7896161321232462676012) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 44535388921869) (lf 1008922873220038740) (lf 44535388921869) (lf 44535388921869)) (node (lf 1657386792259289136) (lf 7674593222366639472676) (lf 1657386792259289136) (lf 1657386792259289136)) (lf 9060220982))) (node (node (node (lf 95118293082253) (lf 136348502573176) (lf 95118293082253) (lf 95118293082253)) (node (lf 26941055131661) (lf 1053959967663112244) (lf 26941055131661) (lf 26941055131661)) (node (lf 8120885273) (lf 8560081958509419560968) (lf 8120885273) (lf 8120885273)) (node (lf 3326229) (lf 1071965575314260038) (lf 3326229) (lf 3326229))) (node (node (lf 117108257235091) (lf 8486457120597125791768) (lf 117108257235091) (lf 117108257235091)) (node (lf 3557072917) (lf 1080987063388209206) (lf 3557072917) (lf 3557072917)) (node (lf 15369789635) (lf 828747003763834900) (lf 15369789635) (lf 15369789635)) (lf 3244369)) (node (node (lf 981886983952621714) (lf 85770363207708) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 15235375299) (lf 117656200593472) (lf 15235375299) (lf 15235375299)) (node (lf 16712081641) (lf 828753601236353050) (lf 16712081641) (lf 16712081641)) (lf 3359103)) (node (node (lf 11208532131) (lf 8855464070661142249516) (lf 11208532131) (lf 11208532131)) (node (lf 6375989319) (lf 1080981566769725526) (lf 6375989319) (lf 6375989319)) (node (lf 679987) (lf 8191246171619522560036) (lf 679987) (lf 679987)) (lf 981886979388424203))) (node (node (node (lf 1433735) (lf 7822194189957278826520) (lf 1433735) (lf 1433735)) (node (lf 1433647) (lf 123153758814260) (lf 1433647) (lf 1433647)) (node (lf 1558295504352788506) (lf 5534689831825006821388) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3277089) (lf 8191291221909447508030) (lf 3277089) (lf 3277089))) (node (node (lf 118208171548823) (lf 9150593950447406153752) (lf 118208171548823) (lf 118208171548823)) (node (lf 105015911276699) (lf 1035930175722225722) (lf 105015911276699) (lf 105015911276699)) (node (lf 127558718603428) (lf 8560226080294565445652) (lf 127558718603428) (lf 127558718603428)) (lf 3211615)) (node (node (lf 86321998758028) (lf 981879282806980652) (lf 86321998758028) (lf 86321998758028)) (node (lf 98531217821735768159698950) (lf 1080989262411497536) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1957999) (lf 6125057710773940551712) (lf 1957999) (lf 1957999)) (lf 85770967089180)) (node (node (lf 125355869642914) (lf 131948911968308) (lf 125355869642914) (lf 125355869642914)) (node (lf 16175079633) (lf 1053967665586847844) (lf 16175079633) (lf 16175079633)) (node (lf 8523800631) (lf 1071957877524906022) (lf 8523800631) (lf 8523800631)) (lf 125353386082368))))))
set_option maxRecDepth 524288 in
private def p34606 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xcc07940f5806603d207bc03301ed03c601980f0874b014c1d24059809a016202ec04d00b91cc61f483c0847f014411f43a980a60ea211ec0510479012e01d804a8e5f1d4c3a347218ea61c82358c7530d611c563a987148dab1d7436a46ed8e961bb232ec74b0cb91c3e3ac8f7e8d831d6439746bf8d821afa355c6c10d551a36360868c8e1b1c3c38646fb8e1e1bea374c70f0dd11b6638786d88e571cfc39547238e7e1c8a36bc73f0dad1c5e39f87168c5b1d8431647258ec21c9238ec7610e391aee35d87348e0f1aec38346f18d761bc2371c6bb0dc51c1638287328e071cc438146ef8e621bba33fc7310cfd18ae3ad862a8bc31d242f0462d8e86178200cc62d003118ae31580189f930bec0c7828b06613efe0c28fbe9f8f026c7944211807a084210ac03d0429084e01e8212842f00f410b410180760402083c03b020d042601d8108820b00ec08241038076040a7a3c1251e8d086601e82189f8b0a9c0414fc38076066c09481008d0b066c01d81210d093f0608f81ba9f7f013c05a816302813ef627480249f7700ec0cd812702013b462658ed09f73042c1764389807e0e2235bc6650d6d3ede25b84b91ebb106424746739eba19ca35cc7050d7134de6fb82e31a6d272624c89c88da31aec368466d8eb219b27dac02106e93ece0d28fa29f6307e47564faf8336020a7d6c02306e93eae0ef82009f5303fc2274fa7870a113a348c691047d3e9615085ac8ca70c4c4a240758ca601d27d1c0ad01053ce679c805a926b24d419589449e9700ec7a5404b8246012a7d0c5b507dd3e7e1a181b89f3b01447a04f9b8d8618e27c2c34b1f093e6636286cf8eb61b3a799c29501051b1e162808289531864254465180ea3ccc079464d80ea193432887590e9618e4363804700120de27cbc09f1f2b00f414b80829f273d0c0df4f91831e013c05b82e31e813e3e013805a9f1b18f43494f8b80620dea7c4c6db07dd195e32b80749f0f00c408980f29f0b15941d44f8389863aea7c0c63d0dbd18c6318837c9eff193403a47458eba1d142f045cf8b9e0b3a7bec3cd00d13dee26183f09ef3173c1654f1f80ea3c7c0df4f778cca19c234bc7050d2d3dd61008f7383c209e27a3c0b91e8d1b3635d86cc9e733ce403a4f7184e23dbe0f081fc8c9f193c03a4f2785f601d479381409d7701d41f88ebb0c993dae01880871ed53db61a081b89ed7015c0238f698c7a191a11cc2fb04713d9e207849508f53a8e01e8ea29ecb0a6419c4f6380a208e27b0c68b0ea93d7e188831716013d7639886949eb71b8c35d864a8c931a5c38286489eb3027c13982c69eaf027c139806684230a5c108468b8e7e1a2a7aac07900fa012a751c2971d453d4e2f9860e9ea31d8c37ac75d0de91d463a987508cab195403a46e58eba1b927a7c5fd0932187a7a6c1a306793c2e29e8eac8ebf1d843af8f0a8cb7196c3ad863a9e97028c093804a9e93077c0fe4f478076069c0804f2584761a4603a8f250d211a3e3ac868e9e8b0774284820c8d071d2c3414f438cfa18f63a5863c9e8300cc03a8f3301f119163ad86449e7f3a843884f3d89e63c662f08f190e213cee3ad86909e7319343ac86428c631b3403a86310cad3cde32880749e6b1d2c363462f8c5e01d234fc69f00e919963a586649e6719943a586508d3f194c28e80f08c5f1954160862f0d3d19863ac86609e2701d478986389e630a8c797c03d04213cb639886729e571b0c33c4f298072012a337c75b0cdd1b0e3ac86c29e4f19bc792c75b0c9d3c8e33c81ba9e4301d478fcf130cf13c7603c82c68d0b02e408046678cce1cc43424f1b8eb6196a78cc7610e851a1e31786869e2f1d8c393c75d0e4d3c56060815e9e271d643264f1180f201ec19e4f0f807a0a8c751c1df04211cf63b385bb0c6b18d439e46b5804607f219bc5f31d450cd619b8081066918de31b86b49e1b07a40f585ee9e1717cc30f4f098e9e1a8e3ae86a29e0f3b5c0124f058576277a0ffc1e103fd3c0e2ff861e8d5b1d843564f0181c605ea77fc4111dfb038c2154efb862e260a77cc2d504160b923a3c7470bc11b9e3a986e68de71d8437946338c661ac41734ef7860e0c2416c82528d4b1d4c3524ef5803e00842764ef3853a094a778c61b0b723bbe3af87610e6d3bb60f181e106153bae183830b03c23ba614f82529dcf110c21d80ca9dcb00e4771c0a500953b861ab83b29dbf0d5c1dd4edd803e080225ac1a9088612d276dc009000a00041e9843506f203cc364851d8e62199a289c5130a3a17ba76cc1a9088a042276bc1e303ca17ba76ac12703993b4e2f185e908993b460cf84b49d9f181430b4ecd804203aa765c497098d3b26051819b024e073a763c0a3007204cc02546fd8eb21bf2762c1210172039a0ebc07700fa074a0e8c1d700f20742761c2cf1d8302040e94ebf81520b3275ec0a9059d3aee3ac86da88a30a6c2d5444b88a217942254eb980f212da75bc19f03993ad61c5844a9d630d447584eb3833e132c25b4eb1878e0eca757c43d026d3ab630784f31d571d3c389c75d0e253aa61d1847e9d4f02fc064817a9d4b10040414ea38c1e18743a68ea18ec21d7a74fc0c902b93a762f485e50a6614b4152821097773a745dd845717a53a7622d8461175d3a6e20a8417004908660f3829d04313a6624a840f08f1) (ReplayFast.packedGroup 6 0xb842ec860ea25b067485745d7892e44b42ed85d7225f159c78b861aa25b125c8479124a2571b6438c512989ba090c2bc51278b0641be26b906f0acd449624b8478a247160426c8566a243019413c511f86ca009288ec2a90b75446e6f48df70aca37fa88cc7150e75445e1058dfca22b34a46f582e31c55444e70f8cd304be38ca888cea10c39443e1d18e98a21b15fc30e4cdf99ca337c0b28c8ca2171c5c3534fa78c123e9a884c32f066d441e26b84f2a20b153430751038746159a880c54909e543ee1d184789ab70e8c2b64ce18826123a288c5110bdd32e667090fb19ce059c65c46338c661d92670cce11ab518de31b8756a1ff125c23d4f69804e011c7b48734996305ac0b18cb0a1fb1cbc3b24ce199c205ac65550fb82c6059464750f9852e43c287bc1ed03de17ba87ac5ef03de0c2a879c05105021952878c1df042543be25c90ed80f2101a875c3530822154c1ba50e9815a101a873c50906f9439605b8650a1c741dc1dd50e180a60f6c38750df845a37f286ec11701ed436e25f84a6a1b3027c137806aa1af17ec30e50d581524002869c0a921a3067c04150cf852a09b4866c1e104a11d7e3af874c9d5b135c75650cb8a8e13e4755ceab0c1d352e01d8d4aa193106482850c789ae13da85cd0b905e943162dd90c38c6a1d5285cc19d217143061a583d9217f40b41bc50bd822e31fa85dcf5108f542e631281d49a9700fc2254d1f9a92352c2828d1ea16f009c1df8058a16b11dc1d246998d761a62859c52b042542c60c680b7028142be14f8082a15b0bfc19a50ab816602dc64050a98532020a853c0c702bd428e16d82d9214519460198650a14b06340a08f7701e5428e01f90a1869e009284fc07b0b5142760318278a1370a040ed825b047542661f0850306f5425e0d080c10211425614b82caa12715a4848c323046e0c12847c6fb0ed21be439585830ace175430d42d1813e01aa164c2d100f60b22844c0650301421e843854d0a922a1a843ca990a962a12842d089210e0c441879084a10f421c844830f0622181c51085e50856115450f508d80d209e2845c5850a8616ea844d0870c0e1794844831714161894507842b08aa2822844d0872116181c57b85e50856115457a50878c0e421c844831f062e251457b80e315ea1154845c62515f5422684386071416281418d891b01c6282422a8625141d421e1888315061e181c48e8a2101c6287c22a90858c4a2892841c20b1be5420626a84f2a0ff143483ec71d0e2141ee38984f29e7b135479e5079862e2bfa83bc419091541d62c1861ca0e70a7c19d50718142101a837c4f120db1c54394506b8c6a16fa834c0a100d5419e209842aa0cb0ebc80e506380ca41860a8817ea0bf15fc30d5053a0a615aa82ec4930c35416e208842aa0b30924185456b8b0615aa82bc4dd0aed41561d78488a0a71c94369505182a2122a827c49708f9413627084df0049412e20984888d8f0b0c36350498392070c0414805849215e23dac805062e1ed2823c4dd09fd41161248304a0871b5c37c504183c2094a81fc053009a0f0e1f483c2a07b135c2b6503b881a11fa81cc29f06023d327f6c09d010506e60dc8fed00ad40de1a883ba9ff702ac7fd50358c8a1b12819c19f0156020a321c6610c8540c60b5805686630a141a18330a05f138c2bb502d9f36011a815c1a10182056a814c4831d3d409e03d8fd709c616a2812c5b10a06165a811c0571fda06ea810c19305c603c280fc4fd08560dd280ec4190956122280dc13d02013ef60cd81d48a4f13ac7de4523804202f405f838909db148c29385ee86b713b42f7435986b60d642f74f2780a20a2c793469180a20a2c17d86909a6f34dc7265019899e17441688065080d405e39786f708f140562068478a0273bb41004f1d81023c72808c31d01ad173e05685cea01f0f54387500d8076069c04142c785320b1a805cf6900b1402637183f0a00f02e409280e4a007066c801500583520402801c129039940060ce80829dc700e40958ee29f5f00ec7d74fff851a3cda7fec19f03a53fee26581d29ff30f5c3874ff782623b927fac29903563e8a7e2c1ab1f893fce2d585a909c615f27f8c4c507d93fbe05c81089fdb191433d4ed188e63b427f5c4dd0af93fa602b80d70cba191a7f3c4e30a65192601380870c913f8e32e86451fc53f9609882ec9fc7035c18e80569fc3008c1004fdf898a06ea7eeced704010066079851d00313f6e24784ba9fb310e407c4f238e1e3c8a7c4c70f1f113f5e15385aa9fab3bb40fe4fd3885a14041c44673828219cc11f4fd19dae080a7e7c10b1f9b028c7944fcb817204027c8c34f07113e3e15383389f171b6c1f64f878de611e27c2c4fd04013dfe0508f7c9ef702841e6806a8c93015c324823a86ab0d541a985ee9ed706443874f458c2a0bba79cc2a706753b66051812d1e513b0e18880d68ec3013479c423980a208e23aec3d51ef51d6e0298f8489530f8c2544759851e3e423a9c0371e891d2e0268f6a8e9302a47614747807e3e8a3a1c1871f0d1cfe1e98f8a8e6b01347c7473380763b62023c031008d0506027814080b7013402d423b80a208ea0a1c04f02850516027814486f700dc1bd4057809a015a1d3c053074d0de601b837886ff00dc1bf437d806e0df2106c035041903e601980f881e7)) (q (ReplayFast.packedGroup 6 0x3d3c78b856aa47b188c90e9237863e0c5c4ae846112a5482624585ed060e0c8c83b8237074248dc9048625243224cc91a856b0b061cac3b3861d0be617f45315235925e0c6c5165209864648741d09219126648d418d92272412248c39587671e9d48ee2b5858324731cac3b3861ca46f41dc3138623240b487491a831b240a249a91aca2524671154510493392660c6c51852318ea23d4a908c5ff06564842917c58521ad48b60cc8082a457489c914c31f062e254a913c92706362892836d06d09e548962f990ca8f071e0c9105223852a0b3a910c945240133de67a8ce5098633da90fca27063624a290ed21b063e0c5c4a6521b92420c6c50f5219925a0c6c5154783848a05641d580250eff1e0c3bf5217836e218a90ac1e7053a095a909c0bb01d54846105913491b3116c46c520f951a163c54d4783863e0c5c3c14945862e0c7c1888944a41b0c5c18f8958a4170a842d45209925e15ac49952078be617e45015201a4064802902c46108aa298a901c31b061e246a900c91d062a28123bfc77f06361e728ffc19903a5408e0449022a03706a480d4f27831e3c9a348c18f0d2147f604991c4a0ff14ec83f481f8a7a207a285c5fb0a1545860499160a22f151488b4fc1811e3f0286dc3d521b540961f09024a3f702a47de5193816a464a8c6c02f231918ae01a862a8baf160c2eb514f8322453a873c3e121cd435614c90d4a14b02dc8524f79815a3de2818c02d206108e614582388ebb025c3ae475b87b21d6a254c19709511d4e14687528e97009c3a551f983d208528dbc1a5236d47de0d291a6a32f00b48cb51438336450a84ac0a5212947d629d9080a3e70a9485951f186563c0a8f7c1ab1e713fee0cf8ffaa00702a48014735810e1cd28a9c1a522a53dde28a8f76a053069481451ed86a20ed212ac3b7076a008c1ae905104a947ae0a8848ca3d305448f3c48b0bda0c2a8f2c2a10105478e18b91e186221f5a3c8c317063a1e42419c05310663a6442051df8bce0c128eec151237d44060ef8f2e8e8307e488046d98db21d028edc297042d19363268003002242fa8ecc1df0429475e31c8046a3ab041c7f7813ca3a70a842b985a6a3a306ac25b514183ba45028e7c311061e22428e6c0ad015213428e5c0a5059d4726185826d1dd5471e27c91190b75454e0649152a38b13141f851c3813601a28e0c26d09fa07fa8dfc413091546f62f783552377139c01251b986160cf2779c1e71de546de24284b6a36b13a41d68576a36746cc48481f9122946ce0fa81f7125146c62968609021146be0d3833aa35b092413b51358b0a18743b286b10e420b942ee850ca0ff1354840858520fd3dde2f185e91e1a0a5c1094bbd9eee0512416c45908ba117c5de481f8bea135489a860e903b20b440f845b103920b62308457105945fe8bf860ea35705cc03451a98b3a14c28d3c48502b946967b1869721e506e604481b8a34718ec78d831701ad4686059843501e5467e7378e630aca38728cec195233710e40795199884a03628cbc16b232d18ae02881dd0c55465e0448058a32b352c41b5193805a059c06c5191807e00f43048532a31f1824229518d84d2016a8c5c5cd2305142e2c2850aa313161419590d6a30f17b42f384528f170c7c3c5475f8ebe3d4a8c2c115030e06fa8c1c07f00ee0b3a8c0c21d1ba545fe316874ca2fb1b2479a851d1e6e0034079517b89b613fa62fc5e90bc6113a628cc5f18a114d618f878c8a6314d42f18530a2f312240ae51738be6186a8b5c34b074943960c690e4a06b13542784e87a06a0162613cc2707ca00fc01c916b073e1564743516b984e0f9403f8077007e00e400e839f0aba157c10082cf0c2a45aa6a9c2d51aa545c618b87a29d0f3a1c8b88317100545c610583170f7d3a2e3df82bb0f9d3a1e3cb820b0f65309e8b98c269c1301f401f803b097245c425b4d5389aa42043008f189a4710442274c7380fa181c25c4c27a2f200ec6398d4f007600f46918c27072e08946a94c73807e45e421a8e87184e00f401f8e0900fe08941108e8b0b9e38fa613c03f007600e4613843518e545e601d803f089645de3f99175862e1e9a8b9c07d007e00ec25c84b70c0e45c620c844e9d2f04546114e8d841a199c07c4e139d1a384470485031c253a3674b8e8b0a0a3a3274bc5070a123a5a3fdce5b0a1239ba3d6c7fb062e1eb262fc21b18bd45be0a8817a8f130b8c6d6476d8f121db28b6c3170edd36fe1128db2987f36fc1128c3ea2d700f401c8c491bd6089c6de5169844208746e34c79843a31e28b3c03f007a459626d8532a2c7088471651618c7e1b241bc8009008d0cc60c48330a2bf031c05e817aa2bb1484878515b80f616b28acc3cb22af0d441d95155816a059c0a151538906057a8a8cf0d1e5d453e23b8144a29b063405b80f8a29700cc0ca8654a2930d7c2f7514780ee45161a88024a287048408151418512083289fc0c5087e042289ec317142d44ee4b185eea2730c5c4ff513782fa060405d815e92c715bc46ec35f076921c639586f88eeb1dd446e887101a6258a46ec0cf01aa23723bac89d12520344525476d8eda1dd406a876e8f1344dc3bf80d30f1144de06880cf0f4544d63a791338e2613c2898c5dd05c13c2626b84f08bb3151c2ec871709e617542ee860f1e120b822ecc6a70eaa) (q (ReplayFast.packedGroup 6 0xc129bdc5f30bf217d45755379a24627ea9bbc31912e54c2e9858978a6eb17e42fb89f2a6e725f418c8a20a6e34dc4539849514c94dc624c849714ad4d261d19348a6df262418c8a2ca6db119c22d8896a6d74d5c1839369833a05ea9b3c295013e0b2a9b2c54d0a8a2a329b1d35f060d4d869af8025029a3ba26d5d3611cfe13146d55361898212fc6d4535f85b20b6c012535d838a060404d8134a6b72b0c5609123157d4d662fc85f7156d4d5e0bd817f013a07529aac29504a54d4e16c84e10bdd435e1d185d6a12713642c7909321ad4d462a88616a69f12645a846d98db216e29a6d0c51ea54d2e2c285410b713bde04081ab1ded4d26207849b211e11e29a3c49b0c354d1618e831713614b3e20792ce84ab47a49498254a6870cac7a75341a64628ba99fc49b092e2f52774c30b1dd20c1a99ecdf90442319299dc31d13694ce616c833b06094cde2f58304a66b18242f74783a3da0db43c15275a4ea293a999c58f25e63c5c86b532d8a963aaa950d2a108913aae7558f08a5f34bcc78b932c92134be448452e786ba1122484d2e712114be618b831f25f1245618f8914a6631c14365532f94520c644c2532b862e4caa990d32114494cb62c785fb0c354cae18e89baa6530c744d85327862e4c9618e89aea6470c644c553218632260298fca23263b0c644bf531ba62e4c6618b831d13794c5e4c6831914611e0e3c19036a62b1bdc38a90c6a6270d441dc5311862e2de2987c237027e4c36169830aa6170c6450e53098932186a975c32112513c2e26a85f51e154b7e16a86010c591e0e96f878323da4a4c97592f9062e4b7e3c191ed25264bac4845293a5be05448f4848b0bda0c1c14f83cb04a605f4949801d22594c1e4dd9305863a28ba981c31712514bb618b92eca6030c744d952ff930e0c64515529380c205f4949817ea5fb18241c28448a5f7106422452f9863a2432895c3c5225613da484c909063224728a4c35d22914bde2988ea30ba54bd622b8461179d4bce26c858f0acd4b9e18d92e6a5e30c5c977c31d1355245618e8914a5db0c744db52eb8f064ba618d831f25cf0c844bb52378ab613fa913c317124d33de18f8a248f071e0c311922719ee4872913c783244e189c67b9236a5cb0c5c4ab52e389b6153c27f52e1923e0c6c50e52278f0633dc3139226a5bf10840ac848aa5bb18242965285a50a2a5a96dc35707694b662f6830699ef0544245835d07691e0e3c191e919ee40da96bc199033a0c224b4c45712d149e61008276a13b0c2c756c3050346057267bc36f243a1dfc3c191e702ae189c93c8159090e188c1d586c7213a009413b827900f6078c0f980eb079247fc18282a705de174c76b85390be24834914831f062e33dc756895ca4f348743119227a4f2489a84ec6c7213a020a95bd2b70f794b56342844aa5a7182429b52d19d3610ac1a880e100494b3e24d8478a59b1ca438a8f08a5970c5c964c31116054b1e14a8256a4130c4490452c5804203a2961c62515294b061878a12a57f283c1878a24a57b28641878a2ea5770c5c95cc31115f54ade18b8b06a56b0c445824b0786222c1a959c31115f14ac62308b72a55f0c5c5b152ad862e2da2955c13f02f94aa618b8b82a54f0c5c5ca52a5862e2e02951c2d505c10fe61fc8082a54317a4296529f862e2d1294ec31716d54a6e09f903aa533118453b52978bfe0cac30e52958382020a949c1c501d14a4637d87690c354a3e1f285b8a51b1824224517f89b217d48bf4719884e1ba438c41ef83de078427f528192560c6c514527da50249f2945c54124de48c69188764a51317a42f18448a50f0684060815ca50b0cac4fe52839e5e14da940c31f062e257293fc5470b7549f6498831b145d49869309234a4f71d3c3075279a4f20c6c2308a2ea4f311844984933a4ba24ca93bc55109b6498a93ac317169149ce09f83230e5e0b4c18352718e7216e2937c5fb0b0a186a936c4d70e8149ae3038448a4d302b416752678636288a932c45514bd498e302852ca4332e342c28b84a41b483490c525f863e497a930c31f062e256a92fc31712a1497618f831712bd496e2c1858f17d12e9e24b8499174d49662c1858f1519495e01282db24ab10742f7525388ae296290bd2270636485a928c31f12a91e0e3c19036a49f0c7c49b524d9d4247c2902d20524520c5c18f895d08b6253a922c49b1ca133de4aa80d519ed490626b8fb18a963ec2900c6f320751e0e9008782a4130c5c582520187560194900924d0296053c9049241248a019413e91cd1e6549360bf817d09161084927924501523ccc0e080e8a413482490083ab029e121c0a58065249a493e920827ca49b18a492282951e66095c05480a521ee422407486130c0e492e8ea813aa48307849205245803a01fc12b5209875649149045249a4920c4418b8af4a49328241878a1ea4134804032817f02fa122c05f9208a48f02040ea5209a48203a40e09208a48b0eac9008065029e052c9049240a4870c3c50d5209803a0784363827ca4030194120815102fa122c2f68307033a0cea3c1c78324012c5e1938b16a40348244a292092401490612b807f004948fe750922ea47b15642975209891617b483b8307241248f4312921d063e0c5c4ae8457129d48f611b923d062e0c7c4ac83a112a60c8c4af895b129e) (ReplayFast.packedGroup 6 0x4c1e195930c9757116c5d5425584aa4f228ddc46112f5274627291ba9387115c5eb488982a20c1a12ad25b04aa4e0422d846708c24c1c18e89d111123bfc4e1530784aa4e0426b9307276f17cc7d851bd8c1246f2983c25508ce116c9c09307063a4edc77f888aa76f0c5c4d642618b06098277bcef71ecd4e0612a845b08ce11849c0897d12f63bfc43c538184aa119c9c093731dfe0c64448537388b64dca9c0c25508c24e029d4c45b08c226fa9a2c151268a432294ed29d14e14d162589072a6570cec15382a30a61271e4e3831d14a94c9e02a83c4a60b0b542ff872e9dd3160c7744f51892e43fc7a88f0293170c5c4fc42679eb60fb2130c54704c1095612a8267063209549824267a656262a130c2670e721c4c393910704c248ca966d2cd24654c8e0ee91a585024692983d25b27221184983825526564c8a983d39108c20954983532588ca115c4744f879f0e1c42888d1110e6d4c86191930ca62f01d438184a2a61b17f4207849b2176187a976c31714f5496e9a2932084ab09549a292ec97e3496c9d48bf0a5ff0c5c5a152ed84aa4c82836c2d50c061cba77bc13f02f53ba60fb8549220e446413349a98b06152430d89879e7e441a15cc1f703f2263212ac2551dd209549de831d276d095612a8ef7057226a418c8987062e4c5a4d4cef704aa4f1415cd30d264a0ae497f831d262d0ae64d490d7136d095612a8efb0c460ae49a78ee98c464f5215ccee90572261e976898685733ba498d906d092e0ae426b8583062e4c9c206854927b21bd439390ff0ad204fc11b830b12e60b4c2ff8744a7b31ce43b185bb067e1882993c31706da25ea98cc13f08f541b615c8ef7264e3ba618c82b8932f0aec4cb42b9a6360ae477b8ee91dfe4c9483689b712ee26ac206854909ae07e44c891070bfe0b5478c506da5fe125c2c1831d0a92099c39b8ea1270627b2774cee910fa0db423189aa9dd34bfc77b931b263241b426b8ee9063a27b2774c40d084a125c2ff93830ec61bd43a290ff05a604fc77452ff863a28aa836c36d2785099e26b85bb04ba099c8369232932f15242dd42b9857204fc3118ef726364bfc4cb93d5862e4dba9b0c31913b1265e18c89c9264e265c18b897ca5ff4bfc9a7d3d514594bfe72492ff135a26bc9a789b6a5ff392498c831d26e64bfc9a7c5fd1ece160c9485319863a288a986d3191461265e2fe8f670df61da48f8861b0b06265a15cc2b9279125fe18b8a8885733bdc259931b0572188c4bf8323060e0b4c18b8e49063a26444d689b9135e26dc2ff934e92ff3bdc259931b0572188c18b897e9393125c4e4497fa7aa4bb472484d70b0618843b187650e4e48cc11b830b05a60c744c889ad135e17fc207872e85734dc4311930d06460c1c18482d305b2094c14a82a126c24a144bf832b05714d869788a23145627b45168a21269f135c9c1840f21f94c369b8862325fe4c3418c897ea5e317f42ff89f292ff135c4bf8973131225f42ff92f123e14c3626b8a2313da28b451085ff1e064bc62c1840f0ec61c9c3a2930d2465239e24b849911cd392624b934e857327fc2c182b91c9148e691c923389ae15a287ac317170d3bde0a88ef721ea10649d750f584aa4f64209841f06e93bde0a88ef70c0e432420c8e09091e0eac9af90f526c13bde1b68ef7063a4bc418b845513593bde0a88ef70c0e432420c84b11c12123c83983ab26bd3bde311836d02a24f642f285e90bda0c2c18390731de60a7c1918ef70b52123491e83a127b648cc18c845512f94f6e52a8a4f266629329ecc15120a23bdc25c53d7862e2dfa9eac31d13714f4e88c85be8d7b16ec35e8346a7a313643008581270f082c2864ee9a70e3ba29e7d03b279b21c42b353cb807e020a211c02308454f2612a8efa99c30544670530187460f0277dcefb2602289a993c31712fd4c969928a22a63f4c9c98f53c7a5da4bfa9e2c317263d4f0e9778a1e9df70c6477d53b18de61c429cac35907114e2e4eb831916c54d06074817aa5270a948a84255a71605441b8934104aa4a4c2498c270aba4e5212ad38b02a20dc412a8ef727611af631a86bca7830e8489153bf8156101a9c5d3bf27164bfa9dfd3bf27164c7a9d9c5bb0e724ecc39b53bfa77e4e2c99053bf86de4d049c59317277b188c9b753bb8b064d329dcc54d26994a6e1d0929aa7671c9c7509092a7174d041b893b32772054412a8493184e4e2a9dcd34526820c7418b931925da26bc1b789a90746175c9dbc62313714ed62c19296a76715749a053b1a0e617b49d7d1ed091d4eb61d19122a0e70c2c8398306a70f007c9c353ab8e3a1cda9d4c58117d54e260ef8532a707160c2ff861a84ab054412a848ca6834e249c19340a74f136c9cf5383a7120dc4990846127054c5e98b90d726154e2e9c582d905b6447a9cec60927394e9696e93a3854a3cba9d0c385073d4d560f09354a73f0e1496e530d846e4c329cec3850a654e269c4932aa73705ec0bf809d00d54e662068ea8a72f0fa42c185b8a7174e2c77584fea7134e249cb50ff881a43fa9cbc37125e14e569c584ff06d23bb49b05393a6564d029c8d2f127054e3e5df846711c94e3616c8304a26b17fc89a538b8bd61384774538988c24d129c3c0e926d54e162fa8a90a70725ec9c0c319143d4dfe18b8b8aa5274a4c8f5537da6be)))) (q (q (ReplayFast.packedGroup 6 0x7ec27f547d83de095a99fc19902bd2f8e0c0817d017603a25dad33f176a2f8a594cb29172d51ee18b8a52a8f337cc10e8c60a8ef0c3c19589eaa8eb00940a69362a8e703f40655471862e27c2a37c19d20e525d61878974a8db12ac83b546b81c6419aa34c59d0af1519e30c8dcea4ab182492a5465a2b6174aa31c4b7236e51860d58306931f0cac193898e9ebb3d7425c848ca8bf0c4457b545d864a280aa2dc5d1079d4af60a792bca8b30a5414d8578a6ef0c5c9bb54578342040aa2ac1a128a703040805451803e07f2a27c6f3209d51362608619097e36d2a25c0b301e5500626e9400a893118445a54478aca08eaa22c35d07652c1e58383172485131e26e84c6a88701e425d54419c12352aa1fc2a3042550f615385aca87710e48724b2996520c945785439804a50de210814f286b0ed424754338bce17b42245431810650be258942d8296122aa0dc15120e52ac6558941aa85700a40235429943e0c4457a5427818a17baa0ad4151ccd503e36c940ea7c313742be8f6f09fd26964dd830f1349315e0d4813a909f4f844278c56898f131c2bc5425869e1122a11ce3d18e208847025421862e2992a0fc2a5042550769888a7e8c9319249ab52b9a5722892a0dcb05065e2b125e6ce4f098a366a5dac49917992e9e5d38bb4a833053c24748458966211425c54179582163c55f54159cd6186472754139bf638c41108c66a6df373c715821b1be5213e113821b189121160a581c102f51f864278845092a20e23edc7db0fc211543ee4827904e115441c49bfa6de26faa08c14701ba07040bc540f98d238cc1108dfca56b3a6c95a8024835b07040d65407862e290a9fdc065079d2a96193832b15494f162308aa2a2d3071c2684bb59752126c5da48e791ce23d424d88e891ef23dc24a88f298af37ac8b48c56a5970b741aa464d806e193295ac0e108554a5694a8317061e286294ad2b5145d484657a832f15692ac619583271561459e5b5849716ed2c1e5838a30a2bf1ac43b24e1f817a02fc2f747bf818617ba3ccc5f327891cc605f817e8e13067c25c41c5838a4a5236cd4131bd6089462b4649833e05ea263d1e709ba15f470f84ff06a207ec263859d0b3e084c31186d90766172413c864900be0094041814f0842122c258819f27f5192632482ef062e20343df911710051b662e491208c931e64187879c898f137470f84ff03f615f41a88649074215fc8f39407075e504431487090b5611447eb84c700fe0a9413c802500aa053c24584930db2457c8b392cb062e48442ff861b0ec61b54188873115e548462a18abea2cf4a9c18b85431715457e18b8b710a862dd236cd2bb22be0c5c90886d915662cd48b38af2a4232b0c5c38b0322cf0cbca0b515f862e2e5436c8b3c8e13137430285a322ce17bc01280bd22be031c0bf848b033e3fb2263c64909ba15f470f84ff03f6501c314835128220ebc1d0857f23ce16ac2288fd700fe02041528279004a01540a7848b092612e430385ef22be06bc95f9211281e5054a0c8709098e0fa42a18a3a8e131c2c38486d51d420f0c94b89eea8330c3c50b5415945a150c514540f9522150c54d5211a81e5054a0c86d913de484451d5419942e2a344ff8327282f082c7025415945a1b6450e540f94861b6454d540786a20ecc8ac912105360b3c03b80a9004a422405d817c9c3f13f413b85c51c3d1b661f486d907854e160ee8690a26f0c9c917464989ba15f48f386271c3e44dc32452bd8842122a947c60f1ea64e12904c1c7251e134289bc06522420ebc14d82cf00f2072489b4e1f84f609dc02f8cd385360b3a324d1e7066a189c31284dd0afa05842b181fb05de13f41a883b32822501ca0785a31e5e192466992cb0a9a4822669ccd30a9a4af2669ca17061e28b2324c2591bfa387c7298e3303ba0a3c13991cb19a6192463454118bca1084012807f22ce16aaa07c2a904f2017c26e857d0c4a07ec27e835107660bbca0385a31e5e503ca089413844608b462454119bfa0884634540f80720e648248083281b12b4268540b844637caa04c9ed065e2812a03c6270b5601fc012814f091612ac26693fb8c16457c2f751e789ba09242bc93fb02a2479c8f78308a80b06ac19d53fba7f61374a01c2492803455c2be53ff862e2ce29fec32b1ea14fee26e82490afa15e40329121075a09ec14d85c903f60b3c03b80a9004a05340be53f994420cac4f953f7881e11fa918d23122e54fd63478678a7e7017c13c53f196da0c5c53949bf937e2d329b7d36f08ae4dbc23288c0a7df107c1da53c98b063bc29dbc2950595098612a8627278e135c9e4826127de26249db89e8a7df135c9f893ef26354fc64de93b712ed4fbe2c18547269a0cfc19b48e188be23829b7cb3f08be22fa482cbc9120a11645ee49bf96ba116446648818a8e0cac19b4261a636098418e936e90ff21fc22b8465110121fe4df845f10fd4016227900508914fb6794839ea7d717cc2fb8bdea7d317cc2fc8aeea7cf05442475315a62a3aa29f2c07b00f20cea9f1c4d70acd4f8661e8dbd0442371a9efc29906754f7618b89fca7ab17e4755534fa7aa4d3a9edc4ab219149c63899270a7b3071c85c53c9a77a4e4a9e2c5fd0bfe2b629dec62504a942ee2fe849b081e42ec30d5381881a103c5d843fb87f6020a438c8711d51) (ReplayFast.packedGroup 6 0x546613782990616068c0415517879e0e848935515aa2609149be5513804a05649b155118042092416d8feb061605641d9550f849246b4a86c27b013e01a27bbc2191eee15e2a85c2a70af154267ca852eaa0f02cc07a5505879601a24c0ca7503ee26024edc1f903ea276a96cd2d906f93e6e7cd87c4aa070c5c4664f199e3213c2a80c4bd080d3df61cf88f71ef93a1e04687c5077e3a1aa7fc193289553f652c831716a553ee5dc846711bd53e6230846511f5259e4b380d3126123de050809b073d239e47388f7120153de1c292d2930f261c83a54f589c615e29c3c601270d53ce6fe8d3d05c6394aa78c05f04f953be1ae8481077553b6122830aa9d70a8c8a854e9918a0c5c44d54e7863a226a9e9d3d309f120ae1d791ea8c6f0cbc2fc8545105618dc7a95461834a5182628c419288920ae105882a9887539c6288c42a9cf539c110821d1b99539e6e182271be1539626181bca9c700c4048828100e9007600e937ca2e7125c8b954e18be63aaa7c3c40d09ae13c41d18f86a1f7103c87d54d78bf24412a34c24906120c142f580c723ee15f2654c4e328d13006a6b8c011951537e2e291d2a9bb02ec05f848aa9b714ec2c285fb1de153662ce902ea9af05ac65454d59c96141c6f94aff97162bfc1978abea9a7062404b8656a9a30a8412b4fe79fce375c719821b1bf93f9e7f38229043e37aa7f3cdc7044636f258bcb5b162e2f7a65bc5a91fce16aa654ccb702c632a2600c1671ab12fe66008bf8a187430c2df4995a9a227e40fa8994a9a307e40fb8972980315142a5854d17ed2fe6a688c010a862fe2a68c53f0a92301aa67c02b008d533615385a89d2f047c74b54cb804e015aa64c027005e310aa63c0b701e5531605b8142a987168c1258578a98343dc12854bf890a455aa5ec47302b952ee1428f1ea97314542f754b78cfe06faa5ac43508d552ce1a583d906f552c60138046a95f031408454ad8352041a965c02300424b2a4b6c96d10e606dc4ab54ab9136225c24c88a69f7b028c7de4fdf812e3f7a49ec93d041625b2a54c1e7053a3cbaa53c0b91eaa0402a52d10100f63ca2a4dc0a5052e0b3a9abd357033605eaa2bc0c128ad526605181d497832f9c5e0846117f152161ab8388a6631614917854305761cf2435d331036e06d44355331918206cc4a752d9a662165a8cac3e30b3545de1d7848ea2eb0a9410b4fad834e041a101cfad0405446670f80e8a1fb181c30b48dd8bd223742475071a1fa187a7ecc5ed0bce113237fc4a3028619bc37f4fa18b0649c48834ddf8b7244642784d9589c614ba68cc7230ecd342e1d884889a0b1074227484581c63bfc4224ce7879241c2639c03b26c603040124c278a12141472e485f8e261b9427c82df084d18ce2ff86331e05214e126824104a921360cc815a906f02647d0482782ea0572412cf0d0429207601480b502c6023c0a19485008d1fa61c4802304291f860ca843328951f6e14e80828f8b0f641a583788f6702d40c281428f5f13040c58fc08f4f03048fb47a3832a3f623c6c57324151e2e6ca8d91087234123bec4dd0af11dee31f80468a6b138c40241d783ae1eb422d917683af1eb40eb807d097245dc24c8c270f721154412803f007600741b88853040207e46ef84351a31075e0eb87ad0a6a217c61387e120ce209a29ac78d1071075e29a883903ae1eb401f803b08b6117442f877d184e04bc21984310982342a0ebc77b0a6a20e43d6803b007211743be80e303ae04ea3bdc535104e1eb23bbc15125b114d63d6853522ee1264613884c8a6b1eb43bb87e1184e14d43d3883708ce526a29ac7770fc21e2c3c68c270f5a14d422e877a8a6b309c29a478d88b61eb23c5cc270f461eb23bbc7ad00fa12e43c58c270eee1e343d1c45b0f711e3661384130f5a116c18f94a50f191dde20987768f17104c03e84b90f5a12643bbc7a706221e2a3b6c7ad0bca1ddc3068c270c0e52843b687a31dfa526422e91748f471ddc3038c270fc21794639876d20a21834a50830f0fb51db63bb807f00fa0cec3038c270fc21eb4260803b0072075c3d1813520ce5264413876d08ba1f1467347a383ae1ddc01d803900360394309813a8eef1dfc3d687e908ce11842f287770f461fbc77f87728eef1eb4233845b103a3bf43bb47a38f5a1fa42308609062e1ecc3d787a28fd352843f4831b0f191fa6a5085e70bca01f4a529195106e12dc9a2830f0fd152963d6884d08ba3bf43bd54a3862e1ee2a50c7ad101a309c303881109321fca3e2c7f306561f12a4fce550a12392aa4ec3a10aed526ea4d87768fbb15cc1da478b8fba41443c5549b81c61e2a415c2d705c91f863d687e10932125c41554998efa12643bb453581c614d23d7c371103e1eba861d0c30c1d525e624850918c552564028249266d2136216881d104a1154426507f8bf641fa8b0c3d322c1524e0869492a4070c5c901518d81164632818c0892061450e05c91428d3f00cc34f5019814240628bec03322f9524e0c3944aa17f044c8b0851d0e86005400290bea1cb013c87254918e2613e29eed3dd1581523e1208308a91b0a6c869548b892e3c0a165d459059552262f285e7019551ce9af802501ba053420e9472a90f026c03554858cde18ea294c5290bdd520e2068426867306ac19c54818826105c0af547f89c2)) (q (ReplayFast.packedGroup 6 0x554460a4f0da952322402880811e5e085c01980790aaa1a746419095072a14ac1c98f0d1932326c64a8c8f051a0f5c2d88097098a4024a69509581023cbc2aa869d190652a4644805103be321410b850103063244aa6851b193208a46458435212a325404b83d306fa32e4364828b0a3a323c07981a3215542560408f2f2952077c2e5827b2129553664885550d3a320ca548c8900a2060c64d83e1051a55322e7c5cf191546c61f08c9a8aab020410b91b11932305403c80811e5e077c642822719163234167855505dd46c68d88c14aaa70e6460a5551a17a047c0cd8c82aa9f10e41be554d886a32e404b86baaa97077c7c251b1a36202047974f0d8a5614847868c99182a46c60ef822b19093c363d3869d19063ca40f38c8919360a3402884e7003e14041bb83e12a960df4aa68c7f0256069c8d895490a3e0e747868c951d5e025c64b818b0c615536364851d02161a74641818722fa03cc04a90ab1916068c7ca554b803e10b4aa39549834e0422aa3c43518fd55160c993d8aa873a8c642554181523ebaa9fc395193143ce1a5837a8d770e6464a45998a02165c64a829d1912014414b8c8b054a326c019827f21e64f6438787051e6a19e435d85990b663264290837d19211aee0408619192e12e425e84cb19060d0c08a81be8b2f0a746448051052e322c1528c9b006609fc040809907ae16d432b864f0d7619bc2cb85990aca18646498c97097611cc2428c8121563a3617d8144801f064c01982e3001a3cdc7a0868300260832006c00d001e3a32318c42d0a020e1464880370c61453613f82970532321c64781dd05c60834333914ca84f030ca1346a1815a325403c83d107a60f541eb8c931922325c64d84430d4252127c1c3d51f0554f664a80a707223054a9dc22d193154e60d585731fb554de0528c8b072a32641118229190e54d67878c84aa6700e4a98c0a5010554be0c482850e1d4f66028828b1e6d47ee0d48102a27f01ec2d550ad8146089c60a502d821231fa812c61921b53e26378846e9de702642db83f0906f44046424699851a08ec34c85968f4f0e3c648469d9d8e323212ec2230442326460a825d073a325212ec50907c202642da8221182a32347638c83238a1b7c79a837b06fa0d2c12e843119261a7464b46cb878e47b2360c443212d1a86084913f018613b234ec1af030e061463f869b990206043d3425d8696324c00883490582326414385b501320f4c01b86570caa3e2437186bb0d2e0ef412e85970a021424643869b192e455c240901f190a426c10c8c888d3702642da84bf07e118be1138c8484bb0d2c1a68017002202641e98037078a1b4c392856d04ba18bc18791a485830a1c2da809907a600dc1168223045230546468c87190a3b1c7878c83191e06241609099069200441a586571f12324c35d83bd204a158c1da42c18d361a741148c85045a30546468ec71906088c6438f0f191e06242da8099050e0b0412c83d3006e1b2c79a87051e6e409402885631de6322234ec22d044608a460a8c8d190e32147638f0f19060d0c647469b850e0f4c34e869b0d423cd436086e32132409441b83490696158c1de83b5192530ee1538c3b2879409e1e983e1192a326c7e2896307fa409a021c04319063f0c09480c11902063c64793e52171010e0c2818b0312320464b8c8f212e10f4222804329d6321a801c2f91ec5010e84b844320723224648945502563054216810b008647bc64d40438086439c004902c80870f842848051052200ec01a837b044208743628f35191632140218f37200604a46418185031606246408c97191e030484b8445087a3b5c856862b86aa0092021c08f0086320c31580b11f85400ea2a8c81030a063c6418c8f0152400c9ec91fa9dc73b8c646552d9e5204ac646552b84e63dea288c5170a212c7602f818096232c442318b1c99bf2dbc2308b449803549c189831914092c966008cde95ff29d42308a4a955b2bfc593832515d52aae5738b83064a2c924d3c9a7157a0cbc57e49a786560c9c555499995fe0cac1938aac931f263c4c8899b065e26f24c7c98f13320c944d353c5887611047864d0f9a1a12fc6874d15985e045c6834b2995622ca2651cca3064e2aa419593c4994748442308c9f95760cbc57d425b993e098c12d8ca2993f327c12f8d14aa53111c2f74479881e11e2a93c317063a0c444cd51cfa39e22cc18b888e83d7008c0f5923706e954960c3843501ed47161e991c49ed3021c7b44f8181260fc47c08046aa473d6c1f74d95843243e413d4d7f8b3a365265cc65122fa31a600a8378987b30f46eb8dfd043a31a261eccb9044a087c61e4cb99b7a08ac6244c47a3b652a465449658616068c182487390e62594069892a922732e44894c45843e08946224c43985a30ae6bf822518551e2668887891b1530b6115821f185930ee2f5857123712aa6193832b155130de063815a983b310c6238c1d186e310c6238c1d18752c4e5698b13064a2d3a58ccb1915b60c945af4c47988608a4115821f188d30de1118c36a79b02e4074533588224cd223cc3a3279a11e2a90c38f0269547e797852e9b77179c2f5852c983b0894116822b1b75306e60d951f182e096c60e551f84be098c61d551d82ca06ea62ac6cd29a530e61958c609837306c61c826918a9546e011802105b9) (q (ReplayFast.packedGroup 6 0x1a7c28fc51d00061dea289c7472166326a254c2970a490f768f98c9a8753199434180f91fa6450211fc01f0429031633a86b90d2e07741718239056a3f22022c3a900f6011464d829b19160a946438221095101162b883a90182320402780c5018601cc28f8c8b052e321c11f80451dc630541128c9907ba144c64843dd990e00d41f0864f0b9e511c64a4045847e0ea428f8c8b052e321c01a80c119020a64647829519120bec061830d0ae2013c03983dd0c9e195464885091dc6323460a808f008a320c09488ba8cab0ea428f8c8b052e321c01a8571018232040278073047e0f7432785cf192a0a64647829519120bec061830d00420e247738391192e326430c8505164d08fe0608c810752147c6458299191e0a5464482fb052e321c0ee857100e602c40108f3b0cde08fc0a285630aca11cc1dd8c928a3f19546438695182a007c06180c5045a326410a851f29711a561d4807b2a591956110825d04463054a9f8c908ae30ea40608c81003606140c78c83191e1a7486a82a3182a553464543a98036155404183a927ca323a254d52d18290ea62548525190e031406183a90a2232642b7c555044608946458405aa6630521d4c01b0aaa020c34a8f2d0952166c0608c81031e0c8c2928c87018a030c0588021003e10141d48c931e1a14a41dd8c8908e63a321d4c0210952436c7528c910b360304640804f00e6063c2928c87006a030c062801b0aaa020c20286570da2195434b83230162007c1a583a90a5232240ee8f27064208e21d4c0350aaa158c1d4847321c617bc2b8856ea1c7111425d50db8952166c0608c81009e01cc0c78525190e00d401080c3018a006c2aa8083080a195c36886951e5a0c8c058801f192e436c6498477229e0bec64485290ae2158c2f783a9069632442238388a1b73204786848b07753c3601a85630ae615be9c28c88880b101464b83df07b6324464983890ade54a2202c5551d4a32441e98c95080a0f6464944058b560ff420289630bde111425c4ea588860e2234ac4a90b360304640818f0a4a321c01a804f018a030c039801b0aaa01d40418695192e3a941e983d11922324c22184ed29093a962928c87003615540418c951f46029c382cc8b0e07088460a469587aa0f7c64a8c91015a54f4645459b803615542cd44a980361554254859b810a020a254cc9b018232040c78525190e00d402780730b360f7403a8f370e063cd434a842d0952439c64844a9885a0304640818f003615542218c970c3212a486d847308ee325464983f91dc11a560608c81009e01cc0c78525190e00d41ee86550e0a3a9464b86950a121414ab38c908d2b18640398555232a158c34a81069d4b0f740108389192232342928c870a1200d40608c81009e01cc0c78f370c7a3cd4a56810b02563c3460a43dd818603041f183e107ba325c6488c931dce52122cdcc9b0a4a321c01a80c1003615548718609020e1a542cd83e307ae325c64a8ea50971166e2b18501193632040c7804f00e6195403a87051e5a19fc2cd8619192e042c0c780b10036155404184bb097211cc25e81cb028a320c19381be8d2b0304640818f0646149464380350186007c2948c8903ba0bec34a8239191a09640958c15043a514464250e399360304640818f064614946438035009e031406180730162008400f85ef09c614a464481dd05f61a5411f85651926438c03a8f2d028a11cc1dd50e38042006c2aa83d7076a0fe464a4695809e01cc05886951e763cb4327814507c20f742398c911dbe324a294c30704ad01ce13f801f1e5e01ca292c01f1e5d0a468a78c9284a71494294407384fe006c00f8555190e0a4414182891936322c644807304a61b1c2d44073990e0a24644828f191e438c180802100364d7c1488c9b003e15542b88073192e54e420e9257088a032aa9cd539084212ea039cc87051232241488c9b0ae6324c2b1828f191e438c1808c8105f20a0c645855504fe54cc60a801b21aa320c03980b108ee453c33886770c7a1b441d495698012555a871cc870aaa09fc1478333191d15be2b790e2a1f3305425f9565191643e4ab3c38d193143e62e79567299e321411290f9190d559e1ea85cf0c821b8c1f885af0b62114464d5565982a558e1c6953a9f07062c7c1474787ae0f8464a8747192155862e78046aabf0f5c1498f36aabb323c0c9804318fd556e14d9532aa630a9c01c85552a61556614d8082aaaf023caaac11f008d511e1bb857f072e14c2146c28d288d45f68be8378aaa7155413f82872a66322aaa8d1ef191d425634391408b9f024c04b90948aab173c6488555071e30522aac5cf19221554a92cc8723370e341128c989e1b011c004837a8b9f173c64a83d31e1a31fc0d08c81009e060c2aa8c87006a066c6418097034e323c1478f371e6a06a464b80811f0616bc218837d21ce14042d58c9a9e1b173c64a83d30aaa321c21a8f0d19061a740cc819d182a320464780930eb13c362e78c950306025c26281151e1a199433e8fdf063606fa786c1150aaa321ca928f0d2335173e2e79552aa9b088464345cf8aaa321caa68c99010208842e7554d8aaa0894643519b85c6323a855c09501224256641869d18293c360c181a7034606ac63f90ab2336325a2aac0791e1a31fca968554a01319ac366837c9e1b01e4786810b1e52) (ReplayFast.packedGroup 6 0xa64643805103ba3b8c647803518fe06241c982e3192a08342e786832abd09761e98187022a10d412e80111971097608a825c8523320c0c581850d36325a12ec187086a45f212bcf3508620de211fc10b020105161a78389278a085207cd01b192d03c601595571906089c0548c8a80db062403640c583164382036c343037d003e60a800f00da322c01e8c8700fe15bc8c58c98801f1554007807385363e8a036c03d2a99003e60a8c8b0442321c60a800f008b4404317400f854a5532006c555003600840788c91018a320400683e107be0f641e98c9b192e324c64a8485076646dc1fd82a50536321c64583990e0500360368c9b047e321c0068c970036003c641869d291a1c12007c00f00da326c0a2859b04ae011463f80730162061c198406d801a325c007859b04ae031464080f11922011463f801b0aaa01b46458fb3192a03e464190bf080903e6007800d192e006c03690d3191501b60788c91047e0974643400f84ae08fc64380f11922011463f807300da0a4464d8509001e323c14c865480db095c11f8c87001a325c0788c91008a31fc058806d0b9e42ac64a8c8b07ba0a6c14a80f919363224334850921290a4612b823f190e011463f807301620a9c1508c8f1912064c1718f9c847f149411f800d192e0a7464482a5193601440398297191642ac0228c7f00660a8c64781930cae1b4414885550b2e18c42cc4291818a32040788c9108e612143ad8c9284af03c464880452a8d03262428eb0801b007c0068c871e62323c0068c870952322c855804518fe06540788c910872124c0628c810192007c10a8f2f231e1662006c04518fe0034171833d191d003612b8c8b01e232441488c9b0a120ccc0228c7f032a10e403980b10b3600347a0433d84ae322c0788c910522326c2848515066703c4648804518fe02c414a82991912323c17185710f450a4612b8c8b008a31fc0ca80f1192210e40628c8100e602c42aa829b0b3605143288f410522042c1718c83191e02a4199814d039905160628c810042007c028805319120514649429184ae322c14d859b008a31fc0ca80f1192210e403980b10ca23d0408982e3182a54c46474257808a31fc0ca80f1192210e403980b12156088460a869d19060a4464d8257066304543284257803e01440298c891926095c17dc57329a10a46078825d1921095e0628c8101e232440228c7f01620be41808c8f05c61e8c35b8330828b15cc12b8159077503160788c91008a31fc0198073009e06342898c8b052242ac28080c5192e0f7c32b86cd2a9d031617d8c8f0a26322c062801b0aaa0a441d48c9b06fe011409f948901e23244010814507b20f4c6498c95204e14cc2e1878d0ce9051617d8c8f0a26322c062801b0aaa42ac041804518fe0634027813f006601cc05880210c9e19bc19e82f926be05140658473083a510a17dc51319160dfc643804518fe0b8c17d45138752326c1bf8c87008a31fc0c6804f01e2324403980b10036155414d859b010654cc05480ad182a320c64a811307a650ec34f8513192d0a46645804518fe0dfc643866705c6323c062813f0042006c2aa8675008a31fc2aa813f29120ea464d8c8b018a199c1bf8c8705c6323c34a8c970036020c855818d00e6013c01986870c9e19bc058855522b60cf42b982f905211a5600d80830042007c8ad8c3b067a4d7c92b953906151a1e0228c7f06fe321c33382e3191e322c06283a9193604fc0788c910042006c2aa83d90106324c8ad85730ceb0cf49af91b88ccf322c17dc0c521560dfc643866701e2324400d855507a6020c64a80a70e05031685583a919360dfc6438045027e522463f818d01e232440588555054e0a846478c8905c60bec0628667028a0f7c2398c971a0a12ea1d4c37f190e03c464883a90cab097464543a9875203c4648837f190e14240228c7f052a322421a914c8753166c0228c7f06fe321c1d482e3191e14562aa833a875303c432a8c9086ff08fc00f8f310a02323c1d48c990a2a146c1bf465587c21952333c0f1192219560228c7f009e06340588073086a3d021bfc0f11922326c1f0804518fe0634027803300e602c401085550952322c85594a90c9e195c644866f0d9a0bec0a284730af20eec649834b229e0dfc64b8597885a12ea1d4c04501e204fc29c83a9054a14921d4d4891b7614b42f480ca81e3011463f80f10752321c1718c8f0b2e30542aa833b0532088464543a98b2e30541d4801f0a42084464c822d1915165e1d4850101e2011463f801f0d3a320c0c38655191e0b8c6438f2f070a0e4c2cb8c948cab006c2aa83952a6e326404182990546322c28fc223190d144e171955087bb011463f801b0aaa0f721d4c3a9071632521eecff5015a323c7ca82e3190d0ea60228c7f00360e3c1d481870326320c64790d52aca322a1d4c38f182a173c1d483dd2a490ea60108389085a011463f807301620ea4079851f0ca10ea602290bc81e30e3c60a83a9190e03c4ab18c8a87bb007c1eb83dc81e3007c2aa80f1052e144a1d4c38f23363052078c04518fe00cc03980b1004203c414d829705320a5464d8c87191e32240c9805107523cdc2e78c950722326428291410d0e0e4c3348c15217a40822b8c667228103c60228c7f00e602c400d8555010654cc04280a9182a320c089818701e2))))) (q (q (q (ReplayFast.packedGroup 6 0x194a3d1c05504b6344c1348d248ef721cc3bd80d101aa227a3bdc8df019e29323adc58324651d4e2ad90468e8f028c89647058f5e3d0caab43db87b642d2381c2492a22479c84e46d19f4a50f418246bb8176057235cc0bb0332057235bc09d00d11a865528ab68d3f15f48ac827a8d3b2ed45f9469b895a50b234cc547066d1a56124827a8d0f0fa42dc44f38e261a8c89884f28d071a0c70a8de7043a31f2341cc4518a608ac6e246758cea1a0c6158687098630fa343cdc1044a3102341cc2d0456087c62784c3189919d633a8d811bca130c6f046758cea1a0c10e8d8b09863842341cc35098631ea33acc791c1d19a62ce85348ccf15348828f61046119562cf80828c6317cc9f8462f88360e1c22745cf870a45922e1c82d0b8611942338ba88b8b53e4a7d45c3905a2f544168463176116662cc88ff11c61154478459b8b36337408e8c228b37045c0888c208b33166499288da8b33118446c4571a83e15e223ec3a3211e11f22b2c53b09aa377a292ce971a2914562f285650a4a145422f8efd29cd145629285e50aca145422f8efd1105145629285e50bce182428a84050aca50743d6845f1dfa0d8c47a92b5048a0c2c182813f2641145630485710a2a2c522b8c5710b32117c45c45998aca179477e4597876215da2b8c5650bca117c1888efd113515be82393ae8acb149422b8555a5fe29220bcc14d061609c40bc45258c1253f2290c24f223d147e17384331e0514561888a588a27178c2f38249053a4a6c18544a987424fea253d4f504ee15fc88e4405a0a20dfea3084b8859b06ac25c429d849215f2148c3af0af908363b6944084130f540cb870e828b0a9c80040f98176209a078cd0302ca3292022c29b0b960b32007c097201d0036646800d041a003c09a82ec801f0a440548c8b001e0a146478283190e42b4a9a400f801e322c1068c150442321c0078c8b008a083460a80f10c5d003e022800f19220a4403d8555015a1d1c64a8c9b01f2321c2b78c990a32171422840f9801e32441ea83d7192e326c2958144801f08341e983e1192a003c64d40f183be0a4403d820d182a084c0788c8b045a32648ae851b23623242078c29100f615540568747192a326c1e9852b192101160788045190e003463f8291010a01ec1068c15042e3c3c64282270456322c64c80ad0152148464a8c831922551c85f4045801a31fc148808500f6083460a8031044215bc10e8c8b1932321405680a9192a320c0898187008a1c3c79b86391e6a03e400480050d3e082c39f838d192103e61488085041a011c60a40f1801a31fc1488085041a30540188c8f032603e464580a91906044c1048c8705c6089410e8c9901e23212104c0f91916323c1068c151d4632140158291001a31fc0548c83022602b464a8193010a00c4a548c8927b218f4ab040f9841a3054113822101f232140ef8c8681f30a4403d820d182a08847978c8681e30114387869f0c720014023404580a24704644400d8522083460a80450152320c08f800c8087130c253400d808a0a740068c8723b618241bf400d852201140548c83053a00346488443192e062c0568c9507aa13141068c15239a03c4042803100860e1456e87b504121c3a021c291008a02b464a829d001a32442218c97041a140487c400d81e21b0c14880450152320c0568c95053a10b4042820d182a00341e990e70f8a0df464d8c930a02141c64c94df19120a24326818b008603e21bfc0f10d860a44022829d085a01ec8ed850122a210fc64886a106f903c6148820d182a01141bf8c870c7203c4aa1437f852201140548c83015a325414e842d010a083460a8225043a32646428c8d023e4704644838d051232441e980430c990116645837f19160a4403d820d008a30521d4c45b08c22cfa14ec00d0aaa0422148c291053a0dfe643820d0e050cf6012836504010a76148820d182a54ec148820d182a089caa58c848523322c14e8c99067a0a44643852123b50a461bf8c9519160cf401f855505220f5caac8c9a8523322c14e8c9905220cc464d429199160a441d48c8905120dfc64a85cf041a3054018840500a23cdc34191410cae1c1c19e803f001a15540418299191e0b8c63f8109085a110c8128c96880b32341bf8c950b9e322c19e803f0aaa42a4aae43dd8aca1a621d4c20d182a08746428c8b053a470464c437f99160a7464c8391067b0a7464c8397192232541e9820d182a173c148829d193200c400685551f2a321c19e837f19120b3c1988c8d0532326c647955d27b23cd4341837d0ea610b4171902c86ff15548c18f32867b0a742e68c98866752a4751827a85230a7464c833119360a44643850919220a74ab343318b8a334a160c29b27950a761068c15044a08acaa18c86852315547ca420d8aaa00e41068c9b05820a74160820d0522326a160c39b193201ec0528c8b0582321c114883685830e6c64c807b0add0a76aac8c8a85230e6c64c80390aaa020c152851e841b0e6c64c820d0a061e9a106c6bb053a1ed41068c91073632642d885cf07c200dc34e8c83238a1b7c3718f3506f60df41a58435192631fc14895530cad0a761068c91073632641608c8b014a15fc2aa8f950a6108361cd8c99007200341068c8b044608a46438c8503be4282106d5530d3a320c01c8555014a3ccca998f951912) (ReplayFast.packedGroup 6 0x247490182490efe1df440289290bd6259446d86c72359249e48e85af1256150c49384d30576377c2dd873b0e424e1c48c4ddf8b0a24ca493c91d24062424402857f125648d474c8929124e16ec39c871323ea07cc22891ac924f480c484829d0efe0aa48d681f31e1649f46ef892707624d7a74cc909123a480c91a8f310afe0aec2dd87371d4224cc94b8918924f24249018ddf0bce17b4402857f053a092480d830923de0a9c18d8317124a24641d08933235e4a5c3b186f50c4a249c74c900ea0370c6c18b892524060b6c2f385ed027e47dc94389332176403e22689229bbf2014124830512ca3ce25f7d2e1062e377a0e5c311126102be0e580ae97772eec5f78bdd08aa2f22800c1dd051208ea7f7c4eb048e15e27c5c24904f12fc62ae90fc97db2fc45f648e188ae2382065c42101953dae0278f6a929310cc50a40c587a2025c0628f8a926b068c17f8c368ec324d43b0894889eb13540fc84f49fd329fc24d8a589fa713a42758ca49f931e0c8254fbd898a35427d9c4c1097e36ca7d1c41908993e567388c271bf91d1e09f87471f2a17a4266848a9f3b299422b8a548e8f1d1c0518f99833a074a3a3c0a3007204fc3a381451f32122c2f485789f333e542f584cd033a12e49a283349f2b00e40518747028a15e25f9cbcb08c62fca7c4c33526be41ca7b0c0b502ce3fa2605c05105023cda602cc0518153d3e6458f990f893d062ad8e969e6309243be4d41886210cc6a04f278bce17ac29744f58a7e13d2792c5fb092e187a78ac12903a13c36a2c92688b7f0fa42df4ef78bea15143074eef8aa645ea06ac08d01a93b9e17781369dc729449988a4c91c7006c01c88e29d4b168c8174e97a8fe447a4b3cf890cd5250e01f839e926b1d8449a48e381d604e23b0c94312be0cbc49b40d5877e0f443b040cf81aa259c06880cf14a50356471887701aa2292746d45d143536d606589d09827304c15d8b9692870c9c19289429b3336646c985b31b6936662db85b11b3138467278e2b0b6a39526f0cb470b1e2d226efc31f1295371607e8c5e9b830e3427f4d2596420c3c5bd428f851e0a2c6f44d158432084c152877c9a27179c2274aab96fe0c5c54249a7934e2aaa681c0c32a912b6e2fc85f315b5180e3cc860315e1337618b86bc97cb2ed45f24ca581be0092515c18514551e9e0c287a699430f7caa7425d812e097264dc0972389324e2fe930899230144a714c8f8442437a645c3d922d51d1e01c8746990b09bc9b34c8384e207fa600c259180131fe056804498a3139ca614a97810e52c254ac123294d2a4e0938fbc8fc304443f047b382c61eca3edc03d0fb52a2e0bb86b68d7305c435c4a8383423c5253cc0391e0d29b61ab92e694bf079c9c64a4f88223bfc8bc4a3d813a46aa515c0892a3928560c694c693fb097ca65492d834642ba450c48507750a86150857320811dae07089d08e7b0a8c10b470d90e609f235ec6bd152a314453c870d08c2293a386c70d14be1cf464288a08e7b1af4645470d8d7a324a358c6b105c91af63118a930d7a2a4c6288a790e7a29b43868a5f0c0e185c54b84970aba2a0c641855915151cf63868a5f0c462a4c3038a2b0d7a185c606855d15162a0c64184930e791af635e8a2a8e1b314453c8455149e1c3422e8c8f11411c366288a7908ba228422a8a4f14da1dac51e8623152e314453c8a2b15260fa464887630ed21bd43868f671d9604fc0d781b51e0224b23b5cc5114f211541b68a4e8d7b1af454b8c5114f2124c24c849714be29b439ed20d061e432450a46bd93fa2a5c8f8876b0d7e0c6c4968763250a0aec99882ed05de0d1c54581af0dea314453c86bd149e3bfc64780e314be3bdc53646bd98a229e4932855914560aec54b89fd0bfe4a142d78c5114f20e1464c8a830a921af42bf8c7f25ba124c2f4926a8d7b313439e84c30d793266302927722ca45ec64bc2a5220132567c8839e99272a54628845b14f1324654b8c5114f24a147a74c8fa8d64832646c57f2461322e6288a7908ce2a52644c607190f0bb430b4c859dfe483263fca93152e31fc1f2838518a229e4231846111422a54606855924c64e840958c5e98ff28ac63f89fc99072a5c640c53b24de1354899876298ff47c415d906b0ecd31f60e3817a98f752bc7f7842a98a34b0c6288a9698f343143074c518c4e2a4c2a68c5109261d7c9428a2a98a70e149504c5193fa28ac3138a930576189454a854d152e17cc88287550c6a16fc1f287570d7e0cac1a38c4f835e1342626c61d1dde16f2608c4d5270d30362ac8ece980f50fc10c8304980b3014603858f181930162c185851809302e6058c130b023042622c609089d31060fa81f7150930fe3038c510bdd0b7606182dc91e72ecc23288f29877160c9388f08985b15f42bb82a10b5530ae88885b8984316142b247a380a23c9212dc7a304b6328260ad45101d52ec6a8d83589753113c05c9004964f16149178d190a192c56a54890d842e0a8c182490b8a864f420f8c24f03e1044e6c28d1d0226312247ad23f0e2121c615d8e328acf0e8c438856691b707cc78548d98832415245dc377089d220e26985d5221a15e2439cf75040920de293857c8e7b1cf4310482d87a642fa413c1870375207608d8fde8f4f046440e451b8a3645d2329c653121a0c3c48546538632)) (q (ReplayFast.packedGroup 6 0xe8c8374423803e108a401c01b22ee05641d78301106d1ffe124933705391dde3bb93e68fe717b49f347ef8036249c68580248fd7149c2f747d385b60392293c01b0a4d1cc6122806506a6006ca3a802506021cc23e7c01b23d2414412289268f974cfc0c047b98036019401d82c3058a4224916817e8f5b02a491141038172040a3cbd42702051dfe10585432269096e60d811704b51dbe6218d81186a08746c5476d86462222106c3d306f1075e23983b280fb11cc0a140779d0a381c2838e78807f160435e403d99f6351201cc3e51841006e00d82ef0c4a00e201dc06504f900e63b6803f0076075c704844a8037083400d916d0ede00e4106803d22e100e603e8077007600e46a4813b01c6074a3b7c039007604ec0e3877e807b1f2c3e787b90f9e006c3b784610f5a109401e407f831606ea01ec03b00721f4c09d401b807a00ec01c810b00361094074859a807b1f2c10694a3041a00ec01c91710a4a01fc03e8797067601dc08581cd007600e42cd8171041a00fc01e845f0fde348c2f390730fd6045c63082e318911fbe01d8039107230e419581171a651e5e10683170f2d1fae01d830f1a660cac3f547d3838e238a3b9c7731ba11f3e18b820c8f9701fc3f7855f00ee0b3c2ac820d00fa00f401d833b0f9e1f4c10687ef0ab2157c03f807d06761f3c2d58077059e1fcc3e585851d1638d23f9c20d0fde15642af807f00fa0cec3e78077059e0cac3f947cf807a1f3c42d88570656420a3e9c7d3057644523f9c2bb1c551fbe31290fd03ad1dce2848dd8841b2044106877303ae00fc01d8d4b18be124c70487ef29411dce10687ff0fe61dcc3bf47ff807e00ec6a58c5f09261ffc3f7c7ef2516200a3f7c03f007a4644969853919191dce01d80390c4a203422b845f0fde1dcc0e3880981c604d23ffc62510191e7626a853b09e10836404879d0fe60834311880d00720ffc4a1855b0aae1ffc40f88028f3b20246dd874f0e2610b43ce81d707fe00e44a1855b0aae1ffc27a88029b7710b401c81d707fe188c4068f530a72250a6dac5ed124e36be127830a9aab092482c83090bd606ac79c8804922b245497589829aa317bc18194c09a9b17ac2f385ed0a664a4c6dd4d49807200ec09c49db92164eac2dd49cb89c2077c27f49c1a752272c22b89c09303276c4c04cbb9976059c0b28ce8997700340b18cba9a8f4dc47f48a66933b0c444ce4d359b6e1314748490f863e243a489c98f1b56244a698c0791f9532e665c801122f932be0268053195d12062409444977715dc5dd4d27a01203ca062c4c3018934466d18cd102ca35c2438c54d10e127a64f482b51729343e1f0837c93cf0ad415d89e695b717dc56d405b87a20efc1f68f5b00b5170e1978b028b33170c2cc4cff886a10cc71f4cfb886610d473a4cf182c247da64bc4311a69315624984c11a1d2eee90a8278956317bc493c421083e0092328c02d1ec117c62f48db485d7529417591d88a5b115c530433d96960c5c52842eb83be08041c781df073600e479782a509f60dbc88f82eb0a590c3671684351a510bae175804903be0c3406e81fd00d2325a186c39b18aa5222175c39b0ca20e3c1cc81df040e00e40778f4b1e1e249c19e8cfb29523a8c79791d91d3a020415285d31b760c347d584fb06e233c417592dd156217c45dd4ab19fb613422f8cd991c220d0c71785b11c690bae27d83710efa4b7429685f119fe2c145628b93171e2e5c16b8ab120ea457c1754cff8a9a2d6c22b8b4a99f73b3c8ec4c55a94a077c100836f1e920cf41c78c55147a325ea548ea304f131568ec8c991dcd2a565bf854b17250cf60ef8039067919461cc8651152a31546a8433d81820cf262ac399124e39a254acc971d4633ec1c78651152a077ca548f2f294a47640408c551d9e0e3c1cc85d3007207f410094f509f60d941b78371223e4b7413c91c3286e12ec8b48e331ce216d45dd4c55a3b214040ef8f2f04fe3c3c1e980371d8e249c6888d4d1a8e014c62a90f299f7077c64b94a9040233c61a8836f19db1df41da4a959a92249c72e466787ae16d41f846518cce0e3c1cc81df0ca252a47518f2f294a3c3c8ec82a502162a546d78ec71cb92a56280803319fe0f4c54a843506fa3cd46988ced19e2349c67d4d31a9fe36b47638e5299ff33fc7408e95086a53fc1f090089a4f0264aa24a958cd61b346934651871e0e6454a86509a4f0f4c6934a9583be52a47518f2f1e1e09fc1528a95012e061c01984c504ba388473b8e8f00a20d0c1eb8f21230919460c38667071e0e640ef8cff1d120434059843529523a8c7978e291c8e09fc1528051012a19441f08e949a4f10d41be4a959d4a3902333cddf071e0e640ef81f3040e010401c94a91d463cbca528f0f23b22a5474e827f054a04c46068fa70cce35546a88d491a8e3ef46988d2707ae025c2da80370312014475d46679cba174c74c8ea5086a199a752c25d1c8d3a6612e8e808ccf0d0c5ae8b5b26b2199a6efced9294a04c46d249278256529246dc4dd1d4a30b20aec91d24062424124815d12ca0b6416d88db053a1dfc8a2415d923a480c48488db100a249c14e82490efe0cec182830905b60b640ae83b12a25249e2d1859f124e48d246dc909123a480c12485eb09c60c144b28927067648d41538623125649f449392351212) (q (ReplayFast.packedGroup 6 0x17b4a304bcd82ae123a5ddc6c704da25924b0c0211c52362c120815301051dd631387750752258490e4aad89b62ab42d08bbb21f12ab6a3e8278803b14e400e8f27060d0076a54801d0421266ea3090728eeb243c3ba8627133614e47578bb89337243c3ba8e9b01fa14e4757860d13360b6c55681d320e602ec7734aad85b603f420e808102a651842d68eb51da6174c8e49236933714e448787751d5e1834177947f042a0cd44cd86c7155a37cc567c2231c552ab62a289989337243c19a860d05de1dd474d80fd021614e4a3f8eaf042a02c42168081030616b44cd8ca31caa34cc6f98505155a392c1f08d26955b183448782ef0a721dd4a3f8e9b1d5e085419a80810b5a266c6518df328fa00841b78069076a09e42e88acf033e069449ecd9b1ad6332c5e68165127926664cc8aac959f243c29c83350c1a0bbc74d80fd021651fc10a8259071e2b3c4cd8d37282a328c66583bf1ec13abea3f85cf06de52a4108908c8eeb243c7578fa90a720e14898877508a73534304946112ca09144448453034e515418347758c1a0bcc07690f5066a33cc2a587749d5f243c30682ef1d5e3ea631389169d5f0e148988fa901fe1074225819f01d63aba898c5390d8e020c2d0912ca23f0e147d485ed223d44b696e853109ce52a493c511f81fe518422548eb8a7a23aa88ac0dd038a03f47734f1d9e3a54ca566c8af08ca2b32888c4b71d692b3e2a28ace921f189c4874bd1968e11944644bc5a5322932567cadd08c22b3a4cdcbd108c22f1248bc54b0c1a266a487c90f0a8a245a487c627121d443677f8c00a12b09544ba500586262bea600c609070a10445d4905a921f243c12a8c0106e24432600c627180121fe43f8319137d300648782550a72443497181fd1396173c84a49a18356069c225498393422844189898283d70e143048fb5200a17a444481eb0a6525d6a938c0112ea25da886d5271802152c4c14fa98c120e147d450f98a620e2c2e950f58a96269a490d3891111245629c8bab122318241c28c5f0a65243e29c891506e24b8c0fe81df0b9e2484487897b08ae25f2487c90f063e115c4884921863a0c8449184571241173e30485ce934735341aa8374922b152c48a4917922e268a879c09d04f1439e714827905860cea871cca520b543862f9861ca1bf124c1f2916893430c4418e89a0a1b7274429750d5817247ea869c36b1bbd084e10c8212a1a34d9418b854d0a8a2e1a065c0dd0195268e4c283130642284c12a892a922f0c74188831f1346095448b503391c640ca05fc0bf01d142f601180211a91084e85e8212a19343d454650c580f6101a2b8c2190ae12f462a28bea977315142e24bad97a22eb422d8bb897a3118422b854517a142fe510830f141542f614b8276a16b01a404f9464977315145dc4bad8a8a2eb25e2c54517892efea2f8a2097670e3c175916492d32efc22d8bb292c3118418d896087530ea45a98457168525864b48960a16725b40d881b511f542be24a8bea87fb0ff404148dfa15e2eb422f88dea15f119422b88eca15b0c3c18b8a10a05f0c5c9974d25a01e419a5f3c3631bbd213683391bf29ba40ac426813a97b32f9c22d8bd89783152c2a28d249207152c481846717cd266e2a28bc08ca7194c81783150642266a855c21921e209da481c54512052f662a28bd897cf15145f350a9883250ba850c079097142761ff8baaa107100c04150558b3a138c4028908976f480c82a4baba106152c5d58bb6a12b30044e050838a964bd2837cfc7073d3d7e7af86bc933f0c644cf506b8302242282ac9450a96289a826c8e308560d9c65244e589ce1392824c4b309720694247476b8bd21dac21544e58bd21394819cca5085540be18d865291e723cc44a845f148923ce22b8465112d2396479845708be2392816d00d0275409e0d58082a04b0d8c01250218536020a47ed02117a6117c47e502188ce116c477501b81c60602807c3631949032e0a780caa0130c6c18f8a269feb2df483a8b829d1f106c7474fed8176039a7f4c5350d793f6e032817c9fa7168c0414839881e20e27e2c2db20093ef6388872524653e262088e8e9ec331847b48cca9d8301ec7604d179a52345c1138c228f971f2c0bf4f5b848e15f27a0c1a708a53cce13b827b1e43027c1674f0ba8aa4d5a6dac1a326d1006e00d8db49e0f006c8f24ebb803648b2558c01b1561249e00d89268be3006c2f84ea580363f4a74ec01b1e0d329600d8ca49d37006c7a04e9980363e2274bc01b1d2d1dae00d876a9d2b006ca18492d803624b241bc01b106d148600d85209d23006c86849d180362742747c01b2379195600d86548c57006c3154073803601ca0a2c01b02893a2e00d95189d13006ca8a4e798036544a720c01b209938fe00d92569c53006c9be4e2180365232708c01b2871382600d94749c0f006ca3941c5803607126efc01b25690fee00d83fa87f3006c1fc4dbb80364d7a6c5c01b26c5354e00d92d09a97006c8a24d498036447a6a2c01b2259348e00d8f329a17006c8694cfb803642ba646c01b21a91b1e00d86c69887006c7f64c398036412261ac01b2065306e00d8fc49287006c7fa40838036020a012c01b0049238e00d8e9a9113006c74e485b8a4e201242bc5db09e120e60fc853f1aa5035e338865d01ad2046032827a901b) (ReplayFast.packedGroup 6 0x4b1c13e4863862e218a433c867063e224284ec20b145142561108d8ea0f30884715506f9a964fea817c317243d409618d91b290c70c6c431500f8e9a3a843a78727221a0d8c5bd90099b76424a7fac1f903ee25da7f8d11d04ed3f2618d831712313ea6a0b8ac69ec32cac1d18b409d7f25a45144eb5a4a2289a757ca21063e253a333d0951211180e04c86668bef17dc30149fd810e27f2021c3d500852c2e04b8b0a94db025c536482d811e20b274ac553274d173e2a985ce817f10a405f4e5585323afa726c021286d32be0278cae8a3f17f428f46ff83221bfa64cc5511931385e20c8e9482f30b6c0bc4d6b812a54ba007c18b001d010e0c5804296170f4c7f84a6d831653924c8c60714d922de187888e91670c744c8487b86320c3c43d486591660c6c18788649167219c18a88b2916b22d422b8465116d22d645a845f161534de1958e529a4f0e1c29b4d1188ae2d2254ac9a71fe903e60e38aac803b2a5400e85391a2243441b883dd0a9a0cf422b80f89a2300742a6934e933b26744bd83131411267618e899c999740bc99d932e90ff183443f4ca38a962c8a3b5cefd0ed617941c785329317262c55e4bd994b60c5c5aa4bcda53e292a5e0d2ed16e92ee61b6946b1472443c5344a95803a183484383170a9a2a525dbcbaf259228b25d7c30f22792eb65b7831714e92eae8568afd0622289a5d3cb5508ae2d12566c5cf27464e9a556cee71347425c0bd499b829e51b24b8d20f0d790b4613982d0927f0ed480e48e78a9a239a48bc41909564bf2470c8e1175e119447748ab959a118423388aa921f27dc23089f09207118492948e78a8a25c2450ca6108be228a43ac60d210d03e607c8b5a90e729ec436c46114a1172e18d893e8b43160c5fd4453a5020c7c97243ffa9520c121eec38528fe136c9d285ce84a7297c79741e9827a02e409d41538a8e49820a3d0092606255207cc31714c100760a381e906e200744878bc106e2189c0a9905b06c6377c6dd8245268a259418580f921cd07a60a3836d028e0dc45db801d121e051c31381e9058a054c034890304a60804136802305b22594873425380d2104413d8245077507a600e890f028e14e40f48875216a09f20f4c3ff04a5054e2a58bd8803b243c0a383710c1a0bbc00e85a102a643d419a85ca82a700740a3890f06e207a42e4820102a63bb4107c1a31e71054e439820104e24e3200ec1e9028e054c487820f0c1a0bbc1b8801d21ea0cd422941e9828e054c487820f0c1a0bbc1b881e921ea0cd41ee85a10b97172443643dd921e083c0a3815303d20cd430682ef06e243d46e783dd043e37ca1eec90f041e051c0a9860d05de0dc4a54881107b907a600e85c90b95007629c85d3058621a40f485310d8e0e0c00e41e983d252a499c8f2e90db38ac48b940a88a714e42e992f71d4637cc112838f18c1054e0a98253828e0dc45db415390da17240a3836d041e14e4487814710da0b0c43482c50c4e1834177837107ba1b1c298845312ca518496d826f048a3f2481288e312c2054c1dd8c8d201a094c794852490db243c0a3837110da0db443acedd204a21cc011824500d24f94714486d921e083c29c85d3028e09f413b82450a72409447182db09da0eec83748698bda179c8a88f26841f243c0a3853906e217442e38869122e52a4107927890d30e2c29845cb84ee09145f343ff921e051c2e8840307ee0dc4846824504023dfc13e43bba01e10aa129c8e71a22398c434886d074621d20a3c14706de094c5e0890f0776051c1fb836103d64fea129c1470776243c1fb836106de4fec03283bd03d60cd487a816104b216bc30682ef1c9e332c313808d00ba192c37183ef07a6392c1c28baa83d736ec3c188a11335051e48783bb03d6051c1ff8e9b004250dc31385cb0586094a2e5c90f0a72189c30683bb1d360bbc2e985ad010212dc5dc8bad01ba03f4225838f02710ffe7d481478c1a243c29c81eb07760ffc74d947f25c60084a1b83b5028e0b0c36382111eb2173ca0886270b31051e971890f1d3614e4a3f860d0776189c2e985a11e5e173c25985cb066a2ab402f80830b32051c07d81ac8b97008470493e50b9507a6a548f2f03d2259248bd4a91e5e22260ef827687ff189c4d1401d92ca0524137801d191a05f21eec5390ba6243c36382c30a0209642d794a91e5e07a401181d912ca0ed487a83351c9e393472a8e1707ae0f72129c60d177244545d641eb921e07ac1dd8e9b004250dc1ff860d05de094c5dc8bad222a107407e80812221172e0108961029a0b6c74c830b033a09c40be42538a7251fc74d840307fe136c971838b0732353444485ef0c12145448b85cb04a6503a48bc4b30a7214c478789610eea11846518ba71ca124569c6927883d70ffc48b85d10806243c5e685a101060ffc29c81eb122a2eac30483851a4e139c9c44d27a9a249e248ac53908a642720f5c403121e2f342d0808307fe14e413b94a91756245407f81ea88a70e1488f8452979b0ffc29c8bab070a44b24e1d2c1145125a618890788eeb25a423089c28777243c29c877500f601e420182c50ba60cec5e6806304fa09e41e781e129a20d8474483ba979b1dd403d890f080614e416285d30b5a189c30682ef134651fc79785cf0b320124a0749a38a722eac30483851345055e0ab8bcd091a)))) (q (q (ReplayFast.packedGroup 6 0x154c566447588ea24242e5888708ea21842fc801d26364d3c4ce860e92e313642c7938688eb17e423a801d0c1e1d34750886112e20c5c91a93b5126525c6351888708ea218451985f9003a183c3a68ea1062e2ab49ed899f0bf20074307874d1d421d3c3938a73252e4ed41ee897094e72a6c53983a322460f745484aad960e4ed45db4a33803a11d4430895b862e256a4cfca43276a28fa4adc5f90c1e1d34750874f0e263c244ad93b5150925fe2fc902e92b717e4307874f0e263c244bf48618c4e221a23ac4750d46221c00e895b1d6a0f7431385f90c1e1d54391886088eb221c35185cb003a11d44cf499d8e9a3a843aa86351339232e80e84ab083228cc96d928c88eb17e431383dd0c1e1d3c3a688cb0e4e3a8450e8b3d16722cd4519912327060b54597847522fd232e313874f0eaa1d3439386351d4228cc4658aad15e626762c1899d27052bce5168b6917722e1a556cb6d172a4eb45c54a33a7b640745db93c11d7d267e44385cb003a17e43138eab17062dfc30785830eaa48c431a899d89264822443ca33121228cc35185cb04aa3bfc4ce8461110e0c3c4cf4a3394660074556831b062e2f44230921d27aa0dc44944aad9466233c230921d12b60dc475a4a338bf2172c3518eff003a2bcc307874f0e4e1bd43068317061e28cc66f8aad07ba2f1426c8cf708c2283c533840d07464e643a2930f0ad933de52383a325e62952519ca3308c228da66fc5f90c1e1d3c3898cdf08c23c245d64cdf8bf23aac5e64af38b961a8c77f860d0bf2007466f860f155a0f743a688cb08c228945798b7091971d3c3938eff1ec2232c5a34cdf8bf22f667558cde9773136420692de974f4f942e6908c95e7136496f840d16c12ab67268e9b0c5125361888af292774acc51149038d8e53c404148cba5e62d3a351c93b11961a8c1b889030bf20074307874d1d422ab422b8627129a2982481c3711205292e049804691971a8c00e88cb062e4f5452d845714952ab6481862714a225369da8f9c9207240c522845b1491232e35185cb11962534896495b803a4f524a6c60d01f1232e46585f9003a183c3a786f51d560c5c5ec8bb9175903e607180f8927f038c4458ca492770c5c35148cb862e0c6c5e8845b12451a8e351893b243a115c757486191960c7c4308a2c92770dc43518cf69273135c78c48cb92b6242c4ab48a9863e2532445c2d9048a0c2c4b286ba910b12140d284ba90c3242c51446a390c2172c2fc801d0c1e1d3c3a686a30e4e3a844458885038e183455680cd08ae288418892a315ee07cc777836516be40245ab48858bf2183c3aa87230c1a0dc40e38aad01ba22149c8488b90c2172c00e85f90c1e1d3c38986f5111617e4307874f0e263c245d3488b838e3bf40719067081206040bd813f1e122d8c754847b1666124c1e6916890c321841d44887a00a26c2442ce9b1d2e2d2c2a9890b168d21862fc85cb003a218493d4867882650d2430d46b0e261bd4784836d06e22ccc5b78b55221e2d8a2e5c5cb1196172c232927510c2172c35e83170b9630041b88b85103e2df2430c45f0b9633745ac45cb8b96218445445cb90c2119443385cb156a0c6c49c45cb86e2219c233845f10c20074442888718024dec75585ca910f117c18d893a910b2adc55d8abd06da30041b18ab31f5224fc4068ab890cf119422f8861003a219c442886128e122161b8801d10c2117c232886710f70c5c4c594e11405219e55b8ab5221a4dec1b88eab15792186433913510f6218489e487ba26a219c2fc801d227a183c3a68ea1223a21ec18c888b252e15fc2c78e95110d21ee4339135227a0c64442826110f5447688e886710fd44f689a886710f944d6232911d10ce4e42430c31b06322182899c317063225f288ec371223944c618e8a20a23b219c00e85f90c1e1d3c3898f091df5231e510831d1359219e88e88c710cd44764638465243a231c88e8371225b17e400e902f8c1e1d3c3898f09205d44761b888c719ef0074629c5f91d563ad25e8c31b244d233e67b8952918f17e400e88c70c1e1d3475088cf17a2447447988a7065647c494b9075092615fc2c788a3113e18242ab8c52a23b0c5c463500f912a118444d4bd18bf20c5c54a8b4386e2227254ac01d1d55233e00e88c7119e2a5423285f90c1e1d34750831714aa0cac83a862714a12a562338465062e2922467c37108be17e400e88c70c1e1d3c38988cf1686189c54a8c01062e3c245449259221228425a1c01d118e117c2fc860f0e9a3a843a787270e262a546008363062e3c246dd8a8921262a0254ac5f9003a0c5c7558a5a919f119c2fc860f0e9e1c4c18b8f0914e9231e54a91cf152a224416a85f9003a18345a188bf137e118446293db1186233c2068f5322fe1d3c464874509ae0f744634b43952a17e400e83711d56231a54ac465168650a41b88b430bf200745e886270c1e3aac3a68ea1152a2dfa5e8cb4308ce4ae25a1c46708ca17e400e860d201e287c4df8b430c1e1d543919241168a0f743138bd112162d2a807c45f06e217e400e860f1d562d548078b82919733744655115848a38a2454c8a9062e2232459d377116627b2888d24f13d9219e4318866a1f30c6418b887890fb21f418e8890a1eb0ad44e950e7856e26b2868d089216b00ec3d6881087bb154c1ee50ad84f6) (ReplayFast.packedGroup 6 0x38120a9c69902a6488407c90550d3214f4229469992be03e44a88699244145de12491ad0d2a34446dd8e8b1c511a66499890924c20924688917d0d320c8c8bb517d921215fc2c2853508a545ce18f8317126d44f64f6831b12312546484862722e644f418b89090c4e45cc4af913d244248a407c9179064624cc3af849712a145e61248d1122ef36ec822513da40e183c3a68ea1244224cc07c917702ba03e4511913d13d945de07c815d144945ce07c895f1212200c9105171849224128b6c24f1c5145ae2bf8534a21f45cc887912490070ebc14e87ff0bd2200a8b2c2490a6a168c482495f92be0c5c4af80f902bb0c6c0ae495f8a96257c18f91651461257e4af854b22cb437c0f98f5329221d3a8aec20b150111e624d8478a29f1614608514d81020a7c64f452b8a560e7a4b5c96b063e29d2285ca7f08c22952200d26f0862142a07fc0ff0801304629f8c1083e313ac0f84eab8aae3aaa2fbc42d0bed34462748d1092270cd44894f83812e3e0a5d9c39b17653a2e04f8e8aa28b0ecc14e514183f25242569c5f915a544f6a459173064615fca4a51378a9615344ef513583f22622897c1f703f246ea200c4b1089502be2008049015d44b616794432399219e0e3886680b7023402d511d861e2872887c57f2939219e4338180a20b0ea418c89c093370e6c27f48b5835246fa34dc3710d3603e23a9c3651c111a6e34d860d0ea618a234dc6271336443c88e86270d362edc45a87650ea23bbc9bd9104a247093c6ef47efa57a1fba88ed10f12ea1a6e0a88b191b16006c34d8e98a223379c10d8e14933713747778bc491cb183431448b5a21e183407c82ef11ca411c8f38eef1a920e6c4cd92bd116a133462b413d873604f40f480eaa21f0dbc86f469f84921a7a86fc0f91212543c910502f8c1238fa5f9c46117e5239612384c691c31b4436385d291bf0a6416748b58c1a22d446f88e1137e44dc4724dcfa8f2373a804c59d19525364a548ee10a614016123869e9fd73b641cf49e7a38628f409a49bb93ce2e4c4f389ba9f7b3ef48834fa996762e3c1d18b6a86b73b5c1ad4f9d8aae174a5e1cbc30a922f227a6c467289122e623288b893770adc4dd4b6da95253d258dc20b163517c62f585f0963f08545b689ca960b2c7c9cd495d9e9a257418a8b049e9b0c6c18789469e8315e42bd84e90765327e32a857895533d3419c848a8b2f149c2cb8024864b0c945548c9e9d5716744b7c4e3273d06c60d88eab036e25ba755c8cd03622572700c38108953426a2a9073034e0c1a618c57f225d3096618811f022a3092618cc31022e3422482c30512ca0cea470c8e112092696755887686270c4c4d2415582aa122a62bcc5724952c7e3e5806b00f2057a189c31306322c1258cc151083e0ec42474ae3833a5262552c5050a063802192cb1f16f20c9457146a18d422c62358c5ff0c3a1ac43b246a18d420cbc5528af69e3f2f242c18bca9d7f0d5c6164eb5aa1a09da589cb1324220c9c1958aa2836306cc0d88b769d5723fc0da88cc9d1f195453948c9a16623226dbc5e70bda06ac7a04d11875a15f267bc4c51b6d2fce23289008b4316042d04be58972122a5dacbf3120d1a765da869d17ca12545f04cdfa6f6183a1acc359089d31c62c192cc98a70eb47f5462d881a18b2626cd391c9e0b8c6fc4387870e35325ecd2551d1e00925e2d15718592ee6271933497173774702821d18e12db6a54851b0ef92bfe2c18c4c95e7045c68e4acd959a14142838e5e959b37d42818dfe956f16ac2bc4aad88a229ce29385789467022478f42639b7a33041318de893e7394469d82e31bf527be01080e6933f09b49aa400d8052009c006499d811e06fa490c5e90bca24824c5c4391cbd243e14d85a69197397c6ff85071ce1219e035906928861342351c41310ce11d61a8848e81f311d407c93dc8b97160c2c78ae881f311d44598475121e172c1b785cb01f20f7423a899d0d4603e400e937b0c1e1d3c39388cb13160c5c4ff89ef13f64eb44fa498b93164d6a465d01d27b6232c1d08bb7062e4de24cec6270d45262e55983a3157103e607c847513160c5c4f9845713e1262e55a8457156d172e00e84750b9525fe563887b862e280a2e5c98b10f6538456340f98b9611d4351890f0c1a3bfc07c490f9f924442351c4750d463f24351847512fe0c5c487497f8d46172c77f847512b70c5c4f9845b13ed1a8e23a85cb13da493c55d8461156a3bfc22d8ab688eb1a8c23a93c6919f1c4c37284f1084f176c21346a38d4611d490646a38d4611d466e46a388ea233c4ad85cb17221a8c5c685f9003a25fc30787550e9a18d475083dd170a4d2c86f926e92ff11d42e5895b1dfe2d245be84750bf2007435e860f10bf1d3c42bc71310ae217a467c4750b96233c4adc47516b2116c5b985cb0c1a03e468846a38c4e11d42e586a3119f3bfc9588b488d4711d45ac862708ea116c5b9447588ea0dbc35188cf003a256a351c47506de00742e586a3119e25fc2fc83171d56189c77f8afe919f11d41b7801d18a6233c2e5801d133e17e43078eab16fe26745c1499f8b961a8c00e85f9133e3aac2308b6e933f3bfc9968b44919f233c1b7847492a30c7c4a848cf8c4e28cc00e85cb0d46267c4678461243928ce1b68474933f17e477f862717b1221e3898f0890c3)) (q (ReplayFast.packedGroup 6 0x4f9446f432185762f4a178cf0516fe0adc4d942c5856a27620d6c35107660d440aa81ad0ba6258c1da84ff0b3a45fc1b888b106a205540d685d30fba258c27f8e29076a167c2ce86230c4e0bc41628403064206b431182ef11790b1626381c5058a05f46a5806b290e23dc64a91bd20ed100e879908d1d360bbc02481e885e30bc43ed84030c1622f67158df30446394a45cc3710b3122c60aa81ad0ba60d444b18627236e1f7471488b1257a4882458c4ff12ea22ae0fd80248397072c4a3400d801a011a0d6c1ad090e189c8db8351115641447448908915722ac86783510b9233b2455c351208e0ed20d6c8ab035a13fa455c4dd11b91f6e45888ab15a2118c570460b865e22e458888bc88072fcc5da41ad8b920d441da84dd0af2362c86741558c4e1b2c1c5915718b2055497d86cb22ae0d440aa81ad212e411c26e8d8b05ba1f6c55842dd83c60b720d6c6cb02aa188c62c915708060dc41cc9047035a3e8c2cc82ef027106b61a884dd1c3e009474e80eb01d2078424381ad193d055620186cb208e455c62c85e502aa182c3edc1e1120d182e1c591a90bca455c6a5848b0182112c305415583be34546a58ca902aa1f6a483c5c70ef9182e311860a917b241c19788bc9bdb17bc76b80c71a95316662c904709ba100c8418655193e44a47b74321931e0c843b04c59a2ae12140cf85c72165312ea118c4b045a08946f64c4b98b2088c62550b38102411c1a884dd0af2362c866827102fa4882804c03700a60f6479b4ff59bb60bac7014f8981720d5474e4f559fea289c0fa89b2960b113c22584191d7125b6085896d216606cc5b848b59eaa041a2cbc2c9138a348c13d45158a2a14e400e8ca90b2e35fc0f38be68b2f145400e859d0c4e32a42f285e70c1222d40708b05080a165c1238974960b145400e853903e2402245ac5e50855145628a80f8915b419c2158417160914562ab859d29b232a4306836d1aa6007c0f681e7049e3e246bf8531066a189c2f285151dc23bf4233845b116a0bc4a7988aca3cb155c804500fa01e0d1419f8daca01f365c1a08e3c905741642f5829c80c30ebc807882b02ae17a426480608daf135c75485670dee1be438a86d709e216c498051cd8a9230ea688cf31049234447148dbb054e45c28e4c0e3038e06028e2c53f09aa143a458c8ab1161470621e84451dad46f6a4291bb888210ec76b50a78116302a695c2ff214d31a633086c308720f7c634919c8847108c76b4cff99fe34bc2188d2a9a8344fc92385aa938b02048dd490192020aec15b89aa9203271415a8b4a915f2404457832b118900f66a0803c90d721ac47451bb80f20b3a87ac24304f5439e87a90e716b5096e12d898ea37351bc18351b5a2920eca87ac2bb21e90f8e1f183e11cb546ce6fa83df1bf5338e01a8ce29e0b0ad47824d999b3236cc6dc85b51b2d338e0ee82890f4532ee13d87ad04f932c665d8d5d197632c467151b1a8fe0092879d0f32119462e1b68d2508263c3676b8f0c964f17ec593503386d640ca8c1c4dd156d45fe0ef857097ff16145ff43f586da51ac1fa513786da1f2a89ac1f91309262615d82b5131144160fb9134a0f707dc0fc8878916b515c45a8e0691eb23d43ce4f3f86ce377a5c4cf3f0f392a3e5c48317151d4016a3d8b4c9f3b2e4c18b8a989e1b43dc75a4e0788262f92623cfd30a5d2f8e7e985789773496435e4951828a29ca472c2470fdd17562ea907a90ff09149c647cb81c651ac77e83630bd2105c47187cb2009219e04085ac88031c7c3b18400895f238c1dd43f581c63bfc43342c5829e03749cd41f182a607c41fa84ef058a17448c142c58c1a0bbc0f883f502a603e427791830b923fbc2e686c7188e0b14032906f040250447948c3c83e30fd41fb83f50c4e07c40a980f907ea25d41b0905527ca0b1c257859d1f3912be0a980f920aa13bc102860d05de4f9439e8f29058e213a0f8c15301f20fd44ba84af09de08141b681f1220912be2718ca90b3a465442981c483e30d8470390551b761cf40f843f581f2054c27788e507ea019425784cf211205f405d85271e1a460a257d0b527f60ebc2578edd0402149c1238fef03c621fc8909459225a2ee4228487f80ca2f8c61c9459231512be9fd83af00ca071c8b48edd040205f47f781e3034a057c8f7904487eb0db447283f502a6239425781c9038646cc07c887f22fe138c7e98950a233421c18e9136895f2394268815301f246cc1b0887f236212bc271860900c20f2c88c51b391ca0fd41b0815301f223948b481c709de08144ba919120aa36eca30802506760a8c0f8517f81f223940a981c306c245fa8d8c8e510fe12bc07c815322ff25d46dd917f029a41ca88cd119030101861e785770afa018478351ab829a0c2a8bfc52722fe3f5c82a43ad875a009285ac065216a204401d908902fa090c123926901760b3c8a383ce938725a44e1519ba4b611849c85195a32245fa5f9cbf3271d45b6271916ca32305348c7c0dd02f53afe1c18ebea317448401d82470401460e890803b03c208028bfd1b50af2093c012516d9fa645b2807c3af27cd2926807846508ce29228b6c57910a6020a7a6c3af105605440ab8fb68f9745143e58271161b51142be48b99e9a22e45865055a2da382273bd45502020b6c183495196da53da34cce770a12) (q (ReplayFast.packedGroup 6 0xf54042818b02323e0c79b80c5189202946f585b702db0e6c6fe4119808602846fc83d5023231240528deb050a0a046f98de902da1b7c36e8f350d9e191412b8df706960efc3e283db074a10e46af84731a3a0c045414257810a01ec2b9823f231a36f40f0904105f60964180923500b908fe1de83510fb905b60508df9010a0fb41f88ef3077a0efc2d78dfd0a2e37da08cc043014237e41ea8085004e031432386df07da0ef41df8df706a21f746f4826502da015a062c0270c7a555a021c037014237e41ea80851bfe08fc6f580a9014a361462480431bee0d2c1df83ed018a1b7c36e84ed0d9e1642021cdff047e37ac0528c490152361401b80a11bf201e412b85890eba1b7c36d863d09da1bf454b85950086042c0898119085a47ca2c4c23f1bd602a46c2818b014a31240508df907aa02142c4858d09da1b7c38083ed094a0ef428cc47322ad13b603c8f350c7a343c6508a97085a3474085811923e5095e62480271b0a01340508df9001e18e4aab423f809a00dc0508df907aa021403c82870b6a180c7c186df0db6361431e870f1ed6028c0ca8d5f1892347454b80c1047d00460378df51bf600446fd8df7069602746c2818b013e37ac01b80a11bf20f5404284ed1bd2095c60544ed813e026c03d884f04e241040ff84fd27c1004604e8d850316027c6f58037014237e41ea8085002218e4320863d0d861b8c60584ed07da180c6f48349077a1f746ff4011813a36140c5809f1bd600dc0508df907aa021400883ed07e23bcc30183bd0b5e37f46ff85171bd2302c28c8f3509d9145e3ee91d30a2e452228cc09d1b0a026cab48c4889db02846fc809f1bd6180c6ff83d5010a0fc42d7809b18921cfc280913e802302746c2809b189200dc0508df907aa021436f86db1e6a13b400786571ed6004408581131abe0de4216945689db027c6f5809b189202846fc8287050237fc6f4857307960ed4011834905f61cfc28086d080df37ec90492291bee0d5c0378cc1013e37ac14382811bfe37a41e587dc80df37ec0508df907aa01bc323864b0c7a1b8c28c8deb01520294919406f9bf648249148df706ae01bc62480a5014637ac6c28287050237fc6f487dd0ae60ef476f918d232e36f467594dd03c20092037d2291bee13b46f580a900dd13b61ab8287050237fc6f487dd077a0aac39a406fa45237dc03780a11bf20f540428d85245a18e431f86410dfa19fc37183ed07e20ef4770847309461294216858d290a37fc27684870f5e48d60b28d5ea45b48b46c25229814237e41ea92230dbe18f49148deb013e02a40528cc124673614624922d804e555a914c38d191e4852913c38d281d488e0508df9010a0fb41df8cc1013e488c6f55209814237e46fd83d50b8e330404d809f013a37ac9118c491b0a02846fc8085023e195e01886df0db618f40078003008d14660508df9010a0fc43018ef30b5e37fc6fe8519227d171e0508df91bf60f54042804d0b8e347401981950e1e195c36d870707da0ef41df8df71dc211cc21984a28b8f01ec2e38d850146550490452239de6487e1c68dfca413482462450cd9892009c0188deb009a02846fc83d5010a01ec1df805b07da096412f86db109e37a47b58209219a357c1808df28b8f01340508df91bf6171c216921f001e00c462480491169487e0428639071e312401395548b8f37ec0c5804d014237e41ea8085243e1c3c98b86db08e60fb41de83bf0b8d487e0189215871e3122907cceb240f469c6fb45c79dc237da050c0850142029c6608c49004e481c2e38046a40707fc6f445c7a40637fc0558d850b8e062c0c48dfb23de37ca2e3d2031bfe029c0508cc1015636140568deb010a171c9079214a34f05840b28d5f0176469a90ac63b0c8a18f462480310d963ac42b98de9181627f48d98165090a357a908cf69231a096412f8dbd05430a846f4520f814e02b41c8940e8b8f37dc2e3920f1be9171e31c86c3240637fc0538c4900620284660804d015636140568deb07b252cc6b585011be6171c7eb520f814e312405692099bd60e346475207814e3124055811f1b09480e0568deb050e029c624803101423304013804d01563614042838b1bea0f84aab86390d861c3c0c58185030e37ec6af8d1d109e0304901842d088a10f41bc83491d39480e05380ab00f247528f9c10319d547a66c28c49022604647e58ceaa37b272c9d1515f8db619e404884c5037e0aec8fe50f380ca545c1f28c3a99db05441248ceca167249ca0c8024a1073d3412a4fffa41614ba472c8e504ed3f0e0d484b892db08141648dcc921f1a0c4878c1c919325b4464436986d222aa744c4cf20dd3456a2c908c99db35548f44c9f86de500262ccedd0b92216a127c245049e0982629c24104f1309689f845121190fe61fc906e956f411412485eb156d1ba61fc93fa884f13dc374842697e717f42c19346931739bc4c58d3e97b31124225841d1f852ed630085fb15e12c4624283b295c322744538c211145096e19a825b1849116622c845511352ac60288ffe8b2316441d349d988e612ca4b1cf6f246d0e1e1c38bd8928f06ac67d49078c0a4d4246fc4dd049220146298e291b7645947eb48dd881e126c80b48bd9fc20eca148c4dd23ce092434f82912a1d22c62ff82e522be3c0a3edcfe12289182e00e93ba8807) (ReplayFast.packedGroup 6 0x37ec0508df9000e330402d8a6d068637ac05287af1891016e0018dfb031602846fc84c3009a0f5404286790d021bf437184a50eba0fb430c85af077e37fc84f8df70ae60a3c2e3870f006e37d2003c0a11bf2000c6fd83d50022021403c809b013e02746248deb1b0a00c42618007005e37cc1a1828514da19e410484d10ff900be061818b1a0610b408084a302161c1c34081ba800f02846fc80031bf602746c284c30136021468e8113104e19f433c863d18d202bc1c68df4800701bc624809b198202946f580110006040c6c280bd014237e40428079098a00bc0b08165047e357c6fb8071186e0f4402d82f90606000400391a51bd100be132806f1892026c66080110006040c6c280bd014237e47ef86810dc609ac017834f06a237d46fb83bf161509ae0508df904ca040c6c28011000602f47ef867b0c8a13140378c49013633040528deb010a408c02c826b05430efc1a88df6817b06240c38df31a063472017c09b198200442f385ed005e00b46de8ceb017a29e2132c1031b0a000c00885eb0bce01e408581150f2e3472037c1031b0a02846fc8079008209941508d1d030e131417d8df5071a02bc31f86410cfe1b8c7e083291bee01bc11fc16b047d0ca60508df907a2488a17dc43510590aae3d38d5e85430044001807901860422132c103000600442f585e700f2042c3cb81128207000c00885eb0bce01e40518c49020601ec6858deb00f2310c66080a3189200442f385ed014237e454b86390d1e09941de83bf1bee0d4458883b51abe158c135874b02ce33ac05e80251d3a07b46de909b1bd109ae008807b04b209a412f8dbd1bd2078c6dd825084cb2a5c31d8645004e00442f385ed010a01ec7b4918d00b2096412f80711b7a05846f48d5f03c63f4412881671b760dac7668cea8207042c3cb8af280e300442f585e70bda01ec12c825f04c9000e21680a11bf2000c03883d307a237d46fb838d088634741c78c4915e601ec0818d851a16503a132cd511bd1040e62480a11bf2131405786390c7e198433f8743142a3f040588cf11abd02be6248a9700df330404f940e80db1a146754003a7ca01ec0018d850146342c01540439bee37b4427402b989237ac0088c8f109e078c7c240039be600ac62480a51bd60d0c1428189000633040508df900f21314021810b023604546758fcb1a39010e0268a330ff202bc3b8402b8312000c660804d085a00440508df9010a00c401384c5023e006caab86390c7e1984387867f051e0ca45158fc121ba357c0b08d1d060640aa001c0a11bf2021404d809f013a31246f58d850686062400d800302d1006e262811f1f26555a008c0a11bf202140088043189201bc660809f013a37ac6c284c5023e006c081802b00da555c6f9863f06860624a5b410387ae0f4c1e88dff1bea37dc21d8441079644ea036c01b00de33040218c49013a361408f80a11bf2131404f8deb010a00acaab8f810c8216bc2da85b70dc637fc6fe83ed1fae0ef487585108057006c216806f198202746c28043189200440508df9005200ac6758dbd020637d44168d1d088a10f47c4401b808601bc660809d1b0a02846fc809f1bd601e40818df5003637fc143825d23aa347200dc0a11bf2040c6fa83d300de33040218c49013a361404f8deb002201b4aab8003191e05a46f982cd0c4e006a0b4c11f006206246b5915e80db02846fc81031bea0f4c0378cc10086312404e8d85023e131404f8deb0022021431f86410cfe1b8c77991fd1bfa16bc00d806d1be5006e03c94431fae53342888f8f0906006a081c04300de330404f922680df05a4008807b00de36146858deb008631240818f6904b209a412f8dbd1bd207fc27e8c8e84af0f446fb4103802201ec0378d851a16010c624807902162bcc08e8ceb020602e4222843d06aa3a744274169802201ec0378d851a1637ac0218c49014237e41de83bf1bee0d445888d5f04ae09ac0b4874a84af010c624810b15e604746988cea80df010c6248027002202846fc84c52aae047c31d863f0c82191433f86e31456357c12b83bd077e01ba12bc0a11bf2021403c919700b20fb467583d1240d08fe8d38cea8087010c0dec38f1be9010e04d8cc1009a028c6c280a51bd600440508df9010a010c1de83bf1bee0d4424091ed22ae2c442398d5f02ca06140de87b3028633ac05880b70fd63474222812323f506f61e98037098a19dc796866d0dc601d433c8c9b056606f2021c0a11bf20f4c0518d8501363304008807916161b7c36e8f350d9e19148cb8ceb008600241bc842d086a347409181028087026c66080a31b0a465c675808500f20164021816102ca11cc0c8c6bb1abd04666af806fa97e37da021c08500f2465c02c8c8b241d005e21687c4802302846fc8dfb097e02846fc8dfb00de37d40088cc10232361405180a9189237ac01380171bee4334155805a802f028c62480a91bd6010c0508df907aa021400b83ed0dba213c322873504b2097c1504017815237ac0518c49009a00dc0508df907aa021403c83bd047e37a41a8915705020ed42b180170d263cec34b863d0c9e452c54b81911a3a042ca298d5e802f097c1408351006e08ec84d81d9002e36f46a5842104ae429c0c881951abe030468e42579e6a0de4647842d0872407c8a18d1c8233013401b80a11bf2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x19fc31e866f0dc6555c002814308e61ccc25a8df5073e458458584fd085a0ef4641820508460b4493c401b9bf2004400084bf07aa006c0b081af1a3a012c6248093047e36143d782090cfa1a04218863d0dc637d454b94cf07da0e346608dbd077a0b44a07423f800e06bc68e8121817204840744209897e00443d7867d0d0219fc37686e322c211bc3ae8df50a9a487a0d7c01b02c237e41ea84bf002206542198209189206bc330824b01e636140028704841310cc077801b02c237e425f849300220e3c6fa844b047e23a40968d84803737e41ea84bf0926001c008801b1b0a3b1468e8433049606bc624838f025a112c47441af886600440d78209243e37d2125c433032a004433086fd1292128c6af84730d71082604983d5097e1b6c37583f10a9a11ba0d7c093032a3b6c63491d6803737e41ea84bf0926001c00880970316006c68e8033086606bc3bc88e91fda112c6af838d071e08244a441af9a3a10cc0d784bf002204ec1c7839b1bea37f463486eb08de1b6c2a6875c839f001c0088fed246a21ba00dc18b1bf2025c1ea84bf002200040258c490062092c3ae83ed0b5e0ef40348cc1009a009c54b801b0c72073c007424b8316025c00886df0dc2195c31e867f152e533c4ce8cc1055e36f47ab8dea847f025c2618c690cf2209a104cc490022199428e8f370c7e09fc54b8cc1281e07b67ac8c3c839f09fc15982cf1bd5064600883cd078e33040388df682473cac3e24113817605c407541038022458417d851d1b0a285435c8d5e818b43946af817123fd017621a80bd02463472003c0c5000e01746fc8425002200041b6842906c60e6c1c68c491bea03546608a8b00d2361477e84c5017a23a206ac011152e18fc320867f0dc6035421884351bf634748a18d85098a28ac5858d5f077e2c446fb40d580222a5c31f86ef0c721984038846b1bee131425f8d851bf6450c58880a11a390316003805d1bf21094008842d08220e346fa80c51dfa03841cd8c4922c21474377846b098a12fc6c28dfb033e05c46af8a1502023472062c05d000e0e346fa836d085a37e42128011000201a46608363073631248b080710a3a1bbc6fb846b098a12fc6c28dfb033e2c440e78d5f0242285468e400780ba37e421280110002001c07180c506da01a466080d50702329408186ef0c7e2a5c90a4103885a0044235846d097e437c8dd8dfa81ab37e400080e306da01a4660808d21fa10446fe8425002237d41cf83d306e204b40918d851a3a3e9c2628bf9296a16bc37680d4818b001c0718dfd00ba37e42128011000203146fa839f07a60db41b88069025a048c6608d851a3a02342628435296a2f3c376854901ab1b7c1f840c586e2001c071805d1bf200041b68069071e33046248011152e18fc3778425000203146fd84bf08e2257c4b540c59ffa315a003cdfd00ba37e4008800106da0dc400380c5071e035464a8103098a12fc6c28dfb033e0752081c8f911fe151c4af851511f903567678c94818b37f402e8df9002237d405e88d111d20fa4477862311e201b48d4801c817b10c421a8dfb21aa3472003c05d06da37e42128001000e4fb40008069198210b4008838f18922a5c31f86ef08d6131425f8d851d6e37ea003d0fd00ba0db41b88dfd1bf200440708be7000e0e7c9d080bd018a37dc1df8cc11516361426288f911f614f447f40c5a1fa37f40008ee125b642a470b824b1d1e2fe205ec8d311ae14f446a40af8b5e158c6fa80010106195413f8dff159a0f8496c405d872e37f41cc8c4906da0004203822d00b9028e5458cc0814328546af409b886a01c67cd8a9680df439468e406d91da23ac478405d8ba237aa02dced91b09010e14d8fae802300446c2810b00023ca46248af3023a01b2017c08d2a460162015c3d707aa37fc7108dfa8023042c000811f1e523122003c0011e51000e1df83ec800301e401580011982026c02180011982026c624809f1bd6000c6fd802b1b0a02846fc8085002237a40038271109d0046018818b09860f54028828119223e0c33f82bb037d001e0008cc101363124018809f1bd6000c6fd802b1b0a062c0508df909860f5400885eb0bce17b4042807b03da09446a882fd1abe37cc0278343297500060018dfb005636140c580a11bf2130c1ea8085009a00bc1f686dd0db61b84322867f000e29b40dd805902160004013800f18923b946f582ad00b9001e02d8ceb00563614003807902c205940c8405b814237e40018dfb0056361426183d5010a00b40b5802f04ce0162017c007014237e41de83bf22ae37da003c003002217b4239848b000e05840508df9000637ec1ea801100f2031c49a815b1be60c0c0cb8de9005e330404d809f013a31246f58d851922130c1a1867f133a010e08591e8805f00440038161126a37cc063807902b60c0c6f480031bf6065c0508df907aa02140178deb015202946c28c49006203149ec402f8022001c0b080c700f2056c1818de9126a37cc14780031bf6065c0508df9010a0aa412f802f1892028c6c284c300b60d0c0b581bf19d6042c3e9402f814237e400885eb0bce17b40208031004e03540214007800e3614015c0a3015200aa003c0a11bf2000c6fd83d50022021403c84c30316001c6f9802f1a3a01bc25187070d0204540dd406f800610cc6fd40078006) (ReplayFast.packedGroup 6 0x1b7c36d863d001237dca828cc1152e31240258f29025a34746c28435030e001200bc0331bea005c02e83d307ca010400184bd0022019c624809301ce00ac1f68cc11bee0ef454b83750c7e0e7c33f86ef09fa437c237842d086210d46fd8d1d1622450c036cd5f14563612033c0331bea0f4c00184bd002200040258f29025a34746c2843504ba061c04b8c9b0c4e09fc0028679230a0acc033405d87a60104000835113de37dc00486df0056312409683611b0a01a40d78b0a8057000c25e809301ce06bc1f640098082000c25e80111e6a18f43e2842d086210d402e8dfb1a3a31248a18a971b0a002466040179bea0f4c0208003097a000406a802106a20d9c6fb8069198202341df802b07da312436f806d1e6a005a06ac4251bea01040088001023201b462480d50dbe18f454b8cc106da01a206ac09307a6000c25e80e707da33041de80d480db10946fa83d307ca000c25e801100ba11ac1cd862506da0dc437586ed1bfa1b0c36f8ef30f8a0df46f58df70a022b34036955b22ae04b4a064119884a37d41e983e5000612f4008842d08d61bac37686c30dbe1f146fb812309560462091d2d509a104661d99159077a330404683ec80674854019805b871637e2019c05b1982009c019834f000612f40088a970c821b8c01583bd077e37dc77092db02323e042d781231bfe16c490f4123897a00041c68dfd1de6334c6f5411980020f541eb8dfb1bfe12ac2568fd3071100ae0088a970c821b8c31f867f0c7619140438041000612f41f683d507ae0f446fd8dff1bee47dc9088d5f1bd628ac0158d8480b701040088f7f1bf20e3c624809301ce1b7c31e94cf1b7a3d5c91340338082000c25e8001017202ec68e8d5f0066013c0c6805b198201a47bf80a31bf1039e0208f7f1bf200040348003097a024c08140a3879637dc1e8838f071a31246fe809302061b6c387827f03da1b6202dc0b91a3a02ec6af818d009e00cc0088001071e0e2c6248df9010e2a5c051863902ca19846c28949142a37ec216819f0a46020c6ff827f1ff1010602d8cc102ee36140ba8d5f030a058400180410716039c089c3991891039e25e8011011e06ec33e867f0c7a039ca678dbc81cf3deca958271099237ac6f491b31921010602d8cc102ee36140ba8d5f030a013c0b08003097a00446fc8097037619f4340863d0dc601046fa803707a63c8c0738c49299e040c1f882b11b7a0b446f540e79bf201046fa83d300b633040bb8d85000612f40088161012e00040734041a42a016c66081771b0a05d46af8185000612f400881611bf2025c0dd86810dc619f431e8041299e36f408182d1244d040e1de83cb04ae0fb202dc00302c212f402d8c49020636140898df900ff021c0088a97023218fc6fd867f00fd044e0898d5f0206361402d8c490006021c0b084bd0022000454b863b0c7e191433f81bb0f5e06246fd8df3125a250c090cde913fa37aa089c10300aa4aaa081c05b02c2000c0b88d5f02061a1468e41038022063408184cb1bf62524331866f298a11cc23b8eb11bed040e6248df901470634013801100362a5c1de83bf0c7237dc33685192989016e02d83991bf2000c051800102c212f4008838f1bea0f4c073c0c500963472062c187104e10d4002867881470234050c3991bf1006e54b80872015001e7fd813a8007000c003801107320e2c1cb8c491bea006c68e8435014637dc03887c519821b247bf851d02ea0282051cc491bea347421a81911bfa0004365835106ea101c0aa8623015e06744d0813b0b31006e0018397000e000405c801b0d960f1c1a88527080e0dd40aa914d2019006e0038003024236141c58df5073231240088df700360684062816102ea028c6608dfb00e210b425c40c580223dfc6608071085a425a00dcdf7000e000c09080b9071637d41cc8c490022006c7bf80e7198201c4216843118ae37ea00dc001000e000c0908d851abe06141c58df51bee0f641cc8c49011e00440b0801b014637ec0d4808304fe19342168c56814710c409187ae8037001c9e64003800e37e400184c51b0a048468e8df9000613146c2801b1bf600440628df5086a044c1cd8c4902064584239851d142a357c2428df71e9e01c41de80a2822734740628df9000613147f58d84818b37e400184c51b0a073c00d8dfb02d20312001cdf9000e000c0908d1d0226073e1e98df5071a0e3c015940e8227006c6fd8003022605a621687088227000c00380c51bea05a40c681131abd06be1df8cc0818b006c6fd819f1bf20044000838f1892024c041827f018905a66fc80111db6001431c8169149631220b4ced9000737e400880011b0a000c1c7839b009637d46fe8d1d086a0f4c12e818704fe001436d8c9b1de616bc033d1cb1bd50016361866106f2005407940039bf2361404b801b1bf600446248005001233040e78a97023204ec32081a90dc6469c6fb83d10005002604b80110002019c03483bd079637dc02983d107da1b7c36e863d0d9e555ca6780091b7a0e9c7ab8271223637ac60d81691be500166248df91b0a025c00d8dfb0022058408c8cc102ea357c0c28fdf0cfe18fca678dbd000a04eca744119812e00440138a970c7618fc322867f00b242dc51583bd0231001605c81611892006c6fd8df9000e00440ba8d5f030a3f7c33e867b0d02)) (q (ReplayFast.packedGroup 6 0x133c8ff402f805e121c0158cc10192010ca168f7e808700040158cc101063dfc017802b198203246fd83c9074205cc95e8d8503160d441da80411892023c00a40418ac609fca43802504b2090c0ec8fef1bd208ec9fa808a805f00ac8ac8cc08057000c675802b1b0a05ac020800b1bf600bc0648d5e805f00ac6c2800319d605ac00580b5030a01b433d8eb10cde01f2015c00319d600440228c49152e00bc6af816701aa00ac005402f808a0e840178dfb090a3ac402140458732010e0018ceb02de002a020c3a1005e000c675816b0732002a017cc49010e00566fb80151bf212fc62483d50022000c6758029008e190437183ed077a455c239801b989237e40018ceb002200a402386390cc21f8468e801b0c821b8c37e86c3097e0f547c0802f1bea0e7c2188539041a0df425184a1069a065c593402f802e487a00dc00319d6066c0d082ab1b090056249800319d631240148011000200541e38407008e18e436186610fc23474365838b072e37d48d98dfd086202bc1be8183034e2b343268df30ae60a3a00ac3c7072e503c61e838b05a237d4660805d0082357a006c00b0226002c0018ceb005a0044000801b152e1d2c1de86390c760964361866d1e36010c6f5800d1abe464c2128203008a000c67580b500020154867829505f2020c0c18140801b37ac12c800319d60044006802f1bfe01541c58df521320d2400a919906e901566ff877d0d9637dc02a838b1be901561a59098805f0004022400d9bd609640018ceb002207fc4cf81e109f640440018ceb016202cc6a58d1d0aee0684039400b805e002c006940e808709640b2400d801637ac0178c4900aa004427e874b04b2097c901400b805e01fc12c8c4900aa000c6758059016a357c0598d1d001602c40068df9011a00b4008800100362a5c1de83bf0c7a37dc1a88d4b162207846fd8de907aa039c6c280431caa37fc6f98197156100be0018ceb00b202cc68e80b51abe06846fc839b1bfa00bc2d885b71bfe556c6f5402f9bf201640018ceb016634741c78df507a63d2c6c2802d02420a840174055801a01540008dbd017a09641318269276e37aa05ecdf9011a000c675802d00ae191c79a81551bfa02f402c80b31a3a005400880011e960e3c6c28df5098a408c1e9837b0312062c5668df3183637ea0aac39b017b003405e807f989200443a54059801a000c675802d00220164624801b152e1d2c1de863b04b23c6c06c842500fe02f410184fd073d01fe0018ceb005a004403f805918922a5c31d8f1b01b210943a5825900360ef400692db017a080c27d81551bd6059612f8f6f1bd1055600082ca817b096402a8001109e4edc1314059871e37e403f800319d600b40088df500b20ef405e80d90cb2197c33686f102aa37ec21884bf08d505561a8800319d62c448ab83b51abe11cc3d991551b0a063c3a38df2817b37e4046800d00fe0d446fa83d300b20e6c05e8dfd02aa16c42db8dff1bd60a6c8e541559bf237d41e9808d000633ac016801107e21b7c7f186dc817b0ef40088001097a131425f84551b0a37ec748819f162209fc0ea8d5f024e01ba02ccdf91bea0f4c046800319d600b4008800100b200bc323864b1e6a197437180d907da2c2c25f84551b0a37ec1be8e91073637f42db8acd053637aa03fcdf9011a000c675802d002237dc1df80590c8e197406c8011000633ac0168df91bee0efc00d8c49011a016432586e307a20fb422a8e87037900362d78df9000633ac016800d1bee0efc1e8802e801b00342d78df9000633ac016801100fe37ec25f83d51f02485203fc00d1bf202f46c284c500fe485205ec00d069e48540018ceb005a004454b801b077a3b84588847301aa357a006c5af1bf202340018ceb005a01540088df507a600bc1de83bf1bee0d440908d85017a2c442409157076a357c215847302aa312406a800c82ab0d443a383750ab606b205ecdf91bea0f4c2d78011000237ec25f8f8107e2312436d8c69017a3472090c3d3000633ac016802f077e37dc1de808d0022131464d86e10cfe06ec515818b1abe2c446fd41198006416c00083cb00d60d441ba806922ae0ed470b8243098d039e0018ceb02d6130c03f40d5800633ac0b380b50c7218ec33686450286000c67581670002063c6f98d45191a048205ec1271e5101b60018ceb02c601b4089408b80220a6c1538deb00ce37ca036c00319d6061440e8df91d6211cc3d34067812a3e7a02ec4bd000201746c281991d7609fc03381971be60a7c0a2800300d9019e02680030002019c0458deb00e6348c036c3511d621b2c1e390670efa0dd2033c43107be00dc015931680bb01341ef8037000633ac0088001031602240b58f23037609fc33e80830cca068468e8439289501060018ceb097a059c019c00319d602d41ef84310dfe00ae2398eb0802f00041f88ef30b6237ac1608dfe8013000c67580110352067c0d28d1d1b0a357c0b18826800701040018011006637d40048df91efe330400b8df700563124038842d086202f46fd84cb18ad00ae00480a0802f00246fc8399189201047bf8cc1006637d40088a970c7218fc330867f0dde005c21280eb017202ec68e8d5f086a285200bc041000612f400894b508d6347421684310172450c6fd91f700d900260198df50082004400083d3002e) (q (ReplayFast.packedGroup 6 0x4e1c7843b0c0e322400891bb08860e041b784fb1a9207f42f78e3f1c3e031c09a848f076a004c0bf922080271adc7b884c6802310ec221838106e2188c3128009208e37041b7838f0bd6004400981d1002a3ae425b91d100d2165c04081a528c214a4856825b10c900562b7802502b24882009d0470c4a004c2b780252426279c0ac90ad0ca5004e75c84b723a201a404081a528c214a413d865280230e04708800d096e06940cf918f004900361c68c88801313846e0400580f60a6ca844001800200440018ceb002a37dc0048d85000a002c624802907160d3c1c68df90126011c31d8f1b001a0ef41df8cc100d61adc0b08a3d1abe02d406c842506ea005ca3f8dfb2166004a00bc005071637e400a8df7001a0efc66083bd0012361451e8d5f0016312404984770035004e0048d85001a0ef4002838b1bf200546fb83bf19821adc008800b1892000c67580290126011c31d8f1b02c228f46af80b501b21904371838d1bfa0f44000819f099a020c00b84b504fe1154037400d8022002c624800319d600a4002838b1bf2024c02386410dc600546fb83d1071a37f40048d8507da0fbc25f8dfb033e00aa005c38f000b00141cc8c49000633ac002800d001600546fb8df50012361400880710f8a330436686412856024480c8dea800b00246c28df9000a00640498012803300546fb800b1bea1f14366864100123614002800319d60044a1580139e963122006c00b000a37d40048d85002a37dc0018ceb002200346fc80131d92312401480932181004e0048d85000a066c00084bd1daa00346fc80151bee37d41ec8013189100360048d85000200140cd81cd0012361400580051bea00546fb8011024e3124038800c802700246c280151bee000c67580110052024c02386410dc60fb41de83bf0d6e3302005c42d1bea10c46fd800b00123614002819b002a52bc84b848f086237ec21684b2801700242668d84800b37d468e8435002a37dc6fa8d1d000a1f140018ceb016600546fb834b07b2004400086c50d921b3c28e83a7233a2854a7f8dfb1abe37cc60d90392235001668e800b1bf237d40028cc1022600546fb80110135001668e800b1bf200546fb8df507b200246c2800319d600447bf81731abe06340098deb073231240148091086a011c0028638802740647bf400b877a000c67580b3002a37dc6fa834b006e00246c28053002200041df8cc10d6e01ac51e81611abe063400580991bd609bc1398de91b7a10d476d81db0031002e0c6800319d602cc6fa80091b0a00546fb800b0cc619943379009028609fc23b8dfb033e310a005c18d000633ac6fa8011234100260098df5005a002c66080091bf2130c0c580151bee014c0018ceb00020e3c6248031005e028c0194013805a002c66080091bf2130c04b818b002a37dc0088001069610c410686c91e6a19fc36f80131fbd00ce0b08068805b00b4004818b000633ac2608113005f00a4aab8f431f8100b60018ceb02c205ac006cf7f1981002600a8df700120f641e8805b1be900260168dff001a37cc0c48dfb002a37dc029800319d600040218c490052023caab80330c7618fc142828f0c8a19fc6f58f07005e002466084c504de3dec6fc40438732000c6758dfb005a37fc000800d1be6011402a8043051e3c1c0d28d5f02c606a468e80111bf2131406281bc80ab00dc0de4045812e0282021cdfb005a37fc0068df3031200546fb8053000633ac00880010e1e19e402181631abe0694041829b1bd60d0c0df84c50141010e0c480151bee014c387867900223f7c050402f8312000c675801102d6002c818806704b231fc6f5402d801a37cc0c480151bee014c0018ceb052600bc660802d0112002c0898033806200ca017c00d1be60a4c0c480151bee014c0018ceb005e31240188029011e00ce7899556805f00346f98293071e37d401b80a1031200546fb80530022000404b84c529a63c8c371801382c2040c034400d805e044c047800319d600a46fd81ab000200bc67d8de92aae18ec3228013198205ac02b89fd04b2098c6f5800d05323de46fe40138c763c6c31c868f000633ac01481ab000233ec6f480151bee00447bd8f7f1836409c12c81611bfe446c13f828d047a004c761402f9bf600546fb800319d600440008df90016025c2628cc1183637fc0178c490052555c7c086390c8216d434786e31bd6040c03590d905a209646f48dbd03b60a32017cdf9000237ec60d8dff071e37d400a8df7069605b42d890991e6a1b7c64d400b800633ac0b5800a805700042db85b11bd640846ff4015802a0e3c0158cc1000254140228dfb1bea10c48d98015000633ac0178d5f016a00ac660816107960e646fc84bf0a321bfa00ac0451bf600bc6af802b19820e840008c49002a010c0488df91bd60f241c58df51efe058401985d12a0101160158cc1079600bc0158cc10006000408c806902f6067c26684b8808336ec185402f805633040178dfb090a4562017c02f1bf200ac66083a1000633ac00884bf0086015402281731b0a062c1a88097037619f433287e11a3a068406083cb0002020c02083b4808b00ac66083a1005e01146fc4055805e37e40158cc102c20e84022c0430796470a021cc4901260052017c02b19820e8400083c9019237ec01781612386312400a808f1b0a) (ReplayFast.packedGroup 6 0x412400886091fb900463118627100602f400b80af00c6055c05880f9151e1b1c13b8065017640a482481d305de08048ec800103c647048dd86d100220db41cd813d2426166c466831b10ed02f600b80af02ae018c12080828177123c2f694ed124d005e0588485075e188c05d85c905861b1c2e681ab28c212c4184886905de52a407c9485002e000205dc0bb075602c424280bd1dda352a05ec277048a009205dc0b10756121400f82db1cf2518474c40b190061e0c8f5848d091202bc313806323fe412c20c81570c46484c17794af026e1662057c157079e516c62983fc814705442c1875b27c608dc1d087f306150286127824107f1026e7e985348117082c4ff407f976e01ce039807f01161af426e934f053a237c8ab406f80de21ca048c36f0d35022e2b180f880e749845db807314f601bc52893db0a59022626e829d03f654441d8802480ff18345428875003628b44ff93e901f2183c54d874f0e9a0cac3898ea109e22edc124888280e721b4037d26100de29ec0398a611dfe119c451407380de116c53d406f80de0dc4542807327d6228493083f50f9601f2039c371150a01bc0398eff12bd01ce600807280fb2a5435e407386e22a3440f8a8480e314d400d406f86e607c4542406d817605d4072406b8c462292033c20b00010176195888c80b32294440888c80af03e42ce94d91952015c0f080591a9607f4334912904da174c1e38eb100b706b42108aa880b3015c1028669239d015e30682f711224b8c44e854b1bae41ec33488b680ab43e4448404ba0ca0c3c4478f4d10c501165778aeb0b022bb2021cc6b044238d2019d49718d500be2c082bb13b500b621e94ae80370b24102801b269e00bc15b802c805f006c9a78efb272600bc18b9225137900be102801b059225dc4c4802d85de371a00dd34f1eaa0aec9a79393003600b486185f9132900b69c9801b269e3bec01781f700660ae49a68585199626047aa8efb269e006c016939280673bec0fb9393269e00bc1f4897906da44ba017c3171ea900b615d802d218617cc15c402d87ca054c4b994d70e9a3a84016907b08ca25ec886845f12f900b68b4849323e20ae2015c1f712f9006e88c9392802f0044547401380120dbc34d93930012000ca3f84ff09b6084c1778c3c8007000c009838f002e04ac62f84fe802f004c00482f28027000c00984ff071e371472040138026000c8bd89cb0429004e00a800306de1a6c82380090b9e3ca4547807b0b4e0e3c00940158006002491b92e3071e17a42f18c5f1c8203f441282f31e5202947f3400b9f6634d2001c00b00060e3c6a4836f002a0bac2e7800903c2078c17780171dda083c1824017866a06b400b883701f10056005800305d6173c0048e411d2e352401181e107320e3c2bc85d3014a0b1c71480f905de005a005c4fb06ca000c17585cf00123524455801503c20e3c2bc82eb00150056175801500920dbc1b28003115601ac6a481e1071e173c004800b27c2455c07f801a802f2a3c594801680370bbc1c78fd705920e64714801b0896012c7dd818109a2056c4898b252226239c0e5400b859203e41778a8f1376002c71985071c5900662fa8bb4802b0024794800305ee0dc41b7838f1c82029c17585cf227e004c00a400385d6173c004838f06de0dc427d8003003200ac79482f5227e004a015c00905d6173c1b7837109f6000c00c838f01fa112c0158c2d0b4a0bbc009402ba2ae006e255862880330e3c1cc8021151e03e400a80fd089630b4588915728da18a200aca8f01f23f345e285c509561342009c00b0023309c4654003871e0dc41b78021003e0bac2e7800900063f1c7948fcd00f2189c17a93e5035a004c22580b9018231cc7858b2500221d8400b401385ea12dc7db814f02b202ec008801700322ca2008c9990ef633ca001c38f06e20dbc1cc802105d6173c004810b01fa01242258d050bce004c00a9489026204b406e8003182a01a4a8883350c4e004400c89991279006619a8017064a11845894017a9aa394a008c011151d00560d28b110caa415a009c0fd01f22a3c17782eb0016309c46585ad10ce3e9414d8627096e5144065908c802316bc17580b1085a002c0088505002a004c73591ef12c22ca472740159b4e47bc4b08b291b35004e04b84c508de1bac37686610dbe0fcc10583bd128203d403480f0802339a469e8da5098a061c4b380f2801343f430380090022005c68240118022272c6a4401186e243f400880131d2e3b1c1b7948720d5004e09880e880230024303837121fa188c312839f06de004c22593bf0022049407440118012188c31286070022004e1b7839f080e2c146a48e41087a3b5c27f401180120e7c2e786230c4a0dbc86285ab251249ac22584ff1d2e17b420c90691d62060482b92871dd600241cf836f20d2060432940098c0e0e0400880131f4641dc20c80c1002a00246a44015818222ac76b81fc802700441c286070c4618940098015089a107474b8666802b005421f80190bd60b7427f40198c0e43f42f78e41002f03f41764015a1fa0bb43118385002600443038015087e03f49a98d48802b181c312844d1fb23b4c20e84ff1d2e3bac7b782551d59004e26e836f178900461c086070c4a110c21d80111912004c25b91d1034a005474e8d8b01ba488200ac19f2a41)))) (q (q (ReplayFast.packedGroup 6 0x3a94871800706c63bfc1b682471fde093c8c5860918490946123824e800f001c1b18263222a3bfc91040df804a36eca7640079dfe0db412889a1000e096c12f800786c6104400386091f4e3b5c07e8024800f416c1b88eff000e0cd44458200800f037c003836306e23bfc1b684111a4a3a740f08607174e1582003d05b04a226841b88eff06da08040f080070092470c041829904f1001e12882571dfe0e7c3658265000e112a132c3710402037c12889a106c64704132425784a23bfc208905b200e344c1b1837108220d6c30382ee84a30d8c1b692db071e094412b836d25b60d8c131801f237609965278e9884c710441dd425786da3bfc12b825b04bf12bc1b68eff048a3ad212dcf111eca01a467d827484af0db41c792db06c609460ce81ab034e412c09a893f0669093e1d9857c849744144ef40cf819e33920d8c1b11349018e0318032847f21fc12a423b8bda3f12118c7990bee2f82062cc771c1a088472240c18182031460b82251979031611580c4841b52a48ed82768117022c5464209843247e4486420388323a7a0ffc1f905c21a9c3548717084d06fe0619254805706fc0158a5a837f07e40df41fb85aa1804356871d25be0ba4287840901de22ea0f6c20b05aa180426a81f90e821c4438d86ad0e3a1a3435582e505d214348e2822f04624a8c0c982930b0e0af40878cb883b7007c77a8e3e839f082c83f41cd864e2aba0e5d42116bd06fe0fa89cc837b151c54741bb856e0aec4db41afa30231920d6c4111751066618b8102832313742bc9183227e34520c7d2a5150d061e15d85be805f150c01741838e3a47120c0cb4b0a923d4c3a7874d0e261bd47508a1f249248743a08ced09a6176c8878b4082df104c670905102a205bc1a883b51aaa4e6a0b8ccbb030105be831908282db1894192416b8a3646f20b4cbb31ddd059e85e8fe080c301847a6416580fe2a62016c1a90059056e0d18d2a82af106c1ac415589d23afa0a1c4d51e31050626d947f070e40ba09ec2d924f104b695d8102824f2b745f5832b16e1049626e829d1a963444a88411389b2440a081c10314ea049435e805d14f629fc2c18a25057615242dd89f70e6e3a849da4103944a0494081805d14f61af453f8bd1022629dc92d82bb0c1629f42a880091d2e393409286bd020628dc53383a314fe017453d8a591a8e423c87d4125944a2f4495f8103146e049453a811314ee138c92d805d14f62894402829d0afe0e842a482bb0b76471c39c81f30daa4c9c34a4125944a496c8f3812082334ed494b916b0d79040e081805d14f615241b78a74820729fc512805d14f6496c08186bd17a20dbc8798a748207040c2bf805d14f6289492d8bd106de42d453a81f30576471a081c11314ee496c29a92be80bb496c0898a7700ba19a495f405b9952090c2ce8fef29b219a42a78d4900b6479202ec10314ea29fc311805d14f9040e0898a770aae496ca3f810310c22962081c3710aaa115c08141138226151453e85430c4629ea089c501144a29fc0898a7d251e1d3475089f7252e47c42bf849302320486187807c8233496c07c82491e62201453a85e902a607c48288f40822729fc512862314f6044c8c489f68227289453f862314f62e2453a87670c6a1614280925b0aba51fc1b28d490b762f4495f83450ea605346dd8fd7237236e2081c62314f903ce1618c528113022414840f193a23ffa073c54903f213e488582e081cb150c71940d585d21ab4388407d941e0c5c57d40598b0a15049a6405794e2015c531403f807e2a6202bc0e714810156a81804b80960154452404b80fa015c02580f11146035444983e900b22d0a06ac36d0095015e02580f11146015c312889b07d20db4449405780962d0c07888a3114e015c610889e80af156407888a30a92229c44b85fd0c0a1894a558ef10afe4f2435e84e30a5e52a42bc405580aa22741b8804b81aa227402a88a50c4a035444e804b112603c445188a711360fa4610889f00ae473a06ac0f11146224415d88a701aa229407293b881ab0024081404b8096035447988a481ab040c025c0f11146229c06a80f306de2274312889b1122012c44c84971902227c2ac82ed1d9d03ce06a80f11146002444e8549114e03c445186bd022621e487980f28227229c0788ee9114500262ae800881ab0ef4452805501aa2272081c625020503c631188a500aa227431380f08207225422c889681ff135429d879d0e26100203ec6251135016627785af15c2300444f40558c1a03e4453805500b2473a02ec5f300f90166452889100b2207c44f4059849219a4a7a88a30afe016202bc05d00ae228a02ec89d0a92224415d805d0d7a160c2dd8071910e1ce202ec89d0a92224415d85af00ba16fc2dd889b0afe1894038405d8e721cdc3898ea121f2092402e888309e101aea2c8f2080af155c02b806a81eb304483e903481e7218c44840f186e22922073d0fb0d7903962bf8585113e3a541b8889708ae225206ac36f1125032ea548f0f04ed03262c789711a324a5a062c21f1831030665f8cc3043a307a05ed4671ba902ee71a8dd9044e31aa058d07918c102be5668f948023189c00890831211018e10e8772802f0ae44f081f51511004600b81570176056405e86c704ee0da405e80170c4e02bc0ab80b10d8e09dc03280bb2052) (ReplayFast.packedGroup 6 0xaf209bc04f00a62144423881b026e40fc00386d3240220a2063c0c7029605d402f8065051e06643fe428f809e014414790591056092416d8ce714e6358c18489511836355c2618d64851f014c15588150bae205a0bac04f00a6212c405885d1086413c24b86fb0ed247c43e8414b818e052c03282af02ea202c15680c700ca33b472680df083e11d20bac065009e014c0288175041e0ac41478d771ac635cc138826f053e0ce455488e527dd0a3e1f4828e8563019415883e910360c9c3ec42b1809e014c0288d771ac609bc3c68d691afa16cc6b786151af50abe67390ed1eb9083e3eb83110f3d05d667687cf092605d43f68807041e204a0bac2c100a601440ba88170f8617fc195923a82eb40fc10786d3249a1f320a5c05300a21ff44258851024233b41598848818f188c063817502a204840a5814f055e054403282b0855f017c29385771e0e15f20bac62300ca014c026817502420ae436982af057b0f0c16542b985721fdc18787de85731bcc0278053209e4ada0bac0c70292053415084b702e90aae0278053009a0f0c10786d3289e2102150c527053905d60638623009e014c02881751092212c428883d0ad6160c39690bb0df620bc81d81e3800e15520bac065009e014c02682a102ea181c00381e310ba211c41483c3208640ea0f1c1e31082083c42141e380a6014424b8e2306060c0412283551c1104de0278053009a2174423883b0786410c7b340c78c4601948db80c705720a8409b83b9132205d60ba82c1102505d60f181751015078e029804d0786083c36986f3106505d602788430fa24c1c41a41378542054415540c7818e09c48db862319ce05cc0ba805f00ca0af495e814b090e1fbc1d8852714e6078c76b8fd3187e18443098389212e04dc9f642bd818e09c42638065058e4adc8db82d1009e0af440087e3107e20c4193930c85a32a0c7708607230e46d215ec271057a1ed430284e3161a37b215ec1f3057a0b2e14787ec858f0194128814d1a950b0618b87bc857b014c02684d52255048609087fc849f017c0a4814d049246b404d8aac818f0af48db862300ca0d440638277049e1fbc1d9424f80be01941278fef02963f4c22840c782e6091c1378575004a3a9c06385ef0c22181430982191fcd0af6311806505720a84155815126250ae602980510ffa21244258851056715ac3958767276a1f22158c2a105570aac157c80b055b0c3c3f342ab85561f9418788068557083c95b42a180a61fb440c881b102e175c40a8151051f0c3c3ec4281863e1e1a107c053009a014482983c2823309243ff882b041e15ea03ec41708261054128802480df01bc03e8119075109ae1888a1e8233046403e80f903e2054c135845b08be26c43e588c483030c44510411980de01f41d4807d00de054c07c81f104d626b43e588c108ce2d4a03ec06f12b6066403e806f03e2116c18b8a3480fb116c2fc807d023201bc13581810502274c2a383e921ce430a140c15301f209ac28a89cf13aa0a0429e832b13921d7a0c0c153023201bc0f880f90f960c5c9b6407d80de01f41878317141501f6187845b00f904662a5806f062e040c18b93750c1e1d347508461148a27c49a18a5480df03e41358181051e207c1508eab0556152c7a9874d062e3a84156806f12f6492408c89f0855b118408142ab862e142a150c28f0302066418b846114990a3e0c0815304d6001c886881f062e26120c0c15304d60604003910d103e26d20c0c18116f211845a7418181f209ac14785551356060414785f301f23aac5a384d51f62287a147c0f9103e0a3c2308b711d562dd2147c54708c23d4c3a7885702050a161878b0884eb0c3c5504041a2460102135c26b04ea0a1477f831d0206119c025428d862e2dd2142c259063a4dcc081428188262c646dd840484eb09648cd426b84b22422134c31b0f01099e128820084cb03e494a425f8bd6500a12dcfdd04ed00fe5f4820b15bd001e0038c01007d048e7b9827c807f096c1b8803f0246097c13380f9031d048e01f862720b6096c00382f506da1094091826504cf189c82d8363000e0db45f382471fde093c228946d00da09e2091c4bd085a03e460285a5151e11a437586ed0d861b7c09193131cca1f1472f838d07160e3c7388e6b18d614ec04983d107e1048e80e84ab0d964b6c091426586e2099212fc37104b6099201fc25b06e200fc12f814706e20d8c1b6841108562f9c070818f01f2099c854824e84bf00fc12d800706c6104412f826908562f9c07092951b76091406f890500da03ca134c25b007e097c93e4267848e3fbc74785c927e5097e1b6815301f22f9c1238fef0b3e09442e493f31c2d00fe12d836306e20db4208826508560384012825f062e0c3c081803f17562a1c6dd80f9268a094201fc16504ce4a545478a411b760fa49a28565049e00fa133c0f9103e09446768a1284bf096c1b88267252a2eac12f881f1451099e1b8825b04ca0d8c1b68ddf1b764d1412780f9171e2a3c7ce8b3b17022dac2c0853b1019099693e826382a6051a12fd2951756207c4b4425b800e1044303905b17520e346434257865636aa128c023049f13ac1284007800e0d8c77f836d20b6095c3118ea521c6091c7f7824f1d6a17042cf85c92316078c13c917105de470c7be84411099095e82d800706c6)) (q (ReplayFast.packedGroup 6 0xb6c210815928c22f92001c55b0006188c17781e91d35004e026855b28fe004c0a08214802701342ad801500250d368d78c72802b01341a6862305de156c00a940e869b156ca3f82c304da24142f685e7284a24142f585e71c7d01361a6804d0c46156c27f83651b763a6c0a6830b04e20904a3f87530c4e0ceca0888b8869b188c1b8834c809b17ac26d85e30bd21e0c2ad947f0c4e1b449ca8623091203e4603804c86c34254617435b841628021acc01128c61e0a1a8cec11d7646e21a6c62724090ce61b78e4d1d350ca6a888e9684d72d5c18b8a5c83db1d9c31a899683072a9434c40cf862e02861948b4b0142033c5a68b4f030615fc2c1858516922d1c26e877d2952031a0c1c0cf169a02840048b3f0aba2d3c312855509320ca45a58c930ece18d40c18b470c0a0dbc59583e90d0e16f4116924909b605a41b2917b1b7617bc490838b06fe31da0c1c3291696150c343836f1655033e05080f9143e0c4457a8339272102865a280a1169a03e45a780cf168e138c1948b4b0a8e2ad42fc860f0eaa18d40a981f1143e0c744d5831115ea33b412491451fc2129a067c3291696151c55a85f90c1e1d54391914e81432ad45a785ff168a0ca45a58549019e2d1c31285550ab2060c50f826b03f22bd49c8921d03da0e1488f8d4d2656506c8399165060a2d040a68b4901423d842eb41ed969e0ca45a585490aaa2cfc24c89a91692138c4028ced0b4607142bf84b300160f9477841838c4a155445f818308ba2cfa0c1c5591d9e2d3c31285550c0a2ad41c2818303da2bd419a82d7069a124c31988b101de081c62f939c869b2f641a4ce83068713046d641ed8c0a08ec6848c4508961064a3084b6830718141918b1304763424183830518be112c58281a51e0e498a067cb45156a0ca45a58a1f05aa14ec300820b03da07e427a8f3d019e1c4421b818286534f0c3138b4f0aaa0ca424984971682287c1888af50f9e22a2194c623169a2d3c1948b470a8a48c43af857f1bc20c8ca4a94288673479c90e4329943e0ca45a494290cd24bba194c5630c4603e45a642fba13a27b217bc62700350bce88e8a0685d3275418e8a6485bb183400d401d803a3c8a168c01d1ad5003e00e800e8597007498b4075803a01d2163c01d0c9d0b164f482b7057626f20ffc1f903fe17742ef871909ed08368ec820c858353d454742bd8c0e106c22742b988360e0493542af8b862e52156d39d070a37144e842aba55e29a2147c31714d50a061628b6884674ab4537420fa3ce03e20edc23f1c1106c615b82bb135d052e0408108826f0d5c1af853682430a7c6a2902c81db39b42838e5a81ab0c3c13540cfa3ea082c06a40b986de448462c881081130bdc07681d10362033a029c54921e501462a193b2809f25c438f87230e4e1d9c849404d8d3a384c5474031806a00c4119401d809a1d3c14780b91dee1ed4027801d0bf2183c2a5805110ba2154755862706e21dd2028c0b9026e01343a7801d0bf2183c2a5804f051e3bdc3da84e302961d8c94b83190afe20142bc87930f2a52a431385cf06e2270200ec04f017201343a787d50fa2007431387c708b61f22027c0b9009a1d3c2a694d71ea61f52026c14b041e0ab4026828f03b602e409b8317009e054c3d884dd01120dac8a2404f83b61bd4027404d841e076c14780b9029601448f3804d03e22082028c14b03b60a3c09b80b91a22054c090404d82960a3c0ed824901721834026805123ce019402991c905ea3312107c1db0daa0a3c10782af057233b415582810f410ae615786d505560b2a157c2af03b5083e37a8425041d014e09b80b900de0482027c28f009e014c0038ced0f524fdc3d542b39b7636bc01242b181121c0a157c28f1006052a156c137062e1e920edc1db026d083e09b8317041d007605c8ef70f6a3d4c755801c8557014c02683c4841f013c029820e832309246888190841f1e9481d87aa826f1e7c3c880b901f204dc400820f063e1e12107d1e723c104de05c87c10bf203e409b880b009e014c0a985470c1e1d3c37a820f19da1fdc81d847f0fe2103c00387f4826f189c09b828f81f202e209bc0b9026e01bc40041378f3e0a3c3c283110fae479c3c840b9817204dc3c2828f863e1e7a134c49329b504de05c831704d102e605c87bb01720c5c40740b98c4a02e409b81db86321e443c7413781721e443cf40c78c0a48f205cc14b0172031c09b81db096e0a3a0edc1db009e01340288149194e092481b428f818e02e409b862303b6013c0268051051e329c6598fdb02fe0924120878d1dbe32d4656833b20e61a146559187193a186421c883a851f04dc147830127be4482147c87f029a031c09b906f078e076e029804d00a2331c657824102921ba209bc0b9018e014c026805103b6331c65783010492052466a8623009a014c0288cc7241612dc66d8cd90c3204dc42e41db8172031c1db869504a2479c10040b9818e052c0a88ced051e0544657804f00a201346538245048202e48308151195e05f40278051009a329c12081c5258a0ed205cc15102fa41841b783ab038a0a3c15594ef0e12067c0418607228e076c05c8fa68557418495e80e8851f001c0bac17d237e067c703414ba3c61e7c187879a818f188c0634121862e1ec2063c065029605d409b80c70242014c02682b90da6) (q (ReplayFast.packedGroup 6 0x189c306831102ca0b5c2fc854b0c1e1d3435687550e460bbc19a830f14625024884914f05ca15fc5148207048653d203fc06f0c4e0aac581831700fd0aae2fc854b00de189c307874f0542450450242a1a9ae1d44197860d00360a84155432f8a9a328a155c60d05de0cd469b8b068543183439d80f90a721584150831702ca0aaca5484a685570bbc19a8a1b02ca0cac2538243a6de373c12191ca854317e430681f3062e28448658164851f183c7a985f910f603d2140ca81062e2dea119d16f0039083e0a682a08377355441590591dc250ca0c0cefd121103260dd89e480c301f43118eaf14420c4457b820f16aa03245ac8b5b00c22cb42a4926d0e221c945af85830146203400e40c9918e018403e862516a6060457b824919da0944510820f16aa2d6c4638061165a49e4064854905521ce42df420f918e083c75791e7177d083e7578b5916b6231c0308b2d00fa083c5a9855d0466007486b8b5e8467393474b406180c20dbc5aa406194422d7c03e8311063a0c7c0648af7135a253c39c80650c4a188c5a98b5b0a9243cc0308b591c9209247c58c81055209ac2dd857f29e9083e312807d96ba01f4460820f16aa3abc119836d01f201bc3e583f484672d741078b55050228840508b5f10be3d4a107d131135a28845ae8311063e2bdc107894e81931c4c06484f504d50186008806116b609845ac407d80fa08cc5aa407d821618344df860d00f908ce306810b06e226fa03eca2116ba01bc5ae80f904662d74757831d135a16bc14785e900fa104c0328f3f02460e94896428f9d5e0c744d6842b019a03842ec83110a4e07cc57b8ced0d3d0a062a3806f0467189c5ad40c984662d7406485490c462d6a064c28116a607e41888af70dea1c4c883831d16b226b4334824909c62d6c2be8b5f0e820e842ed831f224a03244a74281846618945ae423383f20c4457b871309de152c883831d16b226b433482490a6a2d6c5af93590afe0cdc63c8323055224520f7c335009a1a841928999092a384a0f6c40908f506c6633811f1b4503f607e84471d3905ae7a98ad30c1d03d62f985f9158d0326676801c818f3144482405b82d62db200ec01d0c46016c5b481b116c64fc455c80c716ca161429d80f4818f4c7c1e180c900ca0074063805b03622d8c9f8862316d215642a490f316ce138c85a939d074a4402064c01d00b6188c5b481b116c6152400e80c700b6188c5b481b116c603245b08b2f07d24fc498f8c2116ca156455c85ff18762d9c271896f04a24e742bf85a3042230ac880832f235a2be20d8c01d0012031e063837100b62d4405080c908aa2d82063c0c90556016c5a88b611446031c22e88c2818f016c00e80c70c462da2063c05b16a24fc45b084990bfa12cc00e805b27e20f0c0fc8549190226a45b28b670ab2031c2bf85a31de2071467b405b862e016c534801d00120c5c52b805b14d20dc452380c908aa040a02dc31700b627d2064c6250039016e18b805b2639025e1248305120a0a9c7a040898b061af202dc05b062e29bc9f8832b062e4cc418780770afe160c1478fe9141901de0f6929680b7188c00e40598a7e032200ed3f100b2007494e80f900b6096403b938a80b701640d892af012e022400e929d01f20f0c1b7855b23ce137426381ef05de016c5538571163600020d8c0970112016494e80f9078629a48f38a0c812f02241878059253a03e400e8b6315720dbc02d863716c9022602c929d01f2007403b89d680b34a7419c801c8063479c001401da53a03e402c801d0786288c18e89af23ce24ea00ed3f100b20f0c187801d154e479c044401d83620aec94e854d1ea61d5c35f87550d1600c43a68ea10be60f0c0b0832b252e47c41a3858b0b1a062c86184c3012e0b2c22f801c836301645b493610786479c5db405984660aac02c81b1253a07c42a386310c1e4fc43aa872305762ae48a78281079a138c2bf833722120c8c57c87db0775016694e82ab0a8e4a74155863118f215fc00d93f100b20f3494e93f100b218c463c857f062e0f5c29a8a6a87af4a7403786310c1e1d5c35f830f0e9a3a8486183e5154e0cac8f883470926313a1e6cb650a6a24ea03bc4dd00ed0b062bf858505810a0655c914f16c906c60d882808793150c02743c387860c7c93343c3a4be24921ddc0f904920c248bb8695049e437a130d0f304c1031e2718b6d018d0ee6a498643232d017618b805c837b14ec0de43b39e3e2f1a1d5cae70b0a2b921d3c3a70b1e160460143a997ea16845fb43a797fe2ff21d2c24328b209e21b4c49706d10e1e15d8afe87031ca41bdc40d26090dce8f3819086d70b646a54369881a41c21b3cf3b1ec502f605e8dd88173092405c40138ab651fc09280128673189c03742f38592371a132c2d91b5d07a61888a9e83a71184096418385e60c5c4a640898632264a03bc963193d013601e826b030601da00ac4df2361004e132800380060b6c74d4003802651840018627002a12dc20c86cb091e056474d40158ab6004c001814128c22382001c62700260dfc00986270966000c2ad947f0bd60b6c27f80f9059a352c455877706d6188c04440038026000c00a8eb306723fea00ac19f0c4e12dc00a819f0ab6189c19c86c703a6174c0a0915a802b067c31390a109660ce40e940038026189c00184b31d36) (ReplayFast.packedGroup 6 0x189c0ba8905059a17b417f8783092105d6313819d0646000c12f818f09ae056c02e8277058624120adc2d302b60cfa02ec011033a189c191805d02ea156c1944175867e32a41fa818f09aa07cc2fd8175062e13dc1d5871119da3a841e0861e82eb135408184f707561c446768ea11e4a007202ec003075601740a8901280bb00440f9825f0006063c00e8175027e0fbc02e840d262905d60ce8175061506de16d91aa82eb000c16c820082b700741eb83c3046241c2008c011033a189c0ba83ab1fb644840ad85d1036d06760ce826f060205d40be83aa833b06741248003048a080406582ef1fcd06761248003048a08041d5855704320fd41248003031e0a7c481886705de00041ad81f9109e0e543b94175833a4f7c1f983ab038a0a7c0798277002605d20e2c627033a07149f281d480bb0174147433f83a60bd618b8242836f02e41ac93fa82eb05cc809416f8756015e003805700ca0fcc00884b30f06516c0918f3e829f053c00e405787e60ecc02b805d862e0a8202bc3b3000e0dc40c7805d04be135c02b8317068d015e118805702a247740b7946b02ea0b340bb805505ea0c240db8d9b21b20cfc6c7405784be00741eb840f0746405c18b82d300ad0ece003823104be0dc40c784d7048609d4128806105aa0ecc00e83e111b90ece0a886a280af007412f805703a60a8437c86fb0bfa0e8c39587690c3e42442b6425f99ba097a00dc01b0765063e00d818e8583006c160435b80360d6a02ac01b00a908c600d823080af006c02b43f580362a3a1f9c01b25290c4e00d831287e3006c7ce43ef803640121f6c01b12b90f8600d8fa887b7006c5e143d780361a721e6c01b18250f1600d8c048787006c9c043c18036459a1ddc01b27250eae00d927c8753006c3db43a780362f721d2c01b15b10dae00d8bd4868f006c531432f80362dda16ec01b17250ac600d8aca8543006c520429d80362e7a147c01b16750a1600d8ba284eb006c517427180362862133c01b1401098e00d8a5284bf006c5c7425180362b12126c01b15a1090e00d8b96846b006c5d2420780362f820fec01b15e107c600d8bca83a7006c54e41bf803624c20a9c01b179103e600d8822812f523c041408980362a740448164812335d474184771cf9023695e801c80ff0e9c1d440418826007200dc01b06e2010200dc01b00fe492200dc07f00362edc31381d28037025c0488545003603e4046804102a60dbc34d860d05de337c3aa868b098e09c413681f304b2058415d8235199211943a5409781f2010426e801b06de1a6c8bf860d05de0004048820b00fe07a417d409181f2023402084dd0036054c1b7869b22fe18341778001098e09b403f8335133238ac11184fd1ca50106020807f175502364ba807f82a603e404b809123ce01fca28836f0119025e04b815301f209240df81f10586241467680b904bd07c61249121235a33b413341bf8c1a006c5fc80410ac208341778281222e0eac5728abd1ce211444384191892e15520a9c263244203e4484801b0c1a004c0c840d581aa278c15d89b481ab0ad415b8b86818f0ad4561401b818e035410380d5018e03e400d8eab05b9006e06a80c7040a031c02080d5003603e486f8153195216748f28557295235fc79385e5080a260a0a9c0d502a5006e02080c7003603544c1401b81f205ac06a80c70c1a0814177801b195216742ab83f72952174c78e8c3c82d7138c03d8081049a2f8a06ac0f909c603540b5829d018e45dc8b28edd06d505ae07c80d509c619a4124816b0082031c7f0914519da051a0b5c06b01f1054e06382dc81ab01045d580c781f20d941b78eef01aa36ec1588f6f018e07f206ac3711dde054c0b581bf01aa115c1878060837f282422b8a0a82d70dc4777832f02a721840ef85ce81eb4dfc548409780823bea046c521280101fe0a88fd480e7236400e406f837e3e9a020c07303e2090c07c806f02a6001c3138be715b6094412384eb008201ac0f990cb176d01ae13b806b04f501f61f48bb680e7152c03e806f0c4e07c4039808d00fa054c12180f903e203d459e8f530e9e1bd403f8ced0232007477080970742144c80a849b0bda124c2248b2c80ff01f40f880f500fe2aca07ac07d03e2501c046807d01f2054c12181f11ea61d3c37a80f519da046400e83a1202a40ec24d813f062e06ec51a40f580fa07c413a806f0c4e13bc18782a0811b01f4121806f01f2189c0f880a115922e6c5ce88810b0a15fc5cc8535050901f60a9824301f201bc31381f100fa33b404b85eb100a15fc04680a10a9605ac3aa874d0c6a3a8419e831724fe295419f90e0811b152c0a980f9048601f4676801d081a04641d0825908ca0a3c3a786d50dea215c46783c5078211fc046865080fb054c037860d074a0eec22b881f0a961194188830f00fa03d4307874f119e03344e1804b122e071c1a38c7c877703541d2c06f0c4e13bc1d280a115460a8458743a582a601bc40f84570c4e18345838bb7138617cc2a3860f08ca1d3c8e78857119e071c50580cd02f6245c1a3ca831dcd01ce0c193ff00e50ce67fb8fc704f90cde1228f3e865f0c5c030845701410bde244801c855746fc00e404182a22c64020424380de13bc103c60d05ed01fe277806f0bf21834313801b00fe0c440b2820703e6432a103c06f01f2))))) (q (q (q (ReplayFast.packedGroup 6 0x17e79c885a80af015c02f80df00462f9a02fc01f17cd015e00c80110c4e00c40c7805700ca3f6c267817f038e4b141e780cd01d20e846dd81b720b208dc12f903d0e521c543738f0929060f6a02bc01100be071c0e4809700ae00643138031031e41cc19d82d30bce17ac16d82fd028a0a8c2bc810104be11341ba834f04620f0c29b8bf9127102fe2b48d5b04e9017e0bd80cd012e015c19190731d32179c16d942500bd025e19180110062070c0d38db51fb6025c06f80e106e9025e7008021004603345f3805f8462006402f885b000615fc17a861d0ec61b94046d48307dd017e00c83c3046200443138031031e097c26b805f05a61d14001876307e20c5c83a824280bf00c40c7825f09ae00641e182310022189c18582370006017c2b492390e52081c83681fc80bf0c5412f405786a617b402b80310616091406f88e31f69015e2f6873106150066008805702fa05fc0e38019011a0aac07440198022015c0be805f0392006202fc309048230e202bc01100be0a4402b81bf012d015e148805f0033000c00c8d55128e03cc17a4019817e00461808031031e015c12f801902a20bbc3148011047e0c241838237048217b42f385eb03aa00741d092db09264be481e813707ea1cac12892830ece17fc82f40f38646097c0a8830b0bda179c2f581d5003a0e8496d829923de4ccc151853707e9015e00c815104920c24008862880330064079805704920c2400883f080af0c0400c82ef0062063c12f81e30022000c02b82c307460b02161c003061208dc26b8137207a09441c080a083c70fc4079c5af0c510066314813f01e60b0c1778031031e04dc197801904be135c0f186f70006015c1f7837b04a1006624b80110cd21ffca4a83f5074215fc00c9291209d078e1d1904f259e4e640f1836a84df08d413781f0867f09240db85b90afe216a180c0f30c510bbe1218137862e000a018c1370062479c12f836f06020bba18ac3f1062e160c121430180060b041f8831704864d241ee806085df04dc018800323ce097c1b7829f87ea0f1416084d9062e090c23c811300c2001c0504299a80a0c2209bc03123ce097c0a8829f092618a40df84cd02fa017c0418241036e0c2c18480df0bda179ca668299054607541d0813707ea0f1417792f9079a38d20c8c3a30226064497c42cb881a0fba161c00305830c5c14742a1a3da075214fc15105230a2c046801d06ba037a145c15103d503ce311801122f208fc03280f305160d643c182db236e41bc61a8fda851701941fb83ce817f01940a8817f1fb6071c26680bf003909d61428583046909c6020842a84df103436b426788e612ea131c473096d098623983b682bf11cc0af401d891600720f5c48d00390756247801c83a70ebc00e41c5876200720dfc4ad003905660ac801c82a3054400e41bd884200720ddc419003901be20e806e800b0204002415d862e05720b7c6011df1016e02d8b1e82cb182431740ff825242e2051d17d2441004e3dc90d08007004c0b283f3000606ec1f9408987ca12a2009c01307e500e61f486871de2175439c401381460a8401c801d0b5e004c0c781bb04be0224843880c8147074c2d78013031e0fcc0dd816f04bd00e607f82a10072200c1f9403981fe0a840e985af0026063c12f81bf04be00e407f82a103a616bc009818f07560db413181bd068e17f420580a2837b245c314403981fe0a840e98013031e0fd40de803904be43cc1d54039875e200c1f6803927f503fe23983bd01fe07141f940ff87e6074c1fa85850026063c0de82a1075206ec12f80ff1842320447a92cd07d20f9c1f5819705160b2a0e2c1eb03a6004c0c785af03aa001c1a385fd0376097c84381c483d7074c009818f054206ec12f81eb122e040c1f491cc83d7098c1a385fd08160eac051c4d701461ca4395872f0ece0b4c3b6907483ab15fc29a80888027074c1b783f3002605940f581bb04be0594150855328fe05041a381d5269200720eac92703aa4eba009c01307e507ae1fa83f30b5e0dcc12f8275005e099a089c4d90bf6044c1d1840d0e524f3c939933280af189c02b41bf84e20c540df908721e505be1d5908704c1000e1d5827503a60044313810302de098c0f58777003a000c184813f27fa099a001c01103d61ddc00e82750c4e05bc131823f0206097c001818f09ae074c42982670bfe0cac1b48f5105a604fc29441eb8022189c11f825f0006063c26b81d3074207ac3c1835f06ae124c8db92f9060e0c241fa85e710a6099c94185ff186106ee12481bb02ca00441d594950612052436393f30ca906ee1d5826f03760e84107882a84df09d40e9873923ce063c12482c1132d06ee8f3826f003a1bd40e992cf068e001c131903b027e09940dd820122ed09be67683aa83ab05441d541c589ae13c4893871107423a8482e904a833b10c42198d1e82eb384c135415b9c6e359c23b8e3a817340947aa405d9b2e1e2c6c1850704d50046008805d0c4e05ba02ec011000e189c02e93e5059a02e40348ced22ae046205cc011033a01740798695120a17ac17f857d237e004c45e405d81720eaa008c175075633b40ce817519520fd402e8291031e135413b82c30022189c19181b7106e24149ef8ee11b6e056a0bac19d00ba09dc1618175120a4f7c8518db682eb067402e82770586) (ReplayFast.packedGroup 6 0x15640d68a91153628c42c082bb0d7a03de7178f77000206bc28483951cb1019e00d80870ab206b40228dd300ce07e40be816701ee39aa0bec01b010e15740d680451ba60b247aa89891c5d059e00d81ad010e15640228dd300ce07e45dc857f1fde08e400d80870ab2011410940678036021c2ae8559035a01146e981171cd601fc0b38c41150a2dfc4ef8fef00ce38bc8d6821b02fa0004193943f1c9d019e00d80870aba06b40b3855917ee3ddc0338ae482cf006c73580870aba15640228dd30b0a2a045bd81f505762774717831116421a5440294950bd63a2a08bc01b010e15640d680451ba603de2288e2f043645d400040879cd206b40228dd3045208ac10f8e2f18ca526c00040458036188c00d8c0d0036021c0b38e690aba3b741028259008a10b407b8e67022e3964225926b07be08040d081bb03b207840ef815f1c36000417c887f05123d8c3498f3506fa14247eb8e6a822f059c1c68e6881ef006c3128607085a157404391b71cc20e341028259010e39641ec834b04020de40ec81e103be3b5c3628e1b0002454c79d82892005011604390970036059c734855d23b2000469c8fe1040a021c10081e103ca03dc7338389110a396421a8045185a169207bce1b000234e412c8117032a10cc02285a50ac640042d58693054e199462680f6808b09ac7358579041601142e58ad682cf006c29c90fd02ce021c84b91d91a72000400d853921fa0e2472c85070379021e00d8c0d010e39a411891d90002090c1118e2e8487006c60680870462476400086170bce39a431182c908a209b44e28e6b06163d9428289991c9d08c600d80871cd230346e98229043e08c471740878036188c2ae80871ba6090c1648f551c5e3c1415d91048487021c08f823980020e6c0d7411f803630341064087803615747f08edd040a037c01281d903c2077c70d839b003609643118d6f022e319499e8e2f138a09cc7b28ccf1c9e021c01382391f1a011a036c01b268205ec0368616822f047c08b8c64823f3f3c6d0810b022a046c69c94a719e9045e08f8da1022e34e4342811d19e903e600d8623058a0bca036c01b0082054c3118efd0006184407c90d309fa43dc03640f9803601040a986231dfa000c7ee806d21ee354c07c406d9e6609ec074806d003908d64fc89ff184227ea118d1db0001083e10b8000840f006c10b91510bd2498a018c031185107f61248695292a46b418485c9049d07c600d90fd001215645d68b7103f241fc1058aba83c7085c10a8081003e04220e6c0010ff610cc64b41c984d62b545e9877f17ad071e64081cd1585071656382bb15dd070e30c8e30837f308c6318033037b10d413540c7856e031a0d6c6230035067e00d8559122105562d281550711063e29f89a6830301845b78abb10722dc20bfc131067105f60fc8b2282a7189400d40db8cba036a0a1cdbb0fd504de0748e9081f30104001904901f10406a5787be81f3010417b40f3804a056402f40e9810212e204dc09b0541006e00d83aa81c306ac13140d38926125c03940bf8816050a04dc1bd1d2d025e23b8d6c811b222493c408984d6126c857405f876a0752006c249060a0b6416d87ff001a0eb4034400d84920c1416d83090ffe01e4a5e81c51b75001e68480c30201000e00683ab001a001c189800d0005015e00f82d91dda07844b294bc80ab040c48e825712310036006905a8073067c131403198ea11dc63b400d8822001c0c08607001a06b200dc00307e500661f4854927a5004624b803880070eec00c8149029a000c008805f04bd004600c8011000640e41918151029204fc3138031031e158c19d93df299a0a8c890826100360154003823100ae0e8c177858320ea3c5c9f1405785620a3c11a827500ed015626b825905f209bc2c18055056201dc14740558b060e8c23e93cf1c863894705849f093a028407c82bf2645006e0088627026e0b72001c003000e00640a8801b081e04dc030401b8022000c003801902a204fc3138031031e006c182938d05a608c479f805504be0804046405589ae1cbc37b87651d52015a00dc011000e00640a8813f0c4e00c40c782370492097c26b8337017e1cb439586fb0ece3aa414e823517e60a12001c01902a200443138031031e0154822830504be08dc120801b0062063c26b801902a2052409f80110c4e000c1f78317062a159c9e7828f07420fec9fd401b84be10340f880a102a6006c3ad87270e72265a02ac01902a20b2c008800300320c0c0a8813f0c4e015437b87650112097c1079495074215fc81d81f101424a5c12640898eca1cec37b8ea900ae448415483f1062a11fc04485bc80af08d413a828f252e0ac202ac0310006063c02a825f09ae0c5c02b40558e2a1a94008803100060b4c00c81490c4e063c04681f305c203341f783f101a647d402a83f5038e2c7404d408d849e1a5202bc243260a094200cc0110c4e00c40c7801900ae0c2418382370492091416982db04be135c04b80bf0e521cac373876701d2001c070808d02f503a6118872f081e081c1d38061276a0e92070c1c3038e040416984cd1fb20f0c118872e811b033404640979d123f6a02bc01100ae025c2668fda812f015c0d5809700423a6204bc0110c4e015c6aa81ab299a006406f90730676179c2f582670546000c693829f04bd)) (q (ReplayFast.packedGroup 6 0x6a075cc0d0035038687e801a81b749ac00d40d7a10a006a068c613003502e6303801a816f181400d40b58ab2006a04fc55d0035025630b801a811f04bc06e93df1fb600944e890db10fe00142d4815f03a501e60d682c8809745744fc402d819e001e0438007005a012c033845527f2006c03f80090c4601d400d819f070a15646a683fe80eb08d41958a2d145230845134055a0aa08fa025c01b00aa10b400380b719f200b46a181db0096011400480751d0204540998da9292619ac366838f1ce60af41ba83bd0772335c1e587c51cf501d600d86150089015600d8087000e076c02580550abe15742ac81df08aa296c1358c2114c1015602284bd1d02045402481331b5603a40d682cf1c72088c1148ff4805b001c05b8087097a011401681291526066c0258e7700fe33e408e8c6c805b00b40b08007016e021c25e804500aa01d40338fb900aa12f40b0807500fe08cc0bd813f21fe1bdc373948300fe08cc09f90ff0dea1c2c765818900960114095816100f231dc0478029008e18fc33f8f6c80f3006c84b86230012011409580db0d820cac1cf8559046901d60228cf91b5239fc0d4811b009604ac636808f005201e46b9826300e901e684b86c1236e10b473990c11cf501d605a80d70f6501562498497046601fc6d5402d800e02dc04384bd008a3c5490d81d9025600b403c81a9034201546d5809f00ea0254068409f9b6233f40b18d78805b011425e8f15013e02e4016807f0636006c02284bd1e2a036c6d88cfd02c611546bc80610406181c22482b925fa03f41c682090ce9036e00d845500c2110c0048623073e289c516855929b628a2016c01b1b5236ac22a8c6d036a00b403081110012181c7ee40b98036011425e8f1501de247402a8919005a0cac319845518da0b4c16b81151246246c18281111d02181c87b8f84813f006c24984bd008a3c5402a8dab00ea034404a809f1962425c101944d0c464bf489f4095898251346c38c33066236fa03ad44d22ea146c2954007803602dc0438045064602e40d391af066a4f949ef82a301fe001c03a9455212e0bfc0958607040617bc2698095018a03462608116812b006c02294550256425c24984430012188c1cf85590a7208d478187630e2613c40a34075803601149f280ff066a0be48d782a7054609fc0d38cfb27be03bc191807501a2181c04a8493088641cc169823b0c6604ac4f6822712310346681830a812b06ec00e4075897a125c1318d791b6233f47228e0d1c4e3a4c0c2809502c63efc05a803503ba19cc796859300e9001e02280b927ca03fc8d782a3034e4f7c19a80b7010e001c095817b097a084a05cc087016e036c05c80d1003604fc19184bd066a27c40a8849701c2522c9868763148a1bd430381ed089903460d19039027e0c8c25e845501a2042c19a833b05f2054413f82a3092e03847a88cfd1a9e383471389ed2a0e0c640ee83670cc50346231804a8173036c05b8087097a486c22a80b900960744068891d242e03da05cc1a306760a8c25e93e51f324f7c09a80eb017201840da839b1b26361c1118db28173006c0d1833b054e0a8c19a93df126a40e430382030012188c0cf8157089a03840ac8a790286096c5dc80b91bc503ae00d89230c0e080c0048623033e1134494892f04d224aa06dc08701b6486c0ec8455097a4f947cc833505f2042c19180eb06362464491810d214a31543198d4f05a6251c185410d8036181c1918f51037653ac0c640eb80360cd419189ed00c2188c516877f1452447c0b28e9881a306cc0688ce881b702dc04384bd01b6012c22e80eb021a192400e410d897a17b40dd936b217d03ae25e849701c233f46a7810d021e36c45718c7681b7058405b8087097a042c19a82f901d6125c0708cfd1a9e35e405990a52162115406d867081d70cd425e8db520e617b4075801c816f021c25e804502ce3d1c0ed804b066a087c0f280b701ba03ac145801d05220d74159825481d7006c16681ab1f6e181c0dd844f06ae3a6205bc1e5043e059c02281db00960cd417c812f02623d1c043921b08aa08c40d580eb0982315405b8d5c84630cd417c832306764f7c151818d12460184113c1b5022d063600d81bb0c463e9c0c6892b123a4cc4497418d844e02dc6ae818d1ac1089e6868d21031b06d417d40b7831a02da075c01b1a9e36c46bc90a5036a01843038ed31c3e03aa0f2c01b010e125c0b393e503ca52a467d8623044d079600d8167008a076c0258335010e125c10f8131097a0c2c2f685e729d6188c11393df03c9089e0b3804503b6012c09881ab138a031210fc167008a076c02593e5066a04c404384bd0346020c9ef82a32426084e0a8849703cb098c06240b7942a02dc5de41df9dc602820b3c0451f72059a0edc10b03b30bb4022419582a20c220b3c01b008a012c04381670262185425e839f069e06540d7d05503b506561cf834f2426362a0becf5102a1059e022807f026204547a28e80822b31b41168225022a38e47518e0281ef03dc68641179b0e30cc1108d92822b31b4088c01b1bb6089c10e822b1c72380c740855923b503de088811519d1021e0a9810280ff51dca04406781420cac4f840458036021c2ae8559035a01146e98067022e39ac0b381f917f6300c5c1807f057603da0b3c01b022e39ac043804500ce) (q (ReplayFast.packedGroup 6 0x15c01a80a7037e010c85089d906fe12e438489610bce069409d836100da00cc46440438106010c11081c28093047c07580890002015c01a81ad014e020c4e280491a460c142f38153097206fc04a821d013e02f413980a4809306b44e280a7015202b49258525008a054c05384b9009222ba052c1ad138a348c18282d90402165a044c1ad0002029c04180570d42266405781cd0416027c24981c7134d015e0538d33293e06f47254035806a02940d689c51a464f7c8e580eb08a2047c053804d00ae52bc84b8109061200841c4839b003b029c04180af04d62664922801c80af06b401a89c5239601340528d2327be03ac228811f014e0e6c1c7809523be0442026c0a702a603a201ac39b0069012626284bf1b4500d601a811f1fcd00d61cc839b012a179c2f28153023e00040538049006a0db41b7820103c2048c89083cb009a0cd408d8acf1ca501360f0830500ae0b3417b4049814e03ac1cd838f02a602542f381ad023e020c9f688b51f8e3f3489f93e52142013409180af02220434a26820104d61d4c22e815e806b0e6c1c78045009203840f0820106ca031c0538153004e02542f281ad01d6047c194824101e616941a689d9015e09ac0448035131503860538153004e0e8404a85e30bce06b4075811f010615f484685a5015e09ac063830b060a04fc9908150818f035c04a40b5862e0602053c0a7016a52a4063820d01fe02347cb8332818f029c07582150e7a297c4ba40b58102029c07080b5042d029e070839b01c202d400080a7035a02042d580c7138a020c427804301fa08142c2858301923fbc10040c98d7a0c5c5c240c7835a03ac09b8000814f03841cd80fd01d6029c0d680e5109e000409b80c70097012c140820b062e2af2063c1ad000603f407580e10a72054c04180c9018e32040938a2913f60aec18780771c62284c5dc8d55236e0462093cc8103e60c5c22989c301422afc09385ff166a26a442b83e9170a1ce419f413781160c5c561820b170d03260a980c90105049e0328f7481cb03f40538205109d029e0d680eb0002039405383170115029e07280a70002082c07cc1ad1585039605382a901c2054c041908b0e6e3a8493780c70193040c18b81f0818f124c24b84bf037601141c880da814f03f40758281035a03ac86481ad01d611441648083014e28a41878a1327be27eca4a8bb900ed029e0758153010607e418b89c303e206b422882c901c214e404193df157e52542ff8b851352021625f8fa08107020c0d680eb138a0b240428001018e03d2042cf971b29020e07580f5010a029c0d6809502a603842f1808306de13fc7c891d9015e009c2d283a111b5020e041820d0191029e05380c98002031e105897e814f086404f808d0105021610b8001041606b40428aef038a0392042c39b0109026618b8ac6810b02140d685aa810b503c1c680338002010c019850922c5020e102801701f100de04a85e5209100d62bf83d1074203ac0d68e31013216d414380370002086401a919f1c3a15ec0cb8c0f10b248641968327056a0b1c79d823c806f088c1108e6d0736319a01ace6f1c62086485590f1233e15ec1628dd5177207d40644027801e00dc07581ad006a059c06390ef218a43b4731818d0106339c1f18085014e02ac66881b118ce05b401380470c720b4419d8e50818f06b4075800f006a059c022809907a6049c0c280010506031c0c690a102ae04dc0b684b904ba06a469f418d8b5639ba063c1ad01d6059c0c28001050600dc0748e6f1cc616943c68fd70ac6387472881dd0d2235c484b8d3b13e6064c06387a2830b061407482a51cdd06160758216824f01140d680eb001e00d40b38127030a00040cb90ab01aa439c21a818c832f03a41518e50830b16d428490c8824f03ac02281ad0b6a061421a818d170e049c604418d81d601142da81ad0a061424000818d032e03a410b41979cda027c10282f1220a37520c6c0eb2156062e07481e31a750616191857f04d6439c5ef8b170b1e52545ed416d9b46367c07491b7059a12e46ac8d9b0352341c10b84350eb200020b3ce31214243bc09b8157059a12e40228d8f1c6a38ac0d4829304ba34a201ac00f01d606b4218826b006a025c02290c50b564efc71a8d8f09822f4c2c28bd6812f018425f8198806b03ac007843104d601840d690e7006a011425f8320806b03ac0d690c50b5642ac1cb80ae801f38b40078045035a03ac86283971cba088c107400f9c5a06b404c816d0b6e16d472e8e5f016a058c89f81570002396c01a828307aa12fc0b382b7030a395c1df8097199a3674034839b0316003c0b08c630cf23f020c2c5a50ac61e347eb8e191c96065c671409787420efc666806902e6025c0c2416d82da131425f8d9d0e12396a0c2ce57077e3334545817304e207542f28353012a027c1ba416d820606b4146416797420aec59841658862439a0b1c2a50b55057e69d8da31cb610d4435412786562ba2086c323021a049c1828219015d055e07485aa8287397c30c8e4a807302e4227844b007206ea08ec6851e15046e070810d022f1a8422a8b1282230cd4088411580fe3a34518405580460152088c04d13321a840ce8e12807b0cd4192803d0391043e0018f9080374ef400d410d82da006a004c009003503fe483801a81fb2fc400d40f79932) (ReplayFast.packedGroup 6 0x2e344dc83732591016e5bf8b7d13662eac4028249008e17a42f585e31776096a023d1ad292a201412493df0bd62592016c02d085606b401a841706c6009402381e703c21eb401c80291839011e02f805b005a10ac0d680350066011c2f6827106da0dc40018005072e0e2c7688153003a431448281ee80bf00d401c8005000600a464a405b805a10ac20b8363035a00d401980250bd209c41b6800503ae3d6c2d2402d86c6000c00283891db200b2000c08f0001015e0bf8000809b3f94000404982560002023c129000101160988000807304cc000403181a20002016c029073e0db40d68153277d00a67a28000800b00047a28004801f160c3414005835a054c00780050e923b0401680390b5200a401840399f16092496b8c42806302dc0a9800f035a007401680051d821d242d488690a5e0d44273809d04fa3b743154029816e00a2016c005244100a6a3f84db2a3d0016000800f016e06b401a812f025200a475e800509ce136c2f88173040205c2014c001006a003c0d6813302a600b40b9806500520074a5480cb00b6272c81980f701360c2496d838b27421c24096811702b602441168031097e31ba014c001006a04bc00780b7035a04a401681730be201940e0935d0266054c014852f0a663ffc96d814506123edc0f593bf008a000c096818300fa00e2022c0b7035a17c42998fff06122ec413b815306ea22ac037812d022e312a01ccc4b018a1254350402d800200d40e080b7025204bc9ae800f035a09e4a5480291ffe136c386800e805302dc2718c46801f00040d6800f00660bb2007d39102a6003c0228039005200b422a9132805b003c0168028808b054c08e81d0805b118c43e402982a6496a007c15324b600040a98133001e4e843848129035a00b49748001035a054c099800f27420114384812f0252042c0144045a1ce11544804029835a0b2401481cb08aa271a014c045093231746978cef08aa024c01480b301b2196c023404580c212fc62e8d2f19de024c01480b32346011a016c2c9008a00b422a90e71c8e316c112822b1bde3d246e4404585920b146968e4508660ba2007c1530156003c0408ec1008a25d201cc385007101168b68254801f0e2c0d680b7001e02dc6a6835501ee06b4a548f2f040e139c2d48375078e15f2021c1ad269d00ae0158a1c806b0bb40004019803200d4050894b12aa00f4021815312a500de01b920c80872554229803712b2431c3898739035a49842a49396807b0b542ff853f09ea135410580bf0e22018405c81fa806f48844848249035a14d48b292610afe04f42a482a9238d00d618b8019923e24a4043891d035a24bc15d80188067054c92d8909097a038c019803504aa4e6c132904c806b0db407188ac806712f401980031dfa01044ec80e3212e00d44c783352902070409a83991b5500d625e8efd082a17a412a814920aa0cec81c950a80670c6400184bd1dfa01044ec934f0592018424a82b706e208147aa8dca80570fa4516402780c21154050401f82a2017a00ed4a9011a0a5c7518f32801f32dc298400182a606b401380eb001e00740538001013e0e441ce82050056058c00f80bb006600d46e884350862345c7e18dd4806b3104125403381d600740418585199500ae00e8001013e0814007839d004e213a000c0a7035a03ac04a85e7005600cc1bb8431006a000401b82cd0972055c1bf81a9011100de0d6802701d6007407680d51c6100d601580a7006610c421a80eb0316085a019c0950bce06b4075801d014e020c01a80d50066085c10a873d0fd245d458a80e91396050c73a818f1cb900ce01a80010066088c72e4033804e00cc0074035804e03ac00780a7006900ae0d6802701d6003c00e80a704d6439c719802b006b38b43f480338726503a015c02701d6141c281800122ea38d2013c01d00f1003e0758153001d007e00e82050592029c01590e71b8d003e0228035003a06b416480a70066027c1b78095073e009c00785e313360e8400f82eb27c2169405780d5006e38c2019c035035a00cc00e934f003a081477d801d0592020c64080d51b8e07dc89a4035835a007416480a70fd20e2435a8fe7072a213a019c01d040a029c16484bf130237440b28dc6803f10c404b401d8086029c01e9097006a06b408f80eb003a04140838021018602044e28389060e16ac019401d808600f401a81ad023e03ac053805700922714228810900420e2400e80011b9e018c4cc401d814e03ac01e81ad0092271408480210712007c01a924b1d7a52bc22880570086425c08f8201009a027c00e404980ae010c01e8035035a047c07580a7109e0124a078389013e00cc76e814b0b5500ce00080b10066266202bc043014e00f484b8035035a047c18385ed0bce030c04a8109013e27147ee884e8087029c01e9097006a4f946818fad066a0484185403d806a06b4075811f007a3f5c2018001014e01241c48033037e09ac110830c807b00d40d6811f000203ac053804308a2054c0ab803d1a821494a09836101621304457403d814e03ac02181ad02a6055c2d2815508a215fc01a811f0002020c09c813b019a015c01e940f109e02c436c809f03e601fc4d386a109e61d8c6494057956e3e2c0bb8ec08087010c05380eb1f210126a07884f013e3f82021c1530092047c07580890002)))) (q (q (ReplayFast.packedGroup 6 0xd445982c912ea0cac03b93311c7a15fc66593e5000a138c0a9919524b64c2c20383e9000d003600180170142003c2778549001a0b247aa89751212012418e801b0026054c92d845500c2034c6408de5136a05ac033940504a5004e00184ef1eaa0c7448489751166028401e84f903fe26d438880cd000a1bcc0a982330a32496c0bd840d005a4c62006c00f0a92005c01a800d002a004c01d90b5102243cc06e8403052a49a47af887f20dd0056006800f002e0054011804f1ebe054c8e683e90259013e00180a1001e005c00680150a92013c11b94a900ae31c456086bd03f207fc6e1803d05c603345c280671a3600144d14057809e0904a54800f001a152402b8ddd1c0a2e2c10d91cb1c79015e01a94a927ca100c81c8d45183a01140bd404f801e005c00680150046013c2018276809f000c0508549032a0c24206813f0dae054c35e8b7303f2125c23d8041a76213e2011c0030a92028450e818315662cdc0fc926d0bfe0b542c184d71f7a1c5c4c385e1046e0c8c011401580060034007854909de00d400a91ad01ae4b2c1ba401582c209640208403002a0ccc13d90f50f5a472c3b78b8b01820624a6481b8802b000c642806b09d20dd2006c00f002e488400a920d0d2a46b4201800c802b15242c18f09259a1c4c11b87391fe1003e01380150096003c0a3836f17dd012e5d5836f0305003e0138015002e012c5998013216a204400e805716fa482c007404ba08e3bbc1b784ff166e2cd455985eb0791009e77d89751212411c00d4015802e00540a39221208e3bbc27f85a5241a082422985eb0b06150c8888050802b00d400b802717560cd48238eef09fe16947af89c3002a160c2a180dd1d0a379c68082df0229009e013804b0a86054c5b88eef1759012e00b8153175a2aec8238eef09fe2dcc5b885eb009d009e1de83e900f6005c03784bd004e007403382810096010c03fce151c1e43142d540278006009a03dc00300de02842a18b7b003a019c019406f8006028422a800900c101a62bf85831fd1019e156803480bb27ec1958a2880933d544bb82b71b99005e037806900ba2a6c5448549002e28c40a98103057624cc02493e5080600ec521840707d2391a024c93300de017454d803500d22a242a48a3100ce1af4501802f1522054c1878a1b0206001411f900f138a084403d83410ede01243c4407b971601141198263069101be02e8a9b1462019c35e8153061e286c0348a890a92005c08181f3220e1c4c499873900f2061c521406980ba00d454d8a3100ce1af4501802f152245ec07b834f0632263402ac0551155019e02e8067263628c4a3f81252485019e02e8a312486017454d8a890a92005c5188a0300b609242bf89970e761c846088a9122ca138c16c820100d5017600180cf254e054c02e809905aa00d403380f5016e0014034806f0a920c5c00b8b7924ba2c1c03f8d8100f642248bb8811003a0374078407b8a9201ec59e407f8006054c0378b0724ba01742a480171fc201f603c837480f7039c8a083e9019a1ce4119833f09823e1c5c840799fc2019410081af0806048a037c05d255101a602e806880cf017404c8543002e019c034c1f92551019e105854300ce1a24357871f045e05bc48582a905760c8c5c88b07049204f482240678e2647d49544017858a005a02ec15300064c4400480cf08aa072a02ac4db016e387c002800902d204d407d810080a7000c0338a548083042c01a403f95024cc4513403388aa0182018d22106de2c040298afc802f005c4b6402d8926125c1454023881a0652001c1ad006600d401681ad095e008c1b8801d00620db40148153000600fc20189c521d2445463d84b9073e472c14d8531022100fe0d684af06e20074018836d0052054c001812311ee01a42038f011dfa44dc422839f212e01043b585a502220154191803f00de002c02e8cff039101be014815300f201bc67f84c102e901e60a9822300de13042628e0c80df02d4081405d8016040c1a28180807f06b42d2802902a6366402e806f007e088c005406f835a16940a98d8d1b0e362425f8bec80bb01746c84031821e06b40188033806600d2018c035070600141b68371005200c40d68003095e0e3c272801d0a5e01bc03c807b010201a463d880880f312bc1b68031035a16a489b82471e1a3fcc0eb804080df0db401881ad0006048c4e28c7b203604d42148f0c80db0c5c5614063835a018c03689ed061e27aa036c31703d1018e2bf80470b06018c0218abf062e27ea031c0630d7a14d445940639166016c18b8ac080b73fbc124805b2929011e89c8ac2808706b42c28047008644e202fc49703a5011e021858501f1010e02180470b0a06b45164043808e163c2c2857f0d7a010c0d6815d175e092440281b70a4d016e2019278808f0c5c18e858f0b0a15fc02f831700c6141418e805b0b1e16142bf806d0d5e1d8c2fd82d505ce03bc781849300de018405c804708121132023c5fb008e3cf2037c2d50a3d01b602d8713062e018c282831d0b1e16142bf9081008f07cc0d68b8d1372011c5db4063862e0c7402d84d505aa163c2c2857f00c6017c2fd82e50d5e1acc3a287230812143c1bb806d085e0182036c0db092622c2031c53f00b5017e0d68323171a26e4a4a82ae80b70c742c785850afe0c5c280805b035a) (q (ReplayFast.packedGroup 5 0xcac00681f300563e8401b8074803b001c191913d002e2424009800d003a00860108e96803b000c484813f244248744558e2902b2092424b90ff241a1bec3b49382800f000c25e800d002e001c9c886b512ea22cc7ea81af0646006a003c003097a004c0068017003a0cd408a8025138600140118fdb03060fa400390e9218a44040bd804d18950096998877f13d9008e0068035000a003c01a801d022a035c19a8013001a2eac2a4801f86863a0c8a98fdc803b005c009801f00a6007409f815121fe125c37c86fb0c6a1da4937805d00d2186c2ff92f113da05044cb89f8803b003401a801d0029007e00180170026003401a801f13da27c499889fb00d2008c00a800f1fc1008e09f815121fe125c37d87690c41007e0018013001a005c01a801f002a053400d88ab179a077c0348077014100567768014803f003400ec0211d2e3f8200ac0251c1203740bc81b727ca3512009c003001a005c9a7801309de3b747f0801513fe2944516832b24c22edc0a9810301be006e09f817c802b000c19e8015062e054c5ba401580da2edc9308017269e004c18b84ef002a007405c84bd001a3f8476e803d03fe2e1c066800502f605240d78f3921b5005618b8032801300241024013808e00549308aab006a003400b947f001e004c5168a8d01160cac02186b105a60b5c50b8d4901ba05e40a691b88027000c01a800d001e51fc00b8bb7062e479c59c8b87171a010c6a4801302260cf2009c14f0135003e07b834f00a90036006800f002600561b78aaa8027000c007800d24c24d3c5db8013002e006c54286bd147e3bbc27f8153151a2ee42f484df0029006e001800f001a49849a78bb70026005c9eb83171dde13fc0a98b8d16722e1c2f484df008600560c8801e801f000c0069261269e2edc009833d002e003c0fc831715862e342ff82d509ae00f40ff90c7170e033438880050c5a08ca007c003001a49849a78bb700261af400b8a2d13fe01645468153178213bc19e845514c20074033400d802e003418b800f0d7a160c00a854900e2265a00ac00d062e003c35e8017003600545d581151dde4cc44e1401b828e3f24777802f08a5005600b800d062e003c35e8583057600d400a8eef06de13fc0a98209121e17ac0818039008a014411990d71475005601a8027002e003418b800f0d7a27e42ff832b007e0e1c05b800507ca054c5d6801d07d2464451c90db00ca20443c683ce801f00341878317208e0574007802700262842007c003001a057415d8317002e152400790b502a6040c0098335030604541f48e3d21d2001a009d1ad080607f2007c0030a92057415d8317002e) (ReplayFast.packedGroup 4 0x1dfc05089b516e20dcc5c2831f12ae006c1b78b3521ae026a005c00f000a054c00b80130a86010c91793310ece2aec31a868706de2aca002c323000a007c45981530002001c18f800b126d007e18b8006801f001c18b8abe800b0c8c0008153000e005c195831d000a26d418f8957001700840d740058006028400691d90002054c00380170026150c021820b1c2a169422883731be24ca4004845521cd00060a98007002e004c0068035066a0c5c1889527025a2a7c005800109de0dbc007804b23b226641f485430086082c03f4001806a005c0068013000e0cd40a981f3025a002c1888317153e269c00081cf13310006001800d1fc20dd40028035001a3f8476e800706220c5c06b9527128a005c00980650062422410089d11f560784091857d138a0002005c311062e2a7c06b9527128a1dfc4b48005001e3f8457e85490016007c7ed400b80060dd2003c087002600340f98017000e2424910913d0bfe002c012845300d218743b18713003a051c2a484f8803b003400780348017001c91089090646002c00e80211b15002e1918017000e44f42ff92211212004c00681f3028e1524011802707ca002c90684bf1351002e25e94690492411400587490279009e91089091f42483405187ff00be3bc2011c0070026051c2a4913d002e))) (q (ReplayFast.packedGroup 3 0x242bf85830a6a2dcc5be920d0a9200540a8813f008243fa004c00302a600340008005040a3f84004807d245500260018007001a07cc00b801300120c5c05085ff006a00147f082050002002c0a38549063e006400784930932125c0308073010a4832007c003001200340028035002e004c00082051fc217fc00383170142002c0a385490c3645043b1400b802a054409f8497252243fa004c007062e00d400b800500c6000400682051fc2054c003801303e62af455d854922e6005403c815100222aca002c003000a00740a98007001a0c5c0509329001200ca002c0030002054c003801700260014005831d062e) (q (ReplayFast.packedGroup 2 0xc12001c003001e00d4006800923b200147f082050002054c003801700261694008831708a6028455f8b710bfe002a008c0030a8617ec70a83170416028455d800b22e5003e004800d000a08140008013002e15fc021858300b60322004c0030002003401a8005040a3f840a98007002607cc00b83170142) (ReplayFast.packedGroup 0 0x35a00a4000800d000a081400480030492016c228813d1fae)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34606 : (runProg 6 (evenMask 217) (s34606,get4 s34606 0) p34606).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H4_R1_H1_R1_H1_R1_H2_R1.H2 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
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
  have Z463 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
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
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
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
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z660 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z666 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z669 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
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
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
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
  have Z864 := (m.sepC 17 (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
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
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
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
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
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
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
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
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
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
  have Z2030 := (m.sepC 39 (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2422 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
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
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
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
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2909 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2912 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2913 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2922 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2924 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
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
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3102 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3104 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3183 := (m.upC 61 0 [60, 29] (by decide))
  have Z3190 := (m.upC 61 0 [57, 29] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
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
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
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
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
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
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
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
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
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
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3997 := (m.poolC true [11, 31] [2] 0 0 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4070 := (m.poolC true [13, 31] [2] 1 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [2] 1 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4305 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4327 := (m.poolC true [26, 37] [4] 0 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4335 := (m.poolC true [26, 42] [4] 0 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4355 := (m.poolC true [26, 52] [4] 0 0 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [2] 1 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4394 := (m.poolC true [28, 47] [2] 1 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4441 := (m.poolC true [31, 47] [2] 0 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4581 := (m.poolC true [41, 59] [2] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4599 := (m.poolC true [42, 49] [4] 0 0 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4611 := (m.poolC true [42, 55] [4] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4709 := (m.poolC true [52, 55] [2] 0 0 (by decide))
  have Z4726 := (m.poolC true [55, 62] [2] 1 0 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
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
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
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
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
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
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 20, 51] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [12, 18, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 30, 51] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [20, 39, 46] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [23, 36, 54] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 36, 54] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h20 h28 h30 h44 h64 h66 h69 h84 h90 h91 h96 h98 h100 h103 h108 h127 h128
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u94 := (R u30 Z1500 30)
  have u34 := (R u98 Z1712 98)
  have u36 := (R u100 Z1818 100)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u30 Z3183 30) 62)
  have u58 := (R u62 (R u30 Z3190 30) 62)
  have u54 := (R u62 (R u30 Z3192 30) 62)
  have u46 := (R u62 (R u30 Z3193 30) 62)
  have u125 := (R u128 (R u126 Z3195 126) 128)
  have u122 := (R u128 (R u126 Z3200 126) 128)
  have u118 := (R u128 (R u126 Z3201 126) 128)
  have u110 := (R u128 (R u126 Z3202 126) 128)
  have good : Claims4 f s34606 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z4447 u96 96),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R (R (R Z914 u66 66) u84 84) u90 90),(R (R Z5325 u90 90) u91 91),(R (R (R Z914 u66 66) u84 84) u90 90),(R (R (R Z914 u66 66) u84 84) u90 90)⟩,⟨(R u100 Z2074 100),Z5860,(R u100 Z2074 100),(R u100 Z2074 100)⟩,⟨(R u57 Z3033 57),Z7598,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u71 Z330 71),Z4775,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u7 Z1132 7),(R Z5403 u90 90),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2332,Z6885,Z2332,Z2332⟩,⟨Z3475,Z7789,Z3475,Z3475⟩⟩,⟨⟨(R Z540 u91 91),(R Z4888 u127 127),(R Z540 u91 91),(R Z540 u91 91)⟩,⟨Z1487,(R Z5517 u96 96),Z1487,Z1487⟩,⟨Z2613,Z7172,Z2613,Z2613⟩,Z3753⟩,⟨⟨(R (R Z704 u94 94) u110 110),(R Z5201 u90 90),(R (R Z704 u94 94) u110 110),(R (R Z704 u94 94) u110 110)⟩,⟨(R u100 Z1793 100),(R Z5641 u96 96),(R u100 Z1793 100),(R u100 Z1793 100)⟩,⟨Z2826,Z7409,Z2826,Z2826⟩,(R Z4059 u90 90)⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4567,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u20 Z976 20),(R (R Z5343 u90 90) u96 96),(R u20 Z976 20),(R u20 Z976 20)⟩,⟨(R u121 Z2128 121),(R Z6738 u28 28),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R (R Z3235 u61 61) u64 64),Z7671,(R (R Z3235 u61 61) u64 64),(R (R Z3235 u61 61) u64 64)⟩⟩,⟨⟨(R u71 Z364 71),(R Z4795 u90 90),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u71 Z1171 71),(R Z5420 u91 91),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2422,Z6905,Z2422,Z2422⟩,Z3551⟩,⟨⟨Z573,(R Z4942 u90 90),Z573,Z573⟩,⟨(R u62 (R u30 Z1520 30) 62),Z5572,(R u62 (R u30 Z1520 30) 62),(R u62 (R u30 Z1520 30) 62)⟩,⟨Z2649,Z7222,Z2649,Z2649⟩,Z3787⟩,⟨⟨(R u71 Z742 71),Z5229,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1871,Z5735,Z1871,Z1871⟩,⟨Z2858,(R Z7448 u28 28),Z2858,Z2858⟩,(R Z4271 u90 90)⟩⟩,⟨⟨⟨Z141,Z4635,Z141,Z141⟩,⟨Z1051,(R Z5371 u90 90),Z1051,Z1051⟩,⟨Z2232,Z6803,Z2232,Z2232⟩,⟨Z3359,Z7716,Z3359,Z3359⟩⟩,⟨⟨(R u65 Z424 65),(R Z4829 u96 96),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1206,(R (R Z5439 u91 91) u96 96),Z1206,Z1206⟩,⟨(R u44 Z2461 44),(R Z6961 u28 28),(R u44 Z2461 44),(R u44 Z2461 44)⟩,Z3620⟩,⟨⟨Z620,(R Z4964 u91 91),Z620,Z620⟩,⟨(R u30 Z1609 30),(R Z5609 u96 96),(R u30 Z1609 30),(R u30 Z1609 30)⟩,⟨Z2671,Z7258,Z2671,Z2671⟩,Z3831⟩,⟨⟨Z785,Z5270,Z785,Z785⟩,⟨(R (R (R Z1945 u34 34) u46 46) u54 54),Z5774,(R (R (R Z1945 u34 34) u46 46) u54 54),(R (R (R Z1945 u34 34) u46 46) u54 54)⟩,⟨(R u128 Z2909 128),Z7498,(R u128 Z2909 128),(R u128 Z2909 128)⟩,(R (R Z4319 u91 91) u96 96)⟩⟩,⟨⟨⟨Z288,Z4734,Z288,Z288⟩,⟨(R u30 Z1081 30),(R Z5387 u90 90),(R u30 Z1081 30),(R u30 Z1081 30)⟩,⟨(R u44 Z2254 44),(R Z6839 u28 28),(R u44 Z2254 44),(R u44 Z2254 44)⟩,⟨Z3422,(R Z7754 u28 28),Z3422,Z3422⟩⟩,⟨⟨Z473,Z4865,Z473,Z473⟩,⟨(R (R Z1312 u28 28) u58 58),(R Z5492 u91 91),(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨(R u121 Z2542 121),Z7059,(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3692⟩,⟨⟨Z652,Z5014,Z652,Z652⟩,⟨(R u100 (R u98 Z1739 98) 100),(R Z5625 u96 96),(R u100 (R u98 Z1739 98) 100),(R u100 (R u98 Z1739 98) 100)⟩,⟨(R Z2714 u84 84),Z7327,(R Z2714 u84 84),(R Z2714 u84 84)⟩,Z3881⟩,⟨⟨(R u65 Z843 65),(R Z5302 u127 127),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u7 Z1996 7),(R Z5816 u127 127),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z7559,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩,Z4394⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),(R Z4458 u96 96),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u20 Z922 20),(R Z5330 u90 90),(R u20 Z922 20),(R u20 Z922 20)⟩,⟨Z2083,(R Z5867 u127 127),Z2083,Z2083⟩,⟨(R u121 Z3058 121),Z7615,(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨(R u7 Z336 7),Z4780,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u7 Z1141 7),(R (R Z5407 u90 90) u127 127),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R (R Z2342 u110 110) u125 125),Z6889,(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩,⟨Z3509,Z7825,Z3509,Z3509⟩⟩,⟨⟨(R Z545 u91 91),(R Z4921 u90 90),(R Z545 u91 91),(R Z545 u91 91)⟩,⟨(R (R Z1497 u94 94) u125 125),Z5532,(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,⟨Z2632,Z7193,Z2632,Z2632⟩,Z3758⟩,⟨⟨(R u7 Z713 7),(R Z5205 u90 90),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R Z1817 u103 103),(R Z5645 u96 96),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨Z2832,Z7420,Z2832,Z2832⟩,Z4082⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4587 u127 127),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u20 Z983 20),(R (R Z5347 u90 90) u96 96),(R u20 Z983 20),(R u20 Z983 20)⟩,⟨(R u98 Z2171 98),Z6774,(R u98 Z2171 98),(R u98 Z2171 98)⟩,⟨(R u128 (R (R Z3315 u96 96) u127 127) 128),Z7680,(R u128 (R (R Z3315 u96 96) u127 127) 128),(R u128 (R (R Z3315 u96 96) u127 127) 128)⟩⟩,⟨⟨(R u71 Z368 71),(R (R Z4800 u91 91) u96 96),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1182,(R Z5424 u91 91),Z1182,Z1182⟩,⟨Z2427,(R Z6922 u28 28),Z2427,Z2427⟩,Z3569⟩,⟨⟨Z578,(R Z4946 u90 90),Z578,Z578⟩,⟨Z1558,(R Z5586 u127 127),Z1558,Z1558⟩,⟨Z2657,(R Z7238 u28 28),Z2657,Z2657⟩,Z3805⟩,⟨⟨(R u71 Z749 71),(R Z5236 u96 96),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1897,Z5754,Z1897,Z1897⟩,⟨(R (R Z2875 u103 103) u127 127),Z7456,(R (R Z2875 u103 103) u127 127),(R (R Z2875 u103 103) u127 127)⟩,(R Z4279 u90 90)⟩⟩,⟨⟨⟨(R u100 Z185 100),Z4659,(R u100 Z185 100),(R u100 Z185 100)⟩,⟨Z1058,(R Z5375 u90 90),Z1058,Z1058⟩,⟨(R Z2236 u108 108),(R Z6808 u28 28),(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨Z3378,Z7731,Z3378,Z3378⟩⟩,⟨⟨(R u65 Z431 65),(R Z4833 u96 96),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R (R Z1230 u84 84) u96 96),(R Z5454 u91 91),(R (R Z1230 u84 84) u96 96),(R (R Z1230 u84 84) u96 96)⟩,⟨(R u128 Z2488 128),(R Z6982 u28 28),(R u128 Z2488 128),(R u128 Z2488 128)⟩,Z3647⟩,⟨⟨Z628,(R Z4978 u127 127),Z628,Z628⟩,⟨Z1659,(R Z5613 u96 96),Z1659,Z1659⟩,⟨(R u20 Z2679 20),Z7276,(R u20 Z2679 20),(R u20 Z2679 20)⟩,Z3839⟩,⟨⟨Z799,Z5277,Z799,Z799⟩,⟨Z1954,Z5786,Z1954,Z1954⟩,⟨(R u128 Z2913 128),Z7517,(R u128 Z2913 128),(R u128 Z2913 128)⟩,(R Z4343 u91 91)⟩⟩,⟨⟨⟨(R (R Z295 u66 66) u69 69),Z4740,(R (R Z295 u66 66) u69 69),(R (R Z295 u66 66) u69 69)⟩,⟨Z1088,(R Z5391 u90 90),Z1088,Z1088⟩,⟨(R u44 (R Z2263 u36 36) 44),(R Z6846 u28 28),(R u44 (R Z2263 u36 36) 44),(R u44 (R Z2263 u36 36) 44)⟩,⟨Z3428,(R Z7761 u28 28),Z3428,Z3428⟩⟩,⟨⟨(R (R Z490 u66 66) u90 90),Z4869,(R (R Z490 u66 66) u90 90),(R (R Z490 u66 66) u90 90)⟩,⟨(R Z1365 u28 28),(R Z5500 u91 91),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R u121 Z2550 121),Z7077,(R u121 Z2550 121),(R u121 Z2550 121)⟩,Z3713⟩,⟨⟨(R u30 Z660 30),Z5022,(R u30 Z660 30),(R u30 Z660 30)⟩,⟨(R u98 Z1744 98),(R Z5629 u96 96),(R u98 Z1744 98),(R u98 Z1744 98)⟩,⟨(R (R Z2741 u54 54) u61 61),Z7348,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩,Z3885⟩,⟨⟨(R u65 Z851 65),(R Z5311 u127 127),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z2044,Z5844,Z2044,Z2044⟩,⟨(R u121 Z2961 121),(R Z7568 u28 28),(R u121 Z2961 121),(R u121 Z2961 121)⟩,Z4414⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R (R Z4466 u96 96) u127 127),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R (R Z964 u84 84) u91 91),(R Z5334 u90 90),(R (R Z964 u84 84) u91 91),(R (R Z964 u84 84) u91 91)⟩,⟨(R u121 Z2112 121),(R Z5871 u127 127),(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u128 Z3102 128),Z7630,(R u128 Z3102 128),(R u128 Z3102 128)⟩⟩,⟨⟨(R u7 Z340 7),(R (R Z4786 u90 90) u96 96),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u7 Z1148 7),(R (R Z5411 u90 90) u127 127),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R Z2347 u125 125),Z6894,(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3519,Z7846,Z3519,Z3519⟩⟩,⟨⟨(R u44 Z550 44),Z4928,(R u44 Z550 44),(R u44 Z550 44)⟩,⟨(R u62 (R u30 Z1507 30) 62),Z5549,(R u62 (R u30 Z1507 30) 62),(R u62 (R u30 Z1507 30) 62)⟩,⟨Z2640,Z7200,Z2640,Z2640⟩,Z3775⟩,⟨⟨(R u7 Z720 7),(R (R Z5209 u91 91) u96 96),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u100 Z1850 100),(R (R Z5649 u96 96) u127 127),(R u100 Z1850 100),(R u100 Z1850 100)⟩,⟨Z2838,Z7437,Z2838,Z2838⟩,(R Z4203 u96 96)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4599,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R (R u20 Z994 20) u28 28),(R (R (R Z5351 u90 90) u96 96) u127 127),(R (R u20 Z994 20) u28 28),(R (R u20 Z994 20) u28 28)⟩,⟨(R u44 Z2194 44),Z6784,(R u44 Z2194 44),(R u44 Z2194 44)⟩,⟨Z3328,(R Z7694 u28 28),Z3328,Z3328⟩⟩,⟨⟨Z387,(R Z4811 u91 91),Z387,Z387⟩,⟨(R u20 Z1189 20),(R Z5429 u91 91),(R u20 Z1189 20),(R u20 Z1189 20)⟩,⟨Z2440,Z6927,Z2440,Z2440⟩,Z3575⟩,⟨⟨Z586,(R Z4950 u90 90),Z586,Z586⟩,⟨Z1574,(R Z5601 u96 96),Z1574,Z1574⟩,⟨Z2662,Z7246,Z2662,Z2662⟩,Z3823⟩,⟨⟨Z770,(R Z5240 u96 96),Z770,Z770⟩,⟨Z1914,Z5759,Z1914,Z1914⟩,⟨Z2884,Z7480,Z2884,Z2884⟩,(R Z4291 u90 90)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4671 u127 127),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R Z1070 u69 69),(R Z5379 u90 90),(R Z1070 u69 69),(R Z1070 u69 69)⟩,⟨(R Z2240 u108 108),Z6816,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨Z3385,(R Z7738 u28 28),Z3385,Z3385⟩⟩,⟨⟨Z453,Z4850,Z453,Z453⟩,⟨(R (R Z1234 u84 84) u96 96),(R Z5471 u91 91),(R (R Z1234 u84 84) u96 96),(R (R Z1234 u84 84) u96 96)⟩,⟨(R (R Z2502 u108 108) u110 110),(R Z6998 u28 28),(R (R Z2502 u108 108) u110 110),(R (R Z2502 u108 108) u110 110)⟩,Z3670⟩,⟨⟨Z635,(R Z4983 u96 96),Z635,Z635⟩,⟨(R u98 (R u65 Z1692 65) 98),(R Z5617 u96 96),(R u98 (R u65 Z1692 65) 98),(R u98 (R u65 Z1692 65) 98)⟩,⟨Z2694,Z7285,Z2694,Z2694⟩,Z3860⟩,⟨⟨(R Z807 u96 96),Z5281,(R Z807 u96 96),(R Z807 u96 96)⟩,⟨(R u7 Z1981 7),Z5797,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u128 Z2924 128),(R Z7524 u28 28),(R u128 Z2924 128),(R u128 Z2924 128)⟩,(R Z4359 u91 91)⟩⟩,⟨⟨⟨(R u7 Z315 7),Z4745,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1108,(R Z5395 u90 90),Z1108,Z1108⟩,⟨(R u44 (R Z2268 u36 36) 44),Z6854,(R u44 (R Z2268 u36 36) 44),(R u44 (R Z2268 u36 36) 44)⟩,⟨Z3445,(R Z7768 u28 28),Z3445,Z3445⟩⟩,⟨⟨Z514,Z4874,Z514,Z514⟩,⟨(R (R (R Z1443 u90 90) u91 91) u96 96),(R (R Z5508 u91 91) u127 127),(R (R (R Z1443 u90 90) u91 91) u96 96),(R (R (R Z1443 u90 90) u91 91) u96 96)⟩,⟨(R (R (R Z2581 u34 34) u54 54) u58 58),Z7126,(R (R (R Z2581 u34 34) u54 54) u58 58),(R (R (R Z2581 u34 34) u54 54) u58 58)⟩,Z3732⟩,⟨⟨Z679,Z5048,Z679,Z679⟩,⟨(R u100 (R u98 Z1752 98) 100),(R Z5633 u96 96),(R u100 (R u98 Z1752 98) 100),(R u100 (R u98 Z1752 98) 100)⟩,⟨Z2758,(R Z7359 u28 28),Z2758,Z2758⟩,(R Z3997 u96 96)⟩,⟨⟨Z859,(R (R Z5317 u90 90) u91 91),Z859,Z859⟩,⟨(R Z2055 u36 36),(R Z5851 u127 127),(R Z2055 u36 36),(R Z2055 u36 36)⟩,⟨Z3018,Z7586,Z3018,Z3018⟩,(R Z4431 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4543,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z969 u91 91),(R Z5338 u90 90),(R Z969 u91 91),(R Z969 u91 91)⟩,⟨(R u121 Z2121 121),Z6718,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨Z3231,(R Z7645 u28 28),Z3231,Z3231⟩⟩,⟨⟨(R u7 Z344 7),(R Z4791 u90 90),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u71 Z1163 71),(R Z5415 u90 90),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2407,Z6899,Z2407,Z2407⟩,Z3525⟩,⟨⟨Z557,(R (R Z4937 u90 90) u91 91),Z557,Z557⟩,⟨(R u62 (R u30 Z1515 30) 62),(R Z5558 u127 127),(R u62 (R u30 Z1515 30) 62),(R u62 (R u30 Z1515 30) 62)⟩,⟨Z2645,Z7212,Z2645,Z2645⟩,Z3782⟩,⟨⟨(R u71 Z733 71),(R (R Z5221 u91 91) u127 127),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u100 (R u98 Z1857 98) 100),Z5712,(R u100 (R u98 Z1857 98) 100),(R u100 (R u98 Z1857 98) 100)⟩,⟨Z2850,Z7443,Z2850,Z2850⟩,(R Z4258 u90 90)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4618 u127 127),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1044,(R Z5367 u90 90),Z1044,Z1044⟩,⟨Z2207,Z6794,Z2207,Z2207⟩,⟨Z3351,Z7700,Z3351,Z3351⟩⟩,⟨⟨(R u65 Z415 65),Z4819,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1197,(R (R Z5435 u91 91) u96 96),Z1197,Z1197⟩,⟨(R (R Z2452 u103 103) u127 127),Z6937,(R (R Z2452 u103 103) u127 127),(R (R Z2452 u103 103) u127 127)⟩,Z3611⟩,⟨⟨(R Z596 u108 108),(R Z4956 u91 91),(R Z596 u108 108),(R Z596 u108 108)⟩,⟨(R (R Z1603 u96 96) u127 127),(R Z5605 u96 96),(R (R Z1603 u96 96) u127 127),(R (R Z1603 u96 96) u127 127)⟩,⟨Z2666,(R Z7252 u28 28),Z2666,Z2666⟩,Z3827⟩,⟨⟨Z779,(R Z5244 u96 96),Z779,Z779⟩,⟨(R Z1922 u69 69),Z5769,(R Z1922 u69 69),(R Z1922 u69 69)⟩,⟨(R (R Z2899 u54 54) u64 64),Z7488,(R (R Z2899 u54 54) u64 64),(R (R Z2899 u54 54) u64 64)⟩,(R Z4306 u90 90)⟩⟩,⟨⟨⟨Z269,Z4709,Z269,Z269⟩,⟨Z1076,(R Z5383 u90 90),Z1076,Z1076⟩,⟨(R u44 Z2246 44),Z6830,(R u44 Z2246 44),(R u44 Z2246 44)⟩,⟨Z3412,(R Z7749 u28 28),Z3412,Z3412⟩⟩,⟨⟨Z462,Z4859,Z462,Z462⟩,⟨(R u121 Z1279 121),(R Z5479 u91 91),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u57 Z2518 57),Z7024,(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3677⟩,⟨⟨Z644,(R Z4987 u96 96),Z644,Z644⟩,⟨(R u65 Z1700 65),(R Z5621 u96 96),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u100 Z2700 100),(R Z7297 u28 28),(R u100 Z2700 100),(R u100 Z2700 100)⟩,Z3866⟩,⟨⟨Z811,Z5289,Z811,Z811⟩,⟨(R u7 Z1990 7),Z5802,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u57 Z2941 57),(R Z7530 u28 28),(R u57 Z2941 57),(R u57 Z2941 57)⟩,Z4379⟩⟩,⟨⟨⟨(R u71 Z320 71),(R Z4768 u90 90),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R (R Z1126 u94 94) u118 118),(R Z5399 u90 90),(R (R Z1126 u94 94) u118 118),(R (R Z1126 u94 94) u118 118)⟩,⟨(R (R Z2316 u46 46) u61 61),Z6876,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3469,Z7781,Z3469,Z3469⟩⟩,⟨⟨Z519,Z4883,Z519,Z519⟩,⟨Z1447,(R Z5513 u96 96),Z1447,Z1447⟩,⟨(R (R (R Z2586 u34 34) u54 54) u58 58),Z7140,(R (R (R Z2586 u34 34) u54 54) u58 58),(R (R (R Z2586 u34 34) u54 54) u58 58)⟩,Z3738⟩,⟨⟨(R Z699 u94 94),(R Z5197 u90 90),(R Z699 u94 94),(R Z699 u94 94)⟩,⟨(R Z1787 u36 36),(R (R Z5637 u96 96) u127 127),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R (R Z2767 u118 118) u125 125),Z7389,(R (R Z2767 u118 118) u125 125),(R (R Z2767 u118 118) u125 125)⟩,Z4023⟩,⟨⟨(R u20 Z879 20),(R (R Z5321 u90 90) u91 91),(R u20 Z879 20),(R u20 Z879 20)⟩,⟨(R u100 Z2069 100),Z5855,(R u100 Z2069 100),(R u100 Z2069 100)⟩,⟨(R u57 Z3022 57),(R Z7592 u28 28),(R u57 Z3022 57),(R u57 Z3022 57)⟩,(R Z4441 u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4450 u96 96),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R (R Z915 u66 66) u90 90),(R (R (R Z5326 u90 90) u91 91) u127 127),(R (R Z915 u66 66) u90 90),(R (R Z915 u66 66) u90 90)⟩,⟨(R u100 Z2075 100),(R Z5861 u127 127),(R u100 Z2075 100),(R u100 Z2075 100)⟩,⟨(R u57 Z3034 57),Z7600,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R (R u71 (R Z333 u69 69) 71) u103 103),Z4777,(R (R u71 (R Z333 u69 69) 71) u103 103),(R (R u71 (R Z333 u69 69) 71) u103 103)⟩,⟨(R u7 Z1135 7),(R Z5404 u90 90),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2334,Z6886,Z2334,Z2334⟩,⟨Z3501,Z7794,Z3501,Z3501⟩⟩,⟨⟨Z541,Z4889,Z541,Z541⟩,⟨Z1490,(R Z5518 u96 96),Z1490,Z1490⟩,⟨Z2619,(R Z7178 u28 28),Z2619,Z2619⟩,Z3754⟩,⟨⟨Z705,(R Z5202 u90 90),Z705,Z705⟩,⟨(R u100 Z1794 100),(R (R Z5642 u96 96) u127 127),(R u100 Z1794 100),(R u100 Z1794 100)⟩,⟨Z2827,Z7412,Z2827,Z2827⟩,(R Z4070 u96 96)⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4581,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u20 Z977 20),(R (R Z5344 u90 90) u96 96),(R u20 Z977 20),(R u20 Z977 20)⟩,⟨Z2131,(R Z6754 u28 28),Z2131,Z2131⟩,⟨(R u128 (R u126 Z3301 126) 128),Z7675,(R u128 (R u126 Z3301 126) 128),(R u128 (R u126 Z3301 126) 128)⟩⟩,⟨⟨(R u71 Z365 71),(R Z4796 u90 90),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u71 Z1172 71),(R Z5421 u91 91),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2423,Z6906,Z2423,Z2423⟩,Z3564⟩,⟨⟨Z574,(R Z4943 u90 90),Z574,Z574⟩,⟨Z1553,Z5574,Z1553,Z1553⟩,⟨Z2651,Z7224,Z2651,Z2651⟩,Z3789⟩,⟨⟨(R u71 Z745 71),Z5230,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1879,Z5750,Z1879,Z1879⟩,⟨Z2864,(R Z7450 u28 28),Z2864,Z2864⟩,(R Z4274 u90 90)⟩⟩,⟨⟨⟨(R u20 Z153 20),Z4639,(R u20 Z153 20),(R u20 Z153 20)⟩,⟨Z1053,(R (R Z5372 u90 90) u127 127),Z1053,Z1053⟩,⟨Z2233,Z6804,Z2233,Z2233⟩,⟨Z3372,Z7722,Z3372,Z3372⟩⟩,⟨⟨(R u65 Z427 65),(R Z4830 u96 96),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1212,(R (R Z5440 u91 91) u96 96),Z1212,Z1212⟩,⟨Z2463,Z6969,Z2463,Z2463⟩,Z3642⟩,⟨⟨Z621,(R (R Z4965 u91 91) u127 127),Z621,Z621⟩,⟨Z1614,(R Z5610 u96 96),Z1614,Z1614⟩,⟨(R u20 Z2673 20),Z7260,(R u20 Z2673 20),(R u20 Z2673 20)⟩,Z3833⟩,⟨⟨Z788,Z5273,Z788,Z788⟩,⟨(R (R Z1948 u46 46) u54 54),Z5777,(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,⟨Z2910,Z7499,Z2910,Z2910⟩,(R Z4327 u91 91)⟩⟩,⟨⟨⟨Z289,(R Z4735 u90 90),Z289,Z289⟩,⟨Z1082,(R Z5388 u90 90),Z1082,Z1082⟩,⟨(R u44 Z2255 44),(R Z6841 u28 28),(R u44 Z2255 44),(R u44 Z2255 44)⟩,⟨Z3424,(R Z7756 u28 28),Z3424,Z3424⟩⟩,⟨⟨Z479,Z4866,Z479,Z479⟩,⟨Z1358,(R (R Z5493 u91 91) u127 127),Z1358,Z1358⟩,⟨(R u121 Z2544 121),Z7063,(R u121 Z2544 121),(R u121 Z2544 121)⟩,Z3696⟩,⟨⟨Z653,Z5015,Z653,Z653⟩,⟨(R u100 (R u98 Z1740 98) 100),(R Z5626 u96 96),(R u100 (R u98 Z1740 98) 100),(R u100 (R u98 Z1740 98) 100)⟩,⟨Z2719,Z7338,Z2719,Z2719⟩,Z3882⟩,⟨⟨(R u65 Z845 65),Z5304,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u7 Z1997 7),Z5821,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u121 Z2955 121),Z7560,(R u121 Z2955 121),(R u121 Z2955 121)⟩,Z4399⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R Z4459 u96 96),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u20 Z926 20),(R Z5331 u90 90),(R u20 Z926 20),(R u20 Z926 20)⟩,⟨(R u57 Z2086 57),(R Z5868 u127 127),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R (R Z3069 u91 91) u127 127),Z7622,(R (R Z3069 u91 91) u127 127),(R (R Z3069 u91 91) u127 127)⟩⟩,⟨⟨(R u7 Z337 7),(R Z4783 u127 127),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u7 Z1143 7),(R Z5408 u90 90),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R (R Z2344 u110 110) u125 125),Z6890,(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩,⟨Z3512,Z7830,Z3512,Z3512⟩⟩,⟨⟨Z546,Z4923,Z546,Z546⟩,⟨(R (R Z1498 u94 94) u125 125),Z5542,(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,⟨Z2634,Z7195,Z2634,Z2634⟩,Z3759⟩,⟨⟨(R u7 Z714 7),(R Z5206 u90 90),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u100 (R u98 Z1845 98) 100),(R (R Z5646 u96 96) u127 127),(R u100 (R u98 Z1845 98) 100),(R u100 (R u98 Z1845 98) 100)⟩,⟨Z2833,Z7421,Z2833,Z2833⟩,Z4086⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4590,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u20 Z986 20),(R (R Z5348 u90 90) u96 96),(R u20 Z986 20),(R u20 Z986 20)⟩,⟨(R (R (R Z2185 u108 108) u110 110) u122 122),Z6779,(R (R (R Z2185 u108 108) u110 110) u122 122),(R (R (R Z2185 u108 108) u110 110) u122 122)⟩,⟨Z3319,(R Z7688 u28 28),Z3319,Z3319⟩⟩,⟨⟨(R u71 Z369 71),(R Z4803 u91 91),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R u20 Z1183 20),(R Z5425 u91 91),(R u20 Z1183 20),(R u20 Z1183 20)⟩,⟨Z2428,Z6923,Z2428,Z2428⟩,Z3570⟩,⟨⟨Z580,(R Z4947 u90 90),Z580,Z580⟩,⟨Z1560,(R Z5598 u96 96),Z1560,Z1560⟩,⟨Z2658,Z7241,Z2658,Z2658⟩,Z3806⟩,⟨⟨(R u71 Z751 71),(R Z5237 u96 96),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1902,Z5755,Z1902,Z1902⟩,⟨(R (R Z2876 u103 103) u127 127),Z7458,(R (R Z2876 u103 103) u127 127),(R (R Z2876 u103 103) u127 127)⟩,(R Z4283 u90 90)⟩⟩,⟨⟨⟨(R (R Z188 u66 66) u84 84),Z4663,(R (R Z188 u66 66) u84 84),(R (R Z188 u66 66) u84 84)⟩,⟨Z1062,(R Z5376 u90 90),Z1062,Z1062⟩,⟨(R Z2237 u108 108),Z6809,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨Z3380,(R Z7734 u28 28),Z3380,Z3380⟩⟩,⟨⟨Z436,(R Z4834 u96 96),Z436,Z436⟩,⟨(R Z1231 u84 84),(R Z5462 u91 91),(R Z1231 u84 84),(R Z1231 u84 84)⟩,⟨Z2489,(R Z6992 u28 28),Z2489,Z2489⟩,Z3649⟩,⟨⟨Z629,(R Z4980 u96 96),Z629,Z629⟩,⟨(R u1 Z1672 1),(R Z5614 u96 96),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u20 Z2681 20),Z7277,(R u20 Z2681 20),(R u20 Z2681 20)⟩,Z3854⟩,⟨⟨Z802,Z5278,Z802,Z802⟩,⟨(R u98 Z1957 98),(R Z5788 u127 127),(R u98 Z1957 98),(R u98 Z1957 98)⟩,⟨Z2914,Z7519,Z2914,Z2914⟩,(R Z4350 u91 91)⟩⟩,⟨⟨⟨(R (R Z296 u66 66) u69 69),Z4742,(R (R Z296 u66 66) u69 69),(R (R Z296 u66 66) u69 69)⟩,⟨(R u30 Z1090 30),(R Z5392 u90 90),(R u30 Z1090 30),(R u30 Z1090 30)⟩,⟨(R u44 (R Z2264 u36 36) 44),(R Z6847 u28 28),(R u44 (R Z2264 u36 36) 44),(R u44 (R Z2264 u36 36) 44)⟩,⟨Z3430,(R Z7762 u28 28),Z3430,Z3430⟩⟩,⟨⟨(R (R Z491 u66 66) u90 90),Z4870,(R (R Z491 u66 66) u90 90),(R (R Z491 u66 66) u90 90)⟩,⟨Z1367,(R (R Z5502 u91 91) u127 127),Z1367,Z1367⟩,⟨(R u121 Z2551 121),(R Z7097 u28 28),(R u121 Z2551 121),(R u121 Z2551 121)⟩,Z3725⟩,⟨⟨Z663,Z5036,Z663,Z663⟩,⟨(R u98 Z1746 98),(R Z5630 u96 96),(R u98 Z1746 98),(R u98 Z1746 98)⟩,⟨(R (R Z2743 u54 54) u61 61),(R Z7353 u28 28),(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩,Z3886⟩,⟨⟨(R u65 Z853 65),(R (R Z5313 u90 90) u91 91),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z2046,(R Z5846 u127 127),Z2046,Z2046⟩,⟨(R u121 Z2962 121),(R Z7578 u28 28),(R u121 Z2962 121),(R u121 Z2962 121)⟩,(R Z4418 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z4467 u96 96) u127 127),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R Z966 u84 84),(R Z5335 u90 90),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u121 Z2115 121),(R Z5872 u127 127),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u128 Z3104 128),Z7631,(R u128 Z3104 128),(R u128 Z3104 128)⟩⟩,⟨⟨(R u7 Z341 7),(R Z4788 u90 90),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u7 Z1149 7),(R Z5412 u90 90),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2401,Z6895,Z2401,Z2401⟩,⟨Z3521,Z7847,Z3521,Z3521⟩⟩,⟨⟨Z551,Z4930,Z551,Z551⟩,⟨(R u62 (R u30 Z1509 30) 62),(R Z5550 u127 127),(R u62 (R u30 Z1509 30) 62),(R u62 (R u30 Z1509 30) 62)⟩,⟨Z2642,Z7203,Z2642,Z2642⟩,Z3776⟩,⟨⟨(R u7 Z722 7),(R Z5214 u91 91),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u100 Z1851 100),(R Z5650 u96 96),(R u100 Z1851 100),(R u100 Z1851 100)⟩,⟨Z2839,Z7439,Z2839,Z2839⟩,Z4231⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4607,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R (R u20 Z995 20) u28 28),(R Z5363 u90 90),(R (R u20 Z995 20) u28 28),(R (R u20 Z995 20) u28 28)⟩,⟨(R u44 Z2196 44),Z6788,(R u44 Z2196 44),(R u44 Z2196 44)⟩,⟨Z3333,(R Z7695 u28 28),Z3333,Z3333⟩⟩,⟨⟨(R u1 Z389 1),(R Z4813 u96 96),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1191,(R (R Z5432 u91 91) u96 96),Z1191,Z1191⟩,⟨(R (R Z2448 u103 103) u127 127),Z6929,(R (R Z2448 u103 103) u127 127),(R (R Z2448 u103 103) u127 127)⟩,Z3577⟩,⟨⟨Z589,(R (R Z4951 u90 90) u127 127),Z589,Z589⟩,⟨(R (R Z1600 u91 91) u96 96),(R Z5602 u96 96),(R (R Z1600 u91 91) u96 96),(R (R Z1600 u91 91) u96 96)⟩,⟨Z2663,(R Z7248 u28 28),Z2663,Z2663⟩,Z3824⟩,⟨⟨Z771,(R Z5241 u96 96),Z771,Z771⟩,⟨(R (R Z1919 u69 69) u103 103),(R Z5760 u127 127),(R (R Z1919 u69 69) u103 103),(R (R Z1919 u69 69) u103 103)⟩,⟨Z2885,Z7481,Z2885,Z2885⟩,(R Z4294 u90 90)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z4686,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R Z1072 u69 69),(R Z5380 u90 90),(R Z1072 u69 69),(R Z1072 u69 69)⟩,⟨Z2241,Z6817,Z2241,Z2241⟩,⟨Z3386,(R Z7739 u28 28),Z3386,Z3386⟩⟩,⟨⟨Z456,Z4853,Z456,Z456⟩,⟨Z1235,(R (R Z5472 u91 91) u127 127),Z1235,Z1235⟩,⟨Z2507,(R Z6999 u28 28),Z2507,Z2507⟩,Z3671⟩,⟨⟨Z637,(R Z4984 u96 96),Z637,Z637⟩,⟨(R u98 (R u65 Z1694 65) 98),(R Z5618 u96 96),(R u98 (R u65 Z1694 65) 98),(R u98 (R u65 Z1694 65) 98)⟩,⟨(R u100 Z2695 100),Z7290,(R u100 Z2695 100),(R u100 Z2695 100)⟩,Z3861⟩,⟨⟨(R Z808 u96 96),Z5282,(R Z808 u96 96),(R Z808 u96 96)⟩,⟨(R u7 Z1984 7),Z5799,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R Z2927 u118 118),(R Z7526 u28 28),(R Z2927 u118 118),(R Z2927 u118 118)⟩,(R (R Z4366 u91 91) u127 127)⟩⟩,⟨⟨⟨(R u7 Z316 7),Z4746,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1114,(R (R Z5396 u90 90) u127 127),Z1114,Z1114⟩,⟨Z2295,Z6866,Z2295,Z2295⟩,⟨Z3446,Z7777,Z3446,Z3446⟩⟩,⟨⟨Z515,(R Z4875 u127 127),Z515,Z515⟩,⟨(R (R (R Z1444 u84 84) u90 90) u91 91),(R Z5510 u96 96),(R (R (R Z1444 u84 84) u90 90) u91 91),(R (R (R Z1444 u84 84) u90 90) u91 91)⟩,⟨(R (R Z2582 u54 54) u58 58),(R Z7128 u28 28),(R (R Z2582 u54 54) u58 58),(R (R Z2582 u54 54) u58 58)⟩,Z3733⟩,⟨⟨Z680,(R (R Z5193 u90 90) u91 91),Z680,Z680⟩,⟨(R u98 Z1755 98),(R Z5634 u96 96),(R u98 Z1755 98),(R u98 Z1755 98)⟩,⟨Z2761,Z7365,Z2761,Z2761⟩,(R Z3998 u96 96)⟩,⟨⟨Z864,(R (R Z5318 u90 90) u91 91),Z864,Z864⟩,⟨(R Z2056 u36 36),(R Z5852 u127 127),(R Z2056 u36 36),(R Z2056 u36 36)⟩,⟨(R u57 Z3019 57),(R Z7588 u28 28),(R u57 Z3019 57),(R u57 Z3019 57)⟩,(R Z4434 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4551 u127 127),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u20 Z971 20),(R (R Z5339 u90 90) u127 127),(R u20 Z971 20),(R u20 Z971 20)⟩,⟨(R u121 Z2123 121),Z6719,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R (R Z3232 u61 61) u64 64),(R Z7647 u28 28),(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨(R u71 Z361 71),(R Z4792 u90 90),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u71 Z1165 71),(R (R Z5416 u90 90) u127 127),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2413,Z6900,Z2413,Z2413⟩,Z3545⟩,⟨⟨(R u44 Z559 44),(R Z4938 u90 90),(R u44 Z559 44),(R u44 Z559 44)⟩,⟨(R u62 (R u30 Z1516 30) 62),Z5561,(R u62 (R u30 Z1516 30) 62),(R u62 (R u30 Z1516 30) 62)⟩,⟨Z2646,Z7213,Z2646,Z2646⟩,Z3783⟩,⟨⟨(R u71 Z736 71),(R Z5222 u96 96),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u100 (R u98 Z1860 98) 100),Z5714,(R u100 (R u98 Z1860 98) 100),(R u100 (R u98 Z1860 98) 100)⟩,⟨Z2851,(R Z7444 u28 28),Z2851,Z2851⟩,(R Z4259 u90 90)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4619 u127 127),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1046,(R Z5368 u90 90),Z1046,Z1046⟩,⟨Z2226,Z6795,Z2226,Z2226⟩,⟨Z3352,Z7702,Z3352,Z3352⟩⟩,⟨⟨(R u65 Z418 65),Z4821,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u20 Z1200 20),(R (R Z5436 u91 91) u96 96),(R u20 Z1200 20),(R u20 Z1200 20)⟩,⟨(R (R Z2453 u103 103) u127 127),Z6941,(R (R Z2453 u103 103) u127 127),(R (R Z2453 u103 103) u127 127)⟩,Z3613⟩,⟨⟨(R Z597 u108 108),(R Z4957 u91 91),(R Z597 u108 108),(R Z597 u108 108)⟩,⟨(R (R (R Z1604 u91 91) u96 96) u127 127),(R Z5606 u96 96),(R (R (R Z1604 u91 91) u96 96) u127 127),(R (R (R Z1604 u91 91) u96 96) u127 127)⟩,⟨Z2667,(R Z7254 u28 28),Z2667,Z2667⟩,Z3828⟩,⟨⟨Z780,(R Z5245 u96 96),Z780,Z780⟩,⟨(R (R Z1923 u69 69) u103 103),Z5771,(R (R Z1923 u69 69) u103 103),(R (R Z1923 u69 69) u103 103)⟩,⟨(R (R Z2900 u54 54) u64 64),Z7490,(R (R Z2900 u54 54) u64 64),(R (R Z2900 u54 54) u64 64)⟩,(R Z4307 u90 90)⟩⟩,⟨⟨⟨Z270,(R Z4726 u127 127),Z270,Z270⟩,⟨Z1077,(R Z5384 u90 90),Z1077,Z1077⟩,⟨(R u44 Z2248 44),Z6834,(R u44 Z2248 44),(R u44 Z2248 44)⟩,⟨Z3413,(R Z7751 u28 28),Z3413,Z3413⟩⟩,⟨⟨Z463,Z4861,Z463,Z463⟩,⟨(R u121 Z1280 121),(R (R Z5480 u91 91) u127 127),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u121 Z2535 121),Z7026,(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3689⟩,⟨⟨(R Z646 u69 69),(R Z4988 u96 96),(R Z646 u69 69),(R Z646 u69 69)⟩,⟨(R u65 Z1701 65),(R Z5622 u96 96),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u100 Z2704 100),Z7298,(R u100 Z2704 100),(R u100 Z2704 100)⟩,Z3868⟩,⟨⟨(R u1 Z817 1),Z5292,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u7 Z1992 7),Z5811,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u57 Z2945 57),Z7534,(R u57 Z2945 57),(R u57 Z2945 57)⟩,Z4382⟩⟩,⟨⟨⟨(R u71 Z321 71),Z4770,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R (R Z1127 u94 94) u118 118),(R Z5400 u90 90),(R (R Z1127 u94 94) u118 118),(R (R Z1127 u94 94) u118 118)⟩,⟨(R (R Z2318 u46 46) u61 61),Z6881,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3470,Z7782,Z3470,Z3470⟩⟩,⟨⟨Z520,Z4884,Z520,Z520⟩,⟨Z1461,(R Z5514 u96 96),Z1461,Z1461⟩,⟨(R u98 Z2596 98),Z7143,(R u98 Z2596 98),(R u98 Z2596 98)⟩,Z3739⟩,⟨⟨(R (R Z701 u94 94) u110 110),(R Z5198 u90 90),(R (R Z701 u94 94) u110 110),(R (R Z701 u94 94) u110 110)⟩,⟨(R Z1788 u36 36),(R Z5638 u96 96),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R (R Z2769 u118 118) u125 125),Z7390,(R (R Z2769 u118 118) u125 125),(R (R Z2769 u118 118) u125 125)⟩,Z4042⟩,⟨⟨Z897,(R (R Z5322 u90 90) u91 91),Z897,Z897⟩,⟨Z2071,(R Z5856 u127 127),Z2071,Z2071⟩,⟨(R u57 Z3029 57),(R Z7594 u28 28),(R u57 Z3029 57),(R u57 Z3029 57)⟩,(R Z4442 u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4451 u96 96),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R (R (R Z916 u66 66) u84 84) u90 90),(R (R Z5327 u90 90) u96 96),(R (R (R Z916 u66 66) u84 84) u90 90),(R (R (R Z916 u66 66) u84 84) u90 90)⟩,⟨Z2076,Z5864,Z2076,Z2076⟩,⟨(R u121 Z3046 121),Z7603,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z334,Z4778,Z334,Z334⟩,⟨(R u7 Z1137 7),(R Z5405 u90 90),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2336,Z6887,Z2336,Z2336⟩,⟨Z3503,Z7796,Z3503,Z3503⟩⟩,⟨⟨(R Z543 u91 91),Z4901,(R Z543 u91 91),(R Z543 u91 91)⟩,⟨(R (R Z1495 u94 94) u125 125),(R Z5519 u96 96),(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,⟨Z2620,Z7191,Z2620,Z2620⟩,Z3756⟩,⟨⟨(R u7 Z707 7),(R Z5203 u90 90),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u100 Z1799 100),(R Z5643 u96 96),(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨Z2830,(R Z7413 u28 28),Z2830,Z2830⟩,(R Z4071 u96 96)⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u69 69),Z4582,(R (R (R u65 Z34 65) u66 66) u69 69),(R (R (R u65 Z34 65) u66 66) u69 69)⟩,⟨(R u20 Z980 20),(R (R Z5345 u90 90) u96 96),(R u20 Z980 20),(R u20 Z980 20)⟩,⟨Z2136,Z6755,Z2136,Z2136⟩,⟨(R u128 (R u126 Z3302 126) 128),Z7677,(R u128 (R u126 Z3302 126) 128),(R u128 (R u126 Z3302 126) 128)⟩⟩,⟨⟨(R u71 Z366 71),(R Z4797 u90 90),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u71 Z1174 71),(R Z5422 u91 91),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2425,(R Z6907 u28 28),Z2425,Z2425⟩,Z3566⟩,⟨⟨Z575,(R Z4944 u90 90),Z575,Z575⟩,⟨Z1554,(R Z5576 u127 127),Z1554,Z1554⟩,⟨Z2652,Z7227,Z2652,Z2652⟩,Z3801⟩,⟨⟨(R u71 Z746 71),Z5233,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1893,(R Z5752 u127 127),Z1893,Z1893⟩,⟨(R (R Z2872 u103 103) u127 127),(R Z7451 u28 28),(R (R Z2872 u103 103) u127 127),(R (R Z2872 u103 103) u127 127)⟩,(R Z4275 u90 90)⟩⟩,⟨⟨⟨(R u20 Z158 20),(R Z4646 u127 127),(R u20 Z158 20),(R u20 Z158 20)⟩,⟨Z1054,(R Z5373 u90 90),Z1054,Z1054⟩,⟨Z2234,Z6805,Z2234,Z2234⟩,⟨Z3373,Z7724,Z3373,Z3373⟩⟩,⟨⟨(R u65 Z428 65),(R Z4831 u96 96),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1224,(R (R Z5441 u91 91) u96 96),Z1224,Z1224⟩,⟨(R u44 Z2472 44),(R Z6972 u28 28),(R u44 Z2472 44),(R u44 Z2472 44)⟩,Z3644⟩,⟨⟨Z625,(R Z4966 u96 96),Z625,Z625⟩,⟨(R u30 Z1620 30),(R Z5611 u96 96),(R u30 Z1620 30),(R u30 Z1620 30)⟩,⟨(R u20 Z2675 20),Z7262,(R u20 Z2675 20),(R u20 Z2675 20)⟩,Z3835⟩,⟨⟨Z795,Z5274,Z795,Z795⟩,⟨(R (R (R Z1949 u34 34) u46 46) u54 54),(R Z5782 u127 127),(R (R (R Z1949 u34 34) u46 46) u54 54),(R (R (R Z1949 u34 34) u46 46) u54 54)⟩,⟨Z2911,Z7500,Z2911,Z2911⟩,(R Z4334 u91 91)⟩⟩,⟨⟨⟨Z293,Z4737,Z293,Z293⟩,⟨(R u30 Z1084 30),(R (R Z5389 u90 90) u127 127),(R u30 Z1084 30),(R u30 Z1084 30)⟩,⟨(R u44 Z2258 44),(R Z6843 u28 28),(R u44 Z2258 44),(R u44 Z2258 44)⟩,⟨Z3425,(R Z7758 u28 28),Z3425,Z3425⟩⟩,⟨⟨(R (R Z487 u66 66) u90 90),(R Z4867 u127 127),(R (R Z487 u66 66) u90 90),(R (R Z487 u66 66) u90 90)⟩,⟨(R Z1363 u28 28),(R Z5496 u91 91),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u121 Z2547 121),(R Z7072 u28 28),(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3708⟩,⟨⟨Z654,Z5016,Z654,Z654⟩,⟨(R u100 (R u98 Z1741 98) 100),(R Z5627 u96 96),(R u100 (R u98 Z1741 98) 100),(R u100 (R u98 Z1741 98) 100)⟩,⟨Z2735,Z7340,Z2735,Z2735⟩,Z3883⟩,⟨⟨(R u65 Z847 65),Z5307,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z2030,(R Z5837 u127 127),Z2030,Z2030⟩,⟨(R u121 Z2956 121),Z7564,(R u121 Z2956 121),(R u121 Z2956 121)⟩,Z4407⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z4462 u96 96),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z943,(R Z5332 u90 90),Z943,Z943⟩,⟨(R u57 Z2089 57),Z5869,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3071,Z7624,Z3071,Z3071⟩⟩,⟨⟨(R u7 Z338 7),(R (R Z4784 u90 90) u91 91),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u7 Z1145 7),(R Z5409 u90 90),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R (R Z2345 u110 110) u125 125),(R Z6891 u28 28),(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩,⟨Z3515,Z7831,Z3515,Z3515⟩⟩,⟨⟨Z547,(R Z4924 u96 96),Z547,Z547⟩,⟨(R Z1499 u125 125),Z5544,(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨Z2635,Z7197,Z2635,Z2635⟩,Z3762⟩,⟨⟨(R u7 Z716 7),(R (R Z5207 u90 90) u127 127),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u100 (R u98 Z1847 98) 100),(R Z5647 u96 96),(R u100 (R u98 Z1847 98) 100),(R u100 (R u98 Z1847 98) 100)⟩,⟨Z2834,Z7422,Z2834,Z2834⟩,Z4114⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4594,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u20 Z989 20),(R (R Z5349 u90 90) u96 96),(R u20 Z989 20),(R u20 Z989 20)⟩,⟨Z2189,Z6780,Z2189,Z2189⟩,⟨Z3323,(R Z7690 u28 28),Z3323,Z3323⟩⟩,⟨⟨(R u71 Z370 71),(R Z4804 u91 91),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1184,(R Z5426 u91 91),Z1184,Z1184⟩,⟨Z2431,Z6925,Z2431,Z2431⟩,Z3572⟩,⟨⟨Z583,(R Z4948 u90 90),Z583,Z583⟩,⟨Z1563,(R Z5599 u96 96),Z1563,Z1563⟩,⟨Z2660,Z7243,Z2660,Z2660⟩,Z3808⟩,⟨⟨Z754,(R Z5238 u96 96),Z754,Z754⟩,⟨Z1903,Z5756,Z1903,Z1903⟩,⟨(R (R Z2877 u103 103) u127 127),Z7459,(R (R Z2877 u103 103) u127 127),(R (R Z2877 u103 103) u127 127)⟩,(R Z4286 u90 90)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4666,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1064,(R Z5377 u90 90),Z1064,Z1064⟩,⟨(R Z2238 u108 108),Z6813,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z3382,(R Z7735 u28 28),Z3382,Z3382⟩⟩,⟨⟨Z440,(R Z4836 u96 96),Z440,Z440⟩,⟨(R Z1232 u96 96),(R Z5466 u91 91),(R Z1232 u96 96),(R Z1232 u96 96)⟩,⟨(R u128 Z2490 128),(R Z6994 u28 28),(R u128 Z2490 128),(R u128 Z2490 128)⟩,Z3651⟩,⟨⟨Z631,(R Z4981 u96 96),Z631,Z631⟩,⟨(R u1 Z1675 1),(R Z5615 u96 96),(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨(R u20 Z2684 20),Z7281,(R u20 Z2684 20),(R u20 Z2684 20)⟩,Z3858⟩,⟨⟨(R Z805 u96 96),Z5279,(R Z805 u96 96),(R Z805 u96 96)⟩,⟨(R u98 Z1963 98),Z5794,(R u98 Z1963 98),(R u98 Z1963 98)⟩,⟨(R u128 Z2922 128),Z7520,(R u128 Z2922 128),(R u128 Z2922 128)⟩,(R Z4355 u91 91)⟩⟩,⟨⟨⟨(R u7 Z304 7),Z4743,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1103,(R Z5393 u90 90),Z1103,Z1103⟩,⟨(R u44 (R Z2266 u36 36) 44),Z6851,(R u44 (R Z2266 u36 36) 44),(R u44 (R Z2266 u36 36) 44)⟩,⟨Z3441,(R Z7766 u28 28),Z3441,Z3441⟩⟩,⟨⟨(R (R Z492 u66 66) u90 90),Z4871,(R (R Z492 u66 66) u90 90),(R (R Z492 u66 66) u90 90)⟩,⟨(R (R (R (R Z1441 u84 84) u90 90) u91 91) u96 96),(R (R Z5505 u91 91) u127 127),(R (R (R (R Z1441 u84 84) u90 90) u91 91) u96 96),(R (R (R (R Z1441 u84 84) u90 90) u91 91) u96 96)⟩,⟨Z2556,Z7116,Z2556,Z2556⟩,Z3727⟩,⟨⟨(R u30 Z666 30),Z5037,(R u30 Z666 30),(R u30 Z666 30)⟩,⟨(R u100 (R u98 Z1749 98) 100),(R (R Z5631 u96 96) u127 127),(R u100 (R u98 Z1749 98) 100),(R u100 (R u98 Z1749 98) 100)⟩,⟨(R (R Z2744 u54 54) u61 61),(R Z7355 u28 28),(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,Z3974⟩,⟨⟨(R u65 Z854 65),(R (R (R Z5314 u90 90) u91 91) u96 96),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R Z2052 u36 36),Z5847,(R Z2052 u36 36),(R Z2052 u36 36)⟩,⟨(R u121 Z2963 121),Z7579,(R u121 Z2963 121),(R u121 Z2963 121)⟩,(R Z4427 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4523,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R (R Z967 u84 84) u91 91),(R Z5336 u90 90),(R (R Z967 u84 84) u91 91),(R (R Z967 u84 84) u91 91)⟩,⟨(R u121 Z2117 121),Z6713,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u128 Z3115 128),Z7632,(R u128 Z3115 128),(R u128 Z3115 128)⟩⟩,⟨⟨(R u7 Z342 7),(R Z4789 u90 90),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u71 Z1158 71),(R Z5413 u90 90),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2402,Z6896,Z2402,Z2402⟩,⟨Z3522,Z7848,Z3522,Z3522⟩⟩,⟨⟨(R u44 Z553 44),Z4931,(R u44 Z553 44),(R u44 Z553 44)⟩,⟨(R u62 (R u30 Z1510 30) 62),Z5552,(R u62 (R u30 Z1510 30) 62),(R u62 (R u30 Z1510 30) 62)⟩,⟨Z2643,Z7204,Z2643,Z2643⟩,Z3778⟩,⟨⟨(R u7 Z723 7),(R Z5216 u91 91),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u100 Z1854 100),(R (R Z5651 u96 96) u127 127),(R u100 Z1854 100),(R u100 Z1854 100)⟩,⟨Z2843,Z7441,Z2843,Z2843⟩,Z4243⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4611,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R (R u20 Z996 20) u28 28),(R Z5364 u90 90),(R (R u20 Z996 20) u28 28),(R (R u20 Z996 20) u28 28)⟩,⟨(R u44 Z2198 44),Z6791,(R u44 Z2198 44),(R u44 Z2198 44)⟩,⟨Z3335,(R Z7696 u28 28),Z3335,Z3335⟩⟩,⟨⟨(R u1 Z392 1),Z4816,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u20 Z1193 20),(R (R Z5433 u91 91) u96 96),(R u20 Z1193 20),(R u20 Z1193 20)⟩,⟨(R Z2449 u103 103),Z6931,(R Z2449 u103 103),(R Z2449 u103 103)⟩,Z3579⟩,⟨⟨(R Z594 u108 108),(R Z4952 u91 91),(R Z594 u108 108),(R Z594 u108 108)⟩,⟨(R (R (R Z1601 u91 91) u96 96) u127 127),(R Z5603 u96 96),(R (R (R Z1601 u91 91) u96 96) u127 127),(R (R (R Z1601 u91 91) u96 96) u127 127)⟩,⟨Z2664,(R Z7250 u28 28),Z2664,Z2664⟩,Z3825⟩,⟨⟨Z774,(R Z5242 u96 96),Z774,Z774⟩,⟨(R (R Z1920 u69 69) u103 103),Z5761,(R (R Z1920 u69 69) u103 103),(R (R Z1920 u69 69) u103 103)⟩,⟨Z2888,Z7482,Z2888,Z2888⟩,(R Z4295 u90 90)⟩⟩,⟨⟨⟨Z247,(R Z4691 u127 127),Z247,Z247⟩,⟨(R Z1074 u69 69),(R (R Z5381 u90 90) u127 127),(R Z1074 u69 69),(R Z1074 u69 69)⟩,⟨(R u44 Z2243 44),Z6818,(R u44 Z2243 44),(R u44 Z2243 44)⟩,⟨Z3388,(R Z7740 u28 28),Z3388,Z3388⟩⟩,⟨⟨Z459,Z4854,Z459,Z459⟩,⟨(R u57 Z1239 57),(R Z5474 u91 91),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u57 Z2509 57),Z7003,(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3672⟩,⟨⟨Z638,(R Z4985 u96 96),Z638,Z638⟩,⟨(R u98 (R u65 Z1695 65) 98),(R Z5619 u96 96),(R u98 (R u65 Z1695 65) 98),(R u98 (R u65 Z1695 65) 98)⟩,⟨Z2697,Z7292,Z2697,Z2697⟩,Z3862⟩,⟨⟨(R Z809 u96 96),(R Z5284 u127 127),(R Z809 u96 96),(R Z809 u96 96)⟩,⟨(R u7 Z1986 7),Z5800,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u57 Z2939 57),(R Z7528 u28 28),(R u57 Z2939 57),(R u57 Z2939 57)⟩,(R (R Z4367 u91 91) u127 127)⟩⟩,⟨⟨⟨(R u7 Z317 7),Z4747,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R Z1123 u94 94),(R Z5397 u90 90),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨Z2306,Z6869,Z2306,Z2306⟩,⟨Z3447,Z7779,Z3447,Z3447⟩⟩,⟨⟨Z517,Z4876,Z517,Z517⟩,⟨(R (R (R Z1445 u84 84) u91 91) u96 96),(R Z5511 u96 96),(R (R (R Z1445 u84 84) u91 91) u96 96),(R (R (R Z1445 u84 84) u91 91) u96 96)⟩,⟨(R (R Z2584 u34 34) u58 58),(R Z7132 u28 28),(R (R Z2584 u34 34) u58 58),(R (R Z2584 u34 34) u58 58)⟩,Z3735⟩,⟨⟨Z683,(R Z5194 u90 90),Z683,Z683⟩,⟨(R u98 (R Z1763 u66 66) 98),(R Z5635 u96 96),(R u98 (R Z1763 u66 66) 98),(R u98 (R Z1763 u66 66) 98)⟩,⟨Z2764,Z7368,Z2764,Z2764⟩,Z4010⟩,⟨⟨(R u20 Z875 20),(R (R Z5319 u90 90) u91 91),(R u20 Z875 20),(R u20 Z875 20)⟩,⟨(R u100 Z2067 100),Z5853,(R u100 Z2067 100),(R u100 Z2067 100)⟩,⟨(R u57 Z3020 57),(R Z7590 u28 28),(R u57 Z3020 57),(R u57 Z3020 57)⟩,(R Z4435 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4554,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u20 Z973 20),(R (R Z5341 u90 90) u96 96),(R u20 Z973 20),(R u20 Z973 20)⟩,⟨(R u121 Z2125 121),Z6720,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R (R Z3233 u61 61) u64 64),(R Z7649 u28 28),(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨(R u71 Z362 71),(R Z4793 u90 90),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u71 Z1167 71),(R (R Z5417 u90 90) u127 127),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2415,Z6901,Z2415,Z2415⟩,Z3547⟩,⟨⟨(R u44 Z561 44),(R (R Z4939 u90 90) u96 96),(R u44 Z561 44),(R u44 Z561 44)⟩,⟨(R u62 (R u30 Z1518 30) 62),Z5570,(R u62 (R u30 Z1518 30) 62),(R u62 (R u30 Z1518 30) 62)⟩,⟨Z2647,(R Z7217 u28 28),Z2647,Z2647⟩,Z3784⟩,⟨⟨(R u71 Z739 71),Z5225,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u100 Z1863 100),(R Z5716 u127 127),(R u100 Z1863 100),(R u100 Z1863 100)⟩,⟨Z2852,(R Z7446 u28 28),Z2852,Z2852⟩,(R (R Z4262 u90 90) u96 96)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4623,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1047,(R Z5369 u90 90),Z1047,Z1047⟩,⟨Z2228,(R Z6796 u28 28),Z2228,Z2228⟩,⟨Z3353,Z7703,Z3353,Z3353⟩⟩,⟨⟨(R u65 Z421 65),Z4824,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u20 Z1201 20),(R (R Z5437 u91 91) u96 96),(R u20 Z1201 20),(R u20 Z1201 20)⟩,⟨Z2454,Z6946,Z2454,Z2454⟩,Z3617⟩,⟨⟨(R Z598 u108 108),(R Z4959 u91 91),(R Z598 u108 108),(R Z598 u108 108)⟩,⟨(R (R Z1605 u91 91) u127 127),(R (R Z5607 u96 96) u127 127),(R (R Z1605 u91 91) u127 127),(R (R Z1605 u91 91) u127 127)⟩,⟨Z2668,(R Z7255 u28 28),Z2668,Z2668⟩,Z3829⟩,⟨⟨Z782,(R (R Z5246 u96 96) u127 127),Z782,Z782⟩,⟨Z1924,Z5772,Z1924,Z1924⟩,⟨(R (R Z2902 u54 54) u64 64),(R Z7491 u28 28),(R (R Z2902 u54 54) u64 64),(R (R Z2902 u54 54) u64 64)⟩,(R (R Z4311 u90 90) u127 127)⟩⟩,⟨⟨⟨Z271,(R Z4727 u127 127),Z271,Z271⟩,⟨(R u30 Z1078 30),(R Z5385 u90 90),(R u30 Z1078 30),(R u30 Z1078 30)⟩,⟨(R u44 Z2249 44),Z6836,(R u44 Z2249 44),(R u44 Z2249 44)⟩,⟨Z3415,(R Z7752 u28 28),Z3415,Z3415⟩⟩,⟨⟨Z467,Z4862,Z467,Z467⟩,⟨(R (R Z1282 u90 90) u91 91),(R Z5489 u91 91),(R (R Z1282 u90 90) u91 91),(R (R Z1282 u90 90) u91 91)⟩,⟨(R u121 Z2538 121),(R Z7043 u28 28),(R u121 Z2538 121),(R u121 Z2538 121)⟩,Z3690⟩,⟨⟨(R Z647 u69 69),(R Z4989 u96 96),(R Z647 u69 69),(R Z647 u69 69)⟩,⟨(R u65 Z1703 65),(R Z5623 u96 96),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u100 Z2706 100),Z7302,(R u100 Z2706 100),(R u100 Z2706 100)⟩,Z3875⟩,⟨⟨(R u1 Z823 1),Z5298,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u7 Z1993 7),Z5814,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u57 Z2946 57),Z7537,(R u57 Z2946 57),(R u57 Z2946 57)⟩,Z4386⟩⟩,⟨⟨⟨(R u71 Z327 71),(R Z4771 u96 96),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R (R Z1128 u94 94) u118 118),(R Z5401 u90 90),(R (R Z1128 u94 94) u118 118),(R (R Z1128 u94 94) u118 118)⟩,⟨(R (R Z2319 u46 46) u61 61),Z6883,(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨Z3471,Z7785,Z3471,Z3471⟩⟩,⟨⟨Z523,Z4886,Z523,Z523⟩,⟨Z1484,(R Z5515 u96 96),Z1484,Z1484⟩,⟨(R u98 Z2602 98),Z7164,(R u98 Z2602 98),(R u98 Z2602 98)⟩,Z3750⟩,⟨⟨(R (R Z702 u94 94) u110 110),(R Z5199 u90 90),(R (R Z702 u94 94) u110 110),(R (R Z702 u94 94) u110 110)⟩,⟨(R Z1790 u36 36),(R Z5639 u96 96),(R Z1790 u36 36),(R Z1790 u36 36)⟩,⟨(R (R Z2770 u118 118) u125 125),Z7391,(R (R Z2770 u118 118) u125 125),(R (R Z2770 u118 118) u125 125)⟩,(R Z4046 u127 127)⟩,⟨⟨(R (R (R Z911 u66 66) u84 84) u90 90),(R (R Z5323 u90 90) u91 91),(R (R (R Z911 u66 66) u84 84) u90 90),(R (R (R Z911 u66 66) u84 84) u90 90)⟩,⟨Z2072,Z5857,Z2072,Z2072⟩,⟨(R u57 Z3030 57),(R Z7595 u28 28),(R u57 Z3030 57),(R u57 Z3030 57)⟩,(R Z4443 u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4455 u96 96),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z917,(R Z5329 u90 90),Z917,Z917⟩,⟨(R Z2080 u103 103),Z5866,(R Z2080 u103 103),(R Z2080 u103 103)⟩,⟨(R u121 Z3047 121),Z7604,(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨(R u7 Z335 7),Z4779,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u7 Z1139 7),(R Z5406 u90 90),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2339,Z6888,Z2339,Z2339⟩,⟨Z3505,Z7824,Z3505,Z3505⟩⟩,⟨⟨(R Z544 u91 91),(R Z4903 u127 127),(R Z544 u91 91),(R Z544 u91 91)⟩,⟨(R (R Z1496 u94 94) u125 125),(R (R Z5520 u96 96) u127 127),(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,⟨Z2623,(R Z7192 u28 28),Z2623,Z2623⟩,Z3757⟩,⟨⟨(R u7 Z710 7),(R Z5204 u90 90),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1805,(R Z5644 u96 96),Z1805,Z1805⟩,⟨Z2831,Z7418,Z2831,Z2831⟩,Z4079⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4586 u127 127),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u20 Z982 20),(R (R Z5346 u90 90) u96 96),(R u20 Z982 20),(R u20 Z982 20)⟩,⟨(R (R (R Z2161 u34 34) u46 46) u58 58),Z6761,(R (R (R Z2161 u34 34) u46 46) u58 58),(R (R (R Z2161 u34 34) u46 46) u58 58)⟩,⟨(R u128 (R u126 Z3304 126) 128),Z7679,(R u128 (R u126 Z3304 126) 128),(R u128 (R u126 Z3304 126) 128)⟩⟩,⟨⟨(R u71 Z367 71),(R (R Z4798 u90 90) u127 127),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u71 Z1175 71),(R Z5423 u91 91),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2426,Z6920,Z2426,Z2426⟩,Z3568⟩,⟨⟨Z577,(R Z4945 u90 90),Z577,Z577⟩,⟨Z1557,(R Z5580 u127 127),Z1557,Z1557⟩,⟨Z2656,Z7236,Z2656,Z2656⟩,Z3803⟩,⟨⟨(R u71 Z748 71),(R Z5234 u127 127),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1894,Z5753,Z1894,Z1894⟩,⟨(R Z2874 u103 103),(R Z7452 u28 28),(R Z2874 u103 103),(R Z2874 u103 103)⟩,(R Z4278 u90 90)⟩⟩,⟨⟨⟨(R Z163 u36 36),(R Z4647 u127 127),(R Z163 u36 36),(R Z163 u36 36)⟩,⟨Z1056,(R Z5374 u90 90),Z1056,Z1056⟩,⟨Z2235,Z6807,Z2235,Z2235⟩,⟨Z3375,Z7725,Z3375,Z3375⟩⟩,⟨⟨(R u65 Z430 65),(R Z4832 u96 96),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R (R Z1229 u84 84) u96 96),(R (R (R Z5442 u91 91) u96 96) u127 127),(R (R Z1229 u84 84) u96 96),(R (R Z1229 u84 84) u96 96)⟩,⟨(R (R Z2478 u46 46) u64 64),Z6976,(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩,Z3645⟩,⟨⟨Z626,Z4977,Z626,Z626⟩,⟨(R (R Z1631 u28 28) u64 64),(R Z5612 u96 96),(R (R Z1631 u28 28) u64 64),(R (R Z1631 u28 28) u64 64)⟩,⟨Z2677,Z7263,Z2677,Z2677⟩,Z3837⟩,⟨⟨Z797,(R Z5276 u127 127),Z797,Z797⟩,⟨(R u98 Z1951 98),Z5784,(R u98 Z1951 98),(R u98 Z1951 98)⟩,⟨(R u128 Z2912 128),(R Z7512 u28 28),(R u128 Z2912 128),(R u128 Z2912 128)⟩,(R Z4335 u91 91)⟩⟩,⟨⟨⟨(R (R Z294 u66 66) u69 69),(R Z4738 u96 96),(R (R Z294 u66 66) u69 69),(R (R Z294 u66 66) u69 69)⟩,⟨(R u30 Z1087 30),(R Z5390 u90 90),(R u30 Z1087 30),(R u30 Z1087 30)⟩,⟨(R u44 Z2261 44),(R Z6845 u28 28),(R u44 Z2261 44),(R u44 Z2261 44)⟩,⟨Z3427,(R Z7760 u28 28),Z3427,Z3427⟩⟩,⟨⟨(R Z488 u66 66),Z4868,(R Z488 u66 66),(R Z488 u66 66)⟩,⟨(R Z1364 u28 28),(R (R Z5498 u91 91) u127 127),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u121 Z2548 121),Z7073,(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3710⟩,⟨⟨Z657,Z5019,Z657,Z657⟩,⟨(R u98 Z1743 98),(R Z5628 u96 96),(R u98 Z1743 98),(R u98 Z1743 98)⟩,⟨(R (R Z2740 u54 54) u61 61),Z7344,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,Z3884⟩,⟨⟨(R u65 Z849 65),Z5310,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z2033,Z5838,Z2033,Z2033⟩,⟨(R u121 Z2957 121),Z7566,(R u121 Z2957 121),(R u121 Z2957 121)⟩,Z4411⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z4463 u96 96),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z956,(R Z5333 u90 90),Z956,Z956⟩,⟨(R u57 Z2095 57),(R Z5870 u127 127),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R (R (R Z3093 u28 28) u58 58) u64 64),Z7625,(R (R (R Z3093 u28 28) u58 58) u64 64),(R (R (R Z3093 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R u7 Z339 7),(R Z4785 u90 90),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u7 Z1146 7),(R Z5410 u90 90),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R (R Z2346 u110 110) u125 125),Z6892,(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,⟨Z3517,Z7832,Z3517,Z3517⟩⟩,⟨⟨Z548,Z4927,Z548,Z548⟩,⟨(R u62 (R u30 Z1504 30) 62),Z5548,(R u62 (R u30 Z1504 30) 62),(R u62 (R u30 Z1504 30) 62)⟩,⟨Z2637,Z7199,Z2637,Z2637⟩,Z3763⟩,⟨⟨(R u7 Z719 7),(R Z5208 u91 91),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u100 (R u98 Z1848 98) 100),(R Z5648 u96 96),(R u100 (R u98 Z1848 98) 100),(R u100 (R u98 Z1848 98) 100)⟩,⟨Z2836,(R Z7434 u28 28),Z2836,Z2836⟩,(R Z4191 u90 90)⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4595,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R (R u20 Z992 20) u28 28),(R (R Z5350 u90 90) u96 96),(R (R u20 Z992 20) u28 28),(R (R u20 Z992 20) u28 28)⟩,⟨(R u44 Z2191 44),(R Z6783 u28 28),(R u44 Z2191 44),(R u44 Z2191 44)⟩,⟨Z3326,(R Z7692 u28 28),Z3326,Z3326⟩⟩,⟨⟨Z386,(R Z4806 u91 91),Z386,Z386⟩,⟨(R u20 Z1187 20),(R Z5428 u91 91),(R u20 Z1187 20),(R u20 Z1187 20)⟩,⟨Z2434,Z6926,Z2434,Z2434⟩,Z3574⟩,⟨⟨Z584,(R Z4949 u90 90),Z584,Z584⟩,⟨Z1566,(R Z5600 u96 96),Z1566,Z1566⟩,⟨Z2661,Z7245,Z2661,Z2661⟩,Z3818⟩,⟨⟨Z758,(R Z5239 u96 96),Z758,Z758⟩,⟨Z1905,Z5758,Z1905,Z1905⟩,⟨Z2878,Z7472,Z2878,Z2878⟩,(R Z4290 u90 90)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4670 u127 127),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1067,(R Z5378 u90 90),Z1067,Z1067⟩,⟨(R Z2239 u108 108),Z6815,(R Z2239 u108 108),(R Z2239 u108 108)⟩,⟨Z3384,(R Z7736 u28 28),Z3384,Z3384⟩⟩,⟨⟨Z452,(R (R Z4837 u96 96) u127 127),Z452,Z452⟩,⟨(R (R Z1233 u84 84) u96 96),(R Z5468 u91 91),(R (R Z1233 u84 84) u96 96),(R (R Z1233 u84 84) u96 96)⟩,⟨(R u128 Z2500 128),(R Z6996 u28 28),(R u128 Z2500 128),(R u128 Z2500 128)⟩,Z3663⟩,⟨⟨Z632,(R Z4982 u96 96),Z632,Z632⟩,⟨(R u98 (R u65 Z1689 65) 98),(R (R Z5616 u96 96) u127 127),(R u98 (R u65 Z1689 65) 98),(R u98 (R u65 Z1689 65) 98)⟩,⟨Z2693,Z7284,Z2693,Z2693⟩,Z3859⟩,⟨⟨Z806,Z5280,Z806,Z806⟩,⟨(R (R Z1974 u110 110) u118 118),Z5796,(R (R Z1974 u110 110) u118 118),(R (R Z1974 u110 110) u118 118)⟩,⟨Z2923,(R Z7522 u28 28),Z2923,Z2923⟩,(R Z4358 u91 91)⟩⟩,⟨⟨⟨(R u7 Z314 7),Z4744,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1105,(R Z5394 u90 90),Z1105,Z1105⟩,⟨(R u44 (R Z2267 u36 36) 44),Z6853,(R u44 (R Z2267 u36 36) 44),(R u44 (R Z2267 u36 36) 44)⟩,⟨Z3443,(R Z7767 u28 28),Z3443,Z3443⟩⟩,⟨⟨Z493,Z4873,Z493,Z493⟩,⟨(R (R (R (R Z1442 u84 84) u90 90) u91 91) u96 96),(R (R Z5507 u91 91) u127 127),(R (R (R (R Z1442 u84 84) u90 90) u91 91) u96 96),(R (R (R (R Z1442 u84 84) u90 90) u91 91) u96 96)⟩,⟨Z2560,Z7125,Z2560,Z2560⟩,Z3729⟩,⟨⟨(R u30 Z669 30),Z5040,(R u30 Z669 30),(R u30 Z669 30)⟩,⟨(R u100 (R u98 Z1750 98) 100),(R Z5632 u96 96),(R u100 (R u98 Z1750 98) 100),(R u100 (R u98 Z1750 98) 100)⟩,⟨Z2757,(R Z7357 u28 28),Z2757,Z2757⟩,(R Z3986 u90 90)⟩,⟨⟨(R u65 Z856 65),(R (R Z5316 u90 90) u91 91),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R Z2053 u36 36),Z5850,(R Z2053 u36 36),(R Z2053 u36 36)⟩,⟨(R (R (R u121 Z2964 121) u122 122) u125 125),Z7583,(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R (R u121 Z2964 121) u122 122) u125 125)⟩,(R Z4430 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4539,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R (R Z968 u84 84) u91 91),(R Z5337 u90 90),(R (R Z968 u84 84) u91 91),(R (R Z968 u84 84) u91 91)⟩,⟨(R u121 Z2119 121),Z6717,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R (R Z3121 u108 108) u122 122),(R Z7643 u28 28),(R (R Z3121 u108 108) u122 122),(R (R Z3121 u108 108) u122 122)⟩⟩,⟨⟨(R u7 Z343 7),(R Z4790 u90 90),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u71 Z1161 71),(R (R Z5414 u90 90) u127 127),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2404,Z6898,Z2404,Z2404⟩,⟨Z3524,Z7852,Z3524,Z3524⟩⟩,⟨⟨(R u44 Z555 44),Z4932,(R u44 Z555 44),(R u44 Z555 44)⟩,⟨(R u62 (R u30 Z1513 30) 62),Z5556,(R u62 (R u30 Z1513 30) 62),(R u62 (R u30 Z1513 30) 62)⟩,⟨Z2644,(R Z7205 u28 28),Z2644,Z2644⟩,Z3780⟩,⟨⟨(R u7 Z725 7),(R Z5218 u91 91),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u100 (R u98 Z1856 98) 100),(R (R Z5652 u96 96) u127 127),(R u100 (R u98 Z1856 98) 100),(R u100 (R u98 Z1856 98) 100)⟩,⟨Z2848,Z7442,Z2848,Z2848⟩,(R (R Z4254 u90 90) u91 91)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4614,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1023,(R Z5366 u90 90),Z1023,Z1023⟩,⟨Z2204,Z6793,Z2204,Z2204⟩,⟨Z3339,Z7699,Z3339,Z3339⟩⟩,⟨⟨(R u1 Z398 1),Z4817,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u20 Z1195 20),(R (R Z5434 u91 91) u96 96),(R u20 Z1195 20),(R u20 Z1195 20)⟩,⟨(R (R Z2451 u103 103) u127 127),(R Z6936 u28 28),(R (R Z2451 u103 103) u127 127),(R (R Z2451 u103 103) u127 127)⟩,Z3609⟩,⟨⟨(R Z595 u108 108),(R (R Z4953 u91 91) u96 96),(R Z595 u108 108),(R Z595 u108 108)⟩,⟨(R (R (R Z1602 u91 91) u96 96) u127 127),(R Z5604 u96 96),(R (R (R Z1602 u91 91) u96 96) u127 127),(R (R (R Z1602 u91 91) u96 96) u127 127)⟩,⟨Z2665,(R Z7251 u28 28),Z2665,Z2665⟩,Z3826⟩,⟨⟨Z777,(R Z5243 u96 96),Z777,Z777⟩,⟨(R (R Z1921 u69 69) u103 103),Z5768,(R (R Z1921 u69 69) u103 103),(R (R Z1921 u69 69) u103 103)⟩,⟨Z2897,Z7486,Z2897,Z2897⟩,(R Z4305 u90 90)⟩⟩,⟨⟨⟨Z268,Z4698,Z268,Z268⟩,⟨(R Z1075 u69 69),(R Z5382 u90 90),(R Z1075 u69 69),(R Z1075 u69 69)⟩,⟨(R u44 Z2245 44),(R Z6829 u28 28),(R u44 Z2245 44),(R u44 Z2245 44)⟩,⟨Z3390,(R Z7748 u28 28),Z3390,Z3390⟩⟩,⟨⟨Z461,Z4857,Z461,Z461⟩,⟨(R u57 Z1248 57),(R Z5477 u91 91),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u57 Z2512 57),Z7004,(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3675⟩,⟨⟨Z641,(R Z4986 u96 96),Z641,Z641⟩,⟨(R u65 Z1698 65),(R Z5620 u96 96),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u100 Z2698 100),Z7295,(R u100 Z2698 100),(R u100 Z2698 100)⟩,Z3864⟩,⟨⟨(R Z810 u96 96),Z5286,(R Z810 u96 96),(R Z810 u96 96)⟩,⟨(R u7 Z1987 7),(R Z5801 u127 127),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u57 Z2940 57),(R Z7529 u28 28),(R u57 Z2940 57),(R u57 Z2940 57)⟩,(R Z4371 u96 96)⟩⟩,⟨⟨⟨(R u71 Z319 71),Z4749,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R (R Z1124 u94 94) u118 118),(R Z5398 u90 90),(R (R Z1124 u94 94) u118 118),(R (R Z1124 u94 94) u118 118)⟩,⟨Z2310,Z6875,Z2310,Z2310⟩,⟨Z3449,Z7780,Z3449,Z3449⟩⟩,⟨⟨Z518,(R Z4882 u127 127),Z518,Z518⟩,⟨(R (R (R Z1446 u84 84) u90 90) u96 96),(R Z5512 u96 96),(R (R (R Z1446 u84 84) u90 90) u96 96),(R (R (R Z1446 u84 84) u90 90) u96 96)⟩,⟨(R (R (R Z2585 u34 34) u54 54) u58 58),(R Z7134 u28 28),(R (R (R Z2585 u34 34) u54 54) u58 58),(R (R (R Z2585 u34 34) u54 54) u58 58)⟩,Z3737⟩,⟨⟨Z689,(R (R Z5195 u90 90) u96 96),Z689,Z689⟩,⟨Z1765,(R Z5636 u96 96),Z1765,Z1765⟩,⟨(R (R Z2766 u118 118) u125 125),Z7383,(R (R Z2766 u118 118) u125 125),(R (R Z2766 u118 118) u125 125)⟩,Z4014⟩,⟨⟨(R u20 Z877 20),(R (R Z5320 u90 90) u91 91),(R u20 Z877 20),(R u20 Z877 20)⟩,⟨(R u100 Z2068 100),Z5854,(R u100 Z2068 100),(R u100 Z2068 100)⟩,⟨(R u57 Z3021 57),(R Z7591 u28 28),(R u57 Z3021 57),(R u57 Z3021 57)⟩,(R Z4439 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4562,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u20 Z974 20),(R (R Z5342 u90 90) u96 96),(R u20 Z974 20),(R u20 Z974 20)⟩,⟨(R u121 Z2126 121),Z6729,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R (R Z3234 u61 61) u64 64),(R Z7650 u28 28),(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨(R u71 Z363 71),(R Z4794 u90 90),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u71 Z1169 71),(R (R Z5418 u91 91) u96 96),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2417,Z6903,Z2417,Z2417⟩,Z3550⟩,⟨⟨(R u44 Z564 44),(R Z4941 u90 90),(R u44 Z564 44),(R u44 Z564 44)⟩,⟨(R u62 (R u30 Z1519 30) 62),(R Z5571 u127 127),(R u62 (R u30 Z1519 30) 62),(R u62 (R u30 Z1519 30) 62)⟩,⟨Z2648,Z7220,Z2648,Z2648⟩,Z3786⟩,⟨⟨(R u71 Z740 71),Z5228,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R (R u100 Z1869 100) u108 108),Z5723,(R (R u100 Z1869 100) u108 108),(R (R u100 Z1869 100) u108 108)⟩,⟨Z2855,(R Z7447 u28 28),Z2855,Z2855⟩,(R (R Z4263 u90 90) u96 96)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4627,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1049,(R Z5370 u90 90),Z1049,Z1049⟩,⟨Z2230,Z6801,Z2230,Z2230⟩,⟨Z3355,Z7715,Z3355,Z3355⟩⟩,⟨⟨(R u65 Z422 65),(R Z4828 u96 96),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1202,(R (R Z5438 u91 91) u96 96),Z1202,Z1202⟩,⟨(R u44 Z2459 44),Z6957,(R u44 Z2459 44),(R u44 Z2459 44)⟩,Z3619⟩,⟨⟨Z599,(R Z4960 u91 91),Z599,Z599⟩,⟨(R u30 Z1608 30),(R Z5608 u96 96),(R u30 Z1608 30),(R u30 Z1608 30)⟩,⟨(R u20 Z2670 20),(R Z7256 u28 28),(R u20 Z2670 20),(R u20 Z2670 20)⟩,Z3830⟩,⟨⟨Z783,Z5268,Z783,Z783⟩,⟨Z1928,(R Z5773 u127 127),Z1928,Z1928⟩,⟨(R (R Z2904 u54 54) u64 64),Z7496,(R (R Z2904 u54 54) u64 64),(R (R Z2904 u54 54) u64 64)⟩,(R (R Z4318 u91 91) u96 96)⟩⟩,⟨⟨⟨Z287,(R Z4730 u127 127),Z287,Z287⟩,⟨Z1079,(R Z5386 u90 90),Z1079,Z1079⟩,⟨(R u44 Z2252 44),Z6837,(R u44 Z2252 44),(R u44 Z2252 44)⟩,⟨Z3420,(R Z7753 u28 28),Z3420,Z3420⟩⟩,⟨⟨Z470,Z4863,Z470,Z470⟩,⟨(R u30 Z1305 30),(R Z5491 u91 91),(R u30 Z1305 30),(R u30 Z1305 30)⟩,⟨(R u121 Z2541 121),(R Z7058 u28 28),(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3691⟩,⟨⟨(R Z651 u69 69),(R (R Z4990 u96 96) u127 127),(R Z651 u69 69),(R Z651 u69 69)⟩,⟨(R u65 Z1704 65),(R (R Z5624 u96 96) u127 127),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u100 Z2709 100),(R Z7322 u28 28),(R u100 Z2709 100),(R u100 Z2709 100)⟩,Z3880⟩,⟨⟨(R u65 Z840 65),Z5300,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u7 Z1995 7),(R Z5815 u127 127),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u57 Z2947 57),Z7549,(R u57 Z2947 57),(R u57 Z2947 57)⟩,Z4391⟩⟩,⟨⟨⟨(R u71 Z328 71),Z4774,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1129,(R (R Z5402 u90 90) u127 127),Z1129,Z1129⟩,⟨(R (R Z2320 u46 46) u61 61),Z6884,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3472,Z7788,Z3472,Z3472⟩⟩,⟨⟨Z526,Z4887,Z526,Z526⟩,⟨Z1485,(R Z5516 u96 96),Z1485,Z1485⟩,⟨(R (R Z2608 u118 118) u122 122),Z7165,(R (R Z2608 u118 118) u122 122),(R (R Z2608 u118 118) u122 122)⟩,Z3752⟩,⟨⟨(R (R Z703 u94 94) u110 110),(R Z5200 u90 90),(R (R Z703 u94 94) u110 110),(R (R Z703 u94 94) u110 110)⟩,⟨Z1791,(R Z5640 u96 96),Z1791,Z1791⟩,⟨Z2825,Z7398,Z2825,Z2825⟩,(R Z4058 u90 90)⟩,⟨⟨(R (R Z913 u66 66) u84 84),(R (R Z5324 u90 90) u91 91),(R (R Z913 u66 66) u84 84),(R (R Z913 u66 66) u84 84)⟩,⟨(R u100 Z2073 100),(R Z5859 u127 127),(R u100 Z2073 100),(R u100 Z2073 100)⟩,⟨(R u57 Z3031 57),(R Z7596 u28 28),(R u57 Z3031 57),(R u57 Z3031 57)⟩,(R Z4446 u96 96)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34606 ok34606)
