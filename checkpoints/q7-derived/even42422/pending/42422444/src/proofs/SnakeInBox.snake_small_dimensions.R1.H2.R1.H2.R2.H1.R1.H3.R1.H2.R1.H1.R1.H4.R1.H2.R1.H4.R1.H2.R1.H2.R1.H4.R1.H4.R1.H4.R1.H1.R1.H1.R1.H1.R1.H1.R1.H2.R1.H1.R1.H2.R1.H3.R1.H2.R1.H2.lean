import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1_H2_R1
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
private def s31681 : Store4 := (node (node (node (node (node (node (lf 548871) (lf 3383707) (lf 548871) (lf 548871)) (node (lf 1368103) (lf 105558753935412) (lf 1368103) (lf 1368103)) (node (lf 14698520779) (lf 936859781019861066) (lf 14698520779) (lf 14698520779)) (node (lf 1007699) (lf 1071975470382039088) (lf 1007699) (lf 1007699))) (node (node (lf 139275) (lf 425991) (lf 139275) (lf 139275)) (node (lf 7449600047) (lf 1008926169741606966) (lf 7449600047) (lf 7449600047)) (node (lf 1008921229322191048) (lf 972870987395973132) (lf 1008921229322191048) (lf 1008921229322191048)) (lf 1941725)) (node (node (lf 1319061) (lf 688139) (lf 1319061) (lf 1319061)) (node (lf 855786745484361882) (lf 126457259802696) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 140202833862875) (lf 936849887629803542) (lf 140202833862875) (lf 140202833862875)) (lf 3473693)) (node (node (lf 6375858207) (lf 1008892084881113116) (lf 6375858207) (lf 6375858207)) (node (lf 13624729795) (lf 765696606900404250) (lf 13624729795) (lf 13624729795)) (node (lf 860233) (lf 1071975469308297248) (lf 860233) (lf 860233)) (lf 3211601))) (node (node (node (lf 2483134469) (lf 918820090991050763) (lf 2483134469) (lf 2483134469)) (node (lf 25841543503907) (lf 5772050484) (lf 25841543503907) (lf 25841543503907)) (node (lf 114912724082885) (lf 1103512766159634536) (lf 114912724082885) (lf 114912724082885)) (node (lf 991349) (lf 118761215950928) (lf 991349) (lf 991349))) (node (node (lf 1187857) (lf 442379) (lf 1187857) (lf 1187857)) (node (lf 35737416605713) (lf 8265042167208377647162) (lf 35737416605713) (lf 35737416605713)) (node (lf 52232641470535) (lf 1044936278015803404) (lf 52232641470535) (lf 52232641470535)) (lf 1153061708850118878)) (node (node (lf 87421711769747) (lf 1144034160575987723) (lf 87421711769747) (lf 87421711769747)) (node (lf 69823216705591) (lf 1117012562409111636) (lf 69823216705591) (lf 69823216705591)) (node (lf 1585320401457250336) (lf 7453223280784909303834) (lf 1585320401457250336) (lf 1585320401457250336)) (lf 3506477)) (node (node (lf 10625612834976808796176) (lf 864785690750517292) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 112163609419908) (lf 1103509463061299236) (lf 112163609419908) (lf 112163609419908)) (node (lf 15235375275) (lf 8560145024297365651492) (lf 15235375275) (lf 15235375275)) (lf 3440987))) (node (node (node (lf 581639) (lf 94567328546860) (lf 581639) (lf 581639)) (node (lf 59926403964965) (lf 918836583665713206) (lf 59926403964965) (lf 59926403964965)) (node (lf 5436465227) (lf 6125012663782550487052) (lf 5436465227) (lf 5436465227)) (node (lf 16712130791) (lf 972891881875308612) (lf 16712130791) (lf 16712130791))) (node (node (lf 14027202705) (lf 105558888153099) (lf 14027202705) (lf 14027202705)) (node (lf 12550824083) (lf 9372062984415078187066) (lf 12550824083) (lf 12550824083)) (node (lf 12765696388194831515674) (lf 1071975467966119948) (lf 12765696388194831515674) (lf 12765696388194831515674)) (lf 3350935)) (node (node (lf 18143888236565) (lf 900805692213329948) (lf 18143888236565) (lf 18143888236565)) (node (lf 1144019871287591070) (lf 123159932829786) (lf 1144019871287591070) (lf 1144019871287591070)) (node (lf 1859683) (lf 8191147086930162090010) (lf 1859683) (lf 1859683)) (lf 3506491)) (node (node (lf 12953329809) (lf 8265042159511796252716) (lf 12953329809) (lf 12953329809)) (node (lf 44535120453701) (lf 134704671359024) (lf 44535120453701) (lf 44535120453701)) (node (lf 8523735087) (lf 999900283486847014) (lf 8523735087) (lf 8523735087)) (lf 3211631))) (node (node (node (lf 42334217805837) (lf 11543863340) (lf 42334217805837) (lf 42334217805837)) (node (lf 103915460010125) (lf 981894675969933366) (lf 103915460010125) (lf 103915460010125)) (node (lf 14966972615) (lf 8781370831999322030092) (lf 14966972615) (lf 14966972615)) (lf 9445854497302812360888)) (node (node (lf 46732801122309) (lf 112155823800331) (lf 46732801122309) (lf 46732801122309)) (node (lf 11585104751532957909034) (lf 8043699260418551283784) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 15101305037) (lf 8560036929110215540756) (lf 15101305037) (lf 15101305037)) (lf 3326223)) (node (node (lf 121506840682637) (lf 8043645193033766928412) (lf 121506840682637) (lf 121506840682637)) (node (lf 141300197630113) (lf 134704671064076) (lf 141300197630113) (lf 141300197630113)) (node (lf 131407277777095) (lf 828753601639006240) (lf 131407277777095) (lf 131407277777095)) (lf 3211591)) (node (node (lf 12013854883) (lf 105557411676212) (lf 12013854883) (lf 12013854883)) (node (lf 128107668906181) (lf 130854232744046) (lf 128107668906181) (lf 128107668906181)) (node (lf 7449944113) (lf 1044936280029069354) (lf 7449944113) (lf 7449944113)) (lf 3408249)))) (node (node (node (node (lf 1204357) (lf 3539327) (lf 1204357) (lf 1204357)) (node (lf 126455515504802) (lf 1035933474257109044) (lf 126455515504802) (lf 126455515504802)) (node (lf 8043708269824413548682) (lf 118761215451216) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 111830139851395718072385586) (lf 999903583229689918) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 81605370723245044590002182) (lf 136347495333899) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 16040468655) (lf 15435874358) (lf 16040468655) (lf 16040468655)) (node (lf 1008921229322158224) (lf 828759097855049740) (lf 1008921229322158224) (lf 1008921229322158224)) (lf 2089087)) (node (node (lf 14564139157) (lf 139646433132555) (lf 14564139157) (lf 14564139157)) (node (lf 12953559213) (lf 13690896460) (lf 12953559213) (lf 12953559213)) (node (lf 140202699612367) (lf 972881983183503382) (lf 140202699612367) (lf 140202699612367)) (lf 3211553)) (node (node (lf 10671579287) (lf 8265123215508996046876) (lf 10671579287) (lf 10671579287)) (node (lf 15235375299) (lf 936833392740794394) (lf 15235375299) (lf 15235375299)) (node (lf 16644907238) (lf 6494019616045590200356) (lf 16644907238) (lf 16644907238)) (lf 3375445))) (node (node (node (lf 1155205) (lf 85767678558219) (lf 1155205) (lf 1155205)) (node (lf 11745468587) (lf 119852807929908) (lf 11745468587) (lf 11745468587)) (node (lf 130305886871693) (lf 7010429357724455305228) (lf 130305886871693) (lf 130305886871693)) (node (lf 2023543) (lf 127557845844072) (lf 2023543) (lf 2023543))) (node (node (lf 3288604689) (lf 864793387331960843) (lf 3288604689) (lf 3288604689)) (node (lf 106114751766673) (lf 12482936890) (lf 106114751766673) (lf 106114751766673)) (node (lf 12618104422856248672326) (lf 8191210129628363997196) (lf 12618104422856248672326) (lf 12618104422856248672326)) (lf 1148553160883421374)) (node (node (lf 120407060603027) (lf 1117015860944044043) (lf 120407060603027) (lf 120407060603027)) (node (lf 96114251522628260181950494) (lf 17046683732) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 123710025212065) (lf 8560036932408750424090) (lf 123710025212065) (lf 123710025212065)) (lf 3424565)) (node (node (lf 10805829789) (lf 1035922479140732972) (lf 10805829789) (lf 10805829789)) (node (lf 98530627489893313900199942) (lf 134702523793446) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 129757540335786) (lf 1044953871812460580) (lf 129757540335786) (lf 129757540335786)) (lf 3162463))) (node (node (node (lf 13422952580) (lf 837764098019508268) (lf 13422952580) (lf 13422952580)) (node (lf 11068532859376786292748) (lf 12482723894) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 5302214727) (lf 7010456379322219577356) (lf 5302214727) (lf 5302214727)) (node (lf 1693419988264583272) (lf 8781560015069509140550) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 10134659219) (lf 12885426187) (lf 10134659219) (lf 10134659219)) (node (lf 1387172460461703188) (lf 12885590080) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 122610245066955) (lf 5682272796012252938260) (lf 122610245066955) (lf 122610245066955)) (lf 3547567)) (node (node (lf 1279039888305635348) (lf 1035913683047710748) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 175926223028272) (lf 139652607492186) (lf 175926223028272) (lf 175926223028272)) (node (lf 1892579) (lf 7674701303260138422298) (lf 1892579) (lf 1892579)) (lf 3350935)) (node (node (lf 8265006124671624773776) (lf 112161729380396) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 12101532530700077023300) (lf 134703329247300) (lf 12101532530700077023300) (lf 12101532530700077023300)) (node (lf 17114718439) (lf 8560172046994641551398) (lf 17114718439) (lf 17114718439)) (lf 3375473))) (node (node (node (lf 95118293082253) (lf 102258474123275) (lf 95118293082253) (lf 95118293082253)) (node (lf 8707655931444491223180) (lf 13690830902) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 53331750395977) (lf 6272640659568023879692) (lf 53331750395977) (lf 53331750395977)) (lf 1040507)) (node (node (lf 10537312389) (lf 981896878281670732) (lf 10537312389) (lf 10537312389)) (node (lf 94905178124557991190806554) (lf 9150503904843137646664) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 1826911) (lf 8560181044298291658772) (lf 1826911) (lf 1826911)) (lf 3211543)) (node (node (lf 8117414157133615939732) (lf 900805693153017884) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 9445602264933595480224) (lf 1103473178103300116) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 9076870068535266394278) (lf 8560081971703559094304) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3424585)) (node (node (lf 8338730055520019054755) (lf 119852807667764) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 14564335817) (lf 1103509464806129726) (lf 14564335817) (lf 14564335817)) (node (lf 7047094321) (lf 7674755355251759988778) (lf 7047094321) (lf 7047094321)) (lf 3506553)))) (node (node (node (node (lf 1335435) (lf 85771235524636) (lf 1335435) (lf 1335435)) (node (lf 3288653861) (lf 109956934729780) (lf 3288653861) (lf 3288653861)) (node (lf 44535388921869) (lf 134705074339934) (lf 44535388921869) (lf 44535388921869)) (node (lf 2007219) (lf 936856486981271620) (lf 2007219) (lf 2007219))) (node (node (lf 1695889) (lf 102263909990454) (lf 1695889) (lf 1695889)) (node (lf 12819226791) (lf 1144050653250650166) (lf 12819226791) (lf 12819226791)) (node (lf 6107619411) (lf 8191147079233580695564) (lf 6107619411) (lf 6107619411)) (lf 14093884496544902398014)) (node (node (lf 1777849) (lf 1138774) (lf 1777849) (lf 1777849)) (node (lf 1564735) (lf 123158993305676) (lf 1564735) (lf 1564735)) (node (lf 1144037465621479582) (lf 6272613645666841002010) (lf 1144037465621479582) (lf 1144037465621479582)) (lf 3408169)) (node (node (lf 14966579351) (lf 123155772080156) (lf 14966579351) (lf 14966579351)) (node (lf 46734412161093) (lf 936836691275677728) (lf 46734412161093) (lf 46734412161093)) (node (lf 16644907208) (lf 828759099465662500) (lf 16644907208) (lf 16644907208)) (lf 3490133))) (node (node (node (lf 10000375941) (lf 1008892087766876188) (lf 10000375941) (lf 10000375941)) (node (lf 11745452195) (lf 14630469684) (lf 11745452195) (lf 11745452195)) (node (lf 130305886822541) (lf 5903633720499123699724) (lf 130305886822541) (lf 130305886822541)) (node (lf 8121147447) (lf 1071984267011932264) (lf 8121147447) (lf 8121147447))) (node (node (lf 10805715085) (lf 981886979388424203) (lf 10805715085) (lf 10805715085)) (node (lf 864788446912544912) (lf 1144016568389910586) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 16711950553) (lf 8560181039900245147660) (lf 16711950553) (lf 16711950553)) (lf 17249018081)) (node (node (lf 120409073901723) (lf 16643981319) (lf 120409073901723) (lf 120409073901723)) (node (lf 140200686117039) (lf 1117012562409111638) (lf 140200686117039) (lf 140200686117039)) (node (lf 123709890961617) (lf 7305676349792728727578) (lf 123709890961617) (lf 123709890961617)) (lf 3359031)) (node (node (lf 15100813471) (lf 102266124582956) (lf 15100813471) (lf 15100813471)) (node (lf 127007083520195) (lf 118758396878886) (lf 127007083520195) (lf 127007083520195)) (node (lf 892973) (lf 828759099599880230) (lf 892973) (lf 892973)) (lf 3408225))) (node (node (node (lf 352267) (lf 94567328809004) (lf 352267) (lf 352267)) (node (lf 103915460059301) (lf 105558888153142) (lf 103915460059301) (lf 103915460059301)) (node (lf 7449862223) (lf 8191048000041778364428) (lf 7449862223) (lf 7449862223)) (node (lf 141303956299993) (lf 8560289158177139441734) (lf 141303956299993) (lf 141303956299993))) (node (node (lf 10403111059) (lf 109956800512011) (lf 10403111059) (lf 10403111059)) (node (lf 11437512784544503578662) (lf 119859653066816) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 999920078253867210) (lf 7010456383720266088468) (lf 999920078253867210) (lf 999920078253867210)) (lf 3244301)) (node (node (lf 88521223397517) (lf 981870486713974812) (lf 88521223397517) (lf 88521223397517)) (node (lf 106115691389089) (lf 136354877866086) (lf 106115691389089) (lf 106115691389089)) (node (lf 61029942616135) (lf 8781559990880253329434) (lf 61029942616135) (lf 61029942616135)) (lf 3473729)) (node (node (lf 2886000675) (lf 11543429164) (lf 2886000675) (lf 2886000675)) (node (lf 128106595147973) (lf 114361558327376) (lf 128106595147973) (lf 128106595147973)) (node (lf 17114718383) (lf 8781587019075087368230) (lf 17114718383) (lf 17114718383)) (lf 3482023))) (node (node (node (lf 112710479093893) (lf 109960491499572) (lf 112710479093893) (lf 112710479093893)) (node (lf 1433647) (lf 126450682986550) (lf 1433647) (lf 1433647)) (node (lf 101553310987325458780586000) (lf 8191102043237306908684) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (lf 208915397509228)) (node (node (lf 10256777031044682629126) (lf 13690830859) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 105015911276715) (lf 13422477384) (lf 105015911276715) (lf 105015911276715)) (node (lf 53332690001999) (lf 5903651740395191353366) (lf 53332690001999) (lf 53332690001999)) (lf 3326231)) (node (node (lf 1302559) (lf 9150485866255372320796) (lf 1302559) (lf 1302559)) (node (lf 4765294659) (lf 936830094205911060) (lf 4765294659) (lf 4765294659)) (node (lf 9076870067985174806694) (lf 972881983854592032) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3342667)) (node (node (lf 3557138469) (lf 864793387331960884) (lf 3557138469) (lf 3557138469)) (node (lf 1663051) (lf 1044942873944719428) (lf 1663051) (lf 1663051)) (node (lf 1657384043480219696) (lf 118759605272624) (lf 1657384043480219696) (lf 1657384043480219696)) (lf 3375485)))) (node (node (node (node (lf 1597603) (lf 837755301926486044) (lf 1597603) (lf 1597603)) (node (lf 1333122667527847972) (lf 1035937872303685684) (lf 1333122667527847972) (lf 1333122667527847972)) (node (lf 44535388872717) (lf 134706148081774) (lf 44535388872717) (lf 44535388872717)) (node (lf 1859795) (lf 1044943977549987910) (lf 1859795) (lf 1859795))) (node (node (lf 1433759) (lf 5771804683) (lf 1433759) (lf 1433759)) (node (lf 35737416622125) (lf 8486367067296275890234) (lf 35737416622125) (lf 35737416622125)) (node (lf 1531287650685304900) (lf 882806691430170636) (lf 1531287650685304900) (lf 1531287650685304900)) (lf 140204310388959)) (node (node (lf 50031738740763) (lf 1008926172627337306) (lf 50031738740763) (lf 50031738740763)) (node (lf 69823350956091) (lf 704596) (lf 69823350956091) (lf 69823350956091)) (node (lf 1843297) (lf 972865490777276442) (lf 1843297) (lf 1843297)) (lf 3260715)) (node (node (lf 53330676293663) (lf 136349911810076) (lf 53330676293663) (lf 53330676293663)) (node (lf 112163609419970) (lf 792723702625468452) (lf 112163609419970) (lf 112163609419970)) (node (lf 15906463915) (lf 936849888569327652) (lf 15906463915) (lf 15906463915)) (lf 3424599))) (node (node (node (lf 13221666949) (lf 1116978478823964700) (lf 13221666949) (lf 13221666949)) (node (lf 1417261) (lf 16643981364) (lf 1417261) (lf 1417261)) (node (lf 8707854109071898132620) (lf 7453160222693544607756) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 7986798679) (lf 999917877283504190) (lf 7986798679) (lf 7986798679))) (node (node (lf 1450129) (lf 1144016568389681163) (lf 1450129) (lf 1450129)) (node (lf 3691421747) (lf 126456320278586) (lf 3691421747) (lf 3691421747)) (node (lf 52232909840411) (lf 8781559983183671934988) (lf 52232909840411) (lf 52232909840411)) (lf 3162371)) (node (node (lf 8043618172539944263818) (lf 17046790270) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 864796144299262110) (lf 16643981398) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 9445746397716005191840) (lf 8191120065332397817882) (lf 9445746397716005191840) (lf 9445746397716005191840)) (lf 3359035)) (node (node (lf 15100813469) (lf 8486367059599694495788) (lf 15100813469) (lf 15100813469)) (node (lf 126457260597442) (lf 1103509463463952426) (lf 126457260597442) (lf 126457260597442)) (node (lf 15906480301) (lf 891813892429758502) (lf 15906480301) (lf 15906480301)) (lf 3539297))) (node (node (node (lf 1400971) (lf 1008900880973791243) (lf 1400971) (lf 1400971)) (node (lf 97318390243469) (lf 1116998268757737526) (lf 97318390243469) (lf 97318390243469)) (node (lf 16040730831) (lf 6493974566855176880140) (lf 16040730831) (lf 16040730831)) (node (lf 141303956185273) (lf 8781695128555888640080) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 7748434236364146507923) (lf 1008916277022687304) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 16644571321) (lf 136352327729216) (lf 16644571321) (lf 16644571321)) (node (lf 999919527894007962) (lf 7010483405318030360596) (lf 999919527894007962) (lf 999919527894007962)) (lf 3211535)) (node (node (lf 121506572230805) (lf 1144000075715231772) (lf 121506572230805) (lf 121506572230805)) (node (lf 106115557105825) (lf 134705744666728) (lf 106115557105825) (lf 106115557105825)) (node (lf 56631493189671) (lf 8781587012478017601562) (lf 56631493189671) (lf 56631493189671)) (lf 3178821)) (node (node (lf 11476967587) (lf 136350985551916) (lf 11476967587) (lf 11476967587)) (node (lf 128107668906183) (lf 122058139721822) (lf 128107668906183) (lf 128107668906183)) (node (lf 7449976937) (lf 972874287944171562) (lf 7449976937) (lf 7449976937)) (lf 3424627))) (node (node (node (lf 7526974222789667537028) (lf 9328820276) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 3154468903) (lf 704566) (lf 3154468903) (lf 3154468903)) (node (lf 123709085556937) (lf 7010528436916257636364) (lf 123709085556937) (lf 123709085556937)) (lf 2105533)) (node (node (lf 12416458903) (lf 5772050443) (lf 12416458903) (lf 12416458903)) (node (lf 855787295844221098) (lf 8486484168583169130568) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 69825364451407) (lf 828753600967917590) (lf 69825364451407) (lf 69825364451407)) (lf 3277083)) (node (node (lf 6375612447) (lf 10469670940) (lf 6375612447) (lf 6375612447)) (node (lf 13356277955) (lf 936831193717538838) (lf 13356277955) (lf 13356277955)) (node (lf 860263) (lf 972891879459389472) (lf 860263) (lf 860263)) (lf 3457357)) (node (node (lf 11544076450) (lf 12482723892) (lf 11544076450) (lf 11544076450)) (node (lf 120410416455883) (lf 118760544362566) (lf 120410416455883) (lf 120410416455883)) (node (lf 974947) (lf 972881984928333872) (lf 974947) (lf 974947)) (lf 3473789))))) (node (node (node (node (node (lf 548883) (lf 3408255) (lf 548883) (lf 548883)) (node (lf 3691372583) (lf 105558888153140) (lf 3691372583) (lf 3691372583)) (node (lf 13893198019) (lf 999910175803162698) (lf 13893198019) (lf 13893198019)) (node (lf 1007667) (lf 882809992917844030) (lf 1007667) (lf 1007667))) (node (node (lf 90119) (lf 425995) (lf 90119) (lf 90119)) (node (lf 11879702699) (lf 14630469686) (lf 11879702699) (lf 11879702699)) (node (lf 8265082710607389065360) (lf 8191120057635816423436) (lf 8265082710607389065360) (lf 8265082710607389065360)) (lf 1941693)) (node (node (lf 14563942549) (lf 1138772) (lf 14563942549) (lf 14563942549)) (node (lf 12953559227) (lf 136352864600136) (lf 12953559227) (lf 12953559227)) (node (lf 123710025195679) (lf 118759605059606) (lf 123710025195679) (lf 123710025195679)) (lf 3490077)) (node (node (lf 10805829787) (lf 10469687324) (lf 10805829787) (lf 10805829787)) (node (lf 14161600707) (lf 765696607303057434) (lf 14161600707) (lf 14161600707)) (node (lf 8121032777) (lf 8781695102167609573408) (lf 8121032777) (lf 8121032777)) (lf 3244369))) (node (node (node (lf 4630618117) (lf 918820095219302428) (lf 4630618117) (lf 4630618117)) (node (lf 90067113590792198824411146) (lf 688180) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 114912724082829) (lf 5534689831825006821388) (lf 114912724082829) (lf 114912724082829)) (node (lf 958549) (lf 999913478834339920) (lf 958549) (lf 958549))) (node (node (lf 2214731789) (lf 1138742) (lf 2214731789) (lf 2214731789)) (node (lf 4362477613) (lf 109963645616186) (lf 4362477613) (lf 4362477613)) (node (lf 52232641470487) (lf 7305766414088694906892) (lf 52232641470487) (lf 52232641470487)) (lf 1153061708850118846)) (node (node (lf 102815008792731) (lf 1144034161448697946) (lf 102815008792731) (lf 102815008792731)) (node (lf 69823216705567) (lf 15033172052) (lf 69823216705567) (lf 69823216705567)) (node (lf 193520556703776) (lf 6272640667264605274138) (lf 193520556703776) (lf 193520556703776)) (lf 3522861)) (node (node (lf 10625756950164884652048) (lf 94563771777068) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 1630279) (lf 1044925281758674980) (lf 1630279) (lf 1630279)) (node (lf 130857723248842) (lf 972885282657959972) (lf 130857723248842) (lf 130857723248842)) (lf 3473755))) (node (node (node (lf 1187973) (lf 94561624227851) (lf 1187973) (lf 1187973)) (node (lf 26941055082509) (lf 102260219002934) (lf 26941055082509) (lf 26941055082509)) (node (lf 5436465223) (lf 6272586616372495335436) (lf 5436465223) (lf 5436465223)) (node (lf 17114783975) (lf 8560226106682844512324) (lf 17114783975) (lf 17114783975))) (node (node (lf 1543675923) (lf 981890277923356683) (lf 1543675923) (lf 1543675923)) (node (lf 102266595197074) (lf 109964048269376) (lf 102266595197074) (lf 102266595197074)) (node (lf 104576584825607806998102042) (lf 8560289126291302236172) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (lf 3449251)) (node (node (lf 18143888236557) (lf 85767544537116) (lf 18143888236557) (lf 18143888236557)) (node (lf 1144019321196232862) (lf 9150593986731289870426) (lf 1144019321196232862) (lf 1144019321196232862)) (node (lf 6913024067) (lf 936849887898239002) (lf 6913024067) (lf 6913024067)) (lf 3522875)) (node (node (lf 15100813457) (lf 109962706092076) (lf 15100813457) (lf 15100813457)) (node (lf 57729259987013) (lf 118759067967536) (lf 57729259987013) (lf 57729259987013)) (node (lf 69826438291535) (lf 1044936279760633894) (lf 69826438291535) (lf 69826438291535)) (lf 3244399))) (node (node (node (lf 80999653353768227677749252) (lf 1116987273641295883) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 130303739076749) (lf 1008916274136809526) (lf 130303739076749) (lf 130303739076749)) (node (lf 16040714439) (lf 6272631652368769122316) (lf 16040714439) (lf 16040714439)) (lf 9445854497302812229816)) (node (node (lf 10182836931262867980292) (lf 112159514853452) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 11585104751532957909018) (lf 8265060189303468556360) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 15101304989) (lf 936849887495585812) (lf 15101304989) (lf 15101304989)) (lf 3195157)) (node (node (lf 121506572181645) (lf 105563585773596) (lf 121506572181645) (lf 121506572181645)) (node (lf 7121298999747529801888) (lf 999876090942701580) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 131407277777063) (lf 972868789714862112) (lf 131407277777063) (lf 131407277777063)) (lf 3227975)) (node (node (lf 15235080355) (lf 112155286749236) (lf 15235080355) (lf 15235080355)) (node (lf 14564270277) (lf 936853183950094398) (lf 14564270277) (lf 14564270277)) (node (lf 7449747505) (lf 1071957877793341482) (lf 7449747505) (lf 7449747505)) (lf 3424633)))) (node (node (node (node (lf 1335429) (lf 774704900767711243) (lf 1335429) (lf 1335429)) (node (lf 15436406946) (lf 1144019866924613684) (lf 15436406946) (lf 15436406946)) (node (lf 1679437) (lf 999913474338046032) (lf 1679437) (lf 1679437)) (node (lf 2023669) (lf 1044939579503476798) (lf 2023669) (lf 2023669))) (node (node (lf 1187979) (lf 136348770959412) (lf 1187979) (lf 1187979)) (node (lf 11745452199) (lf 16643981366) (lf 11745452199) (lf 11745452199)) (node (lf 1008921229187940496) (lf 7453277316283856453644) (lf 1008921229187940496) (lf 1008921229187940496)) (lf 69826438225983)) (node (node (lf 1515681) (lf 119852807929867) (lf 1515681) (lf 1515681)) (node (lf 12953559197) (lf 1035940071327039564) (lf 12953559197) (lf 12953559197)) (node (lf 140202699612319) (lf 8191291199919214952470) (lf 140202699612319) (lf 140202699612319)) (lf 3244321)) (node (node (lf 12819095707) (lf 119857237147676) (lf 12819095707) (lf 12819095707)) (node (lf 1613893) (lf 1103509462390210586) (lf 1613893) (lf 1613893)) (node (lf 15638249672) (lf 7010528450110397169700) (lf 15638249672) (lf 15638249672)) (lf 3391829))) (node (node (node (lf 1220741) (lf 981870486713761803) (lf 1220741) (lf 1220741)) (node (lf 102815948431523) (lf 704564) (lf 102815948431523) (lf 102815948431523)) (node (lf 121510062301381) (lf 972858892767887372) (lf 121510062301381) (lf 121510062301381)) (node (lf 8523817079) (lf 130856380727406) (lf 8523817079) (lf 8523817079))) (node (node (lf 5436088337) (lf 918836583665713163) (lf 5436088337) (lf 5436088337)) (node (lf 864788446912544912) (lf 1035930175722389562) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 12618104422856248672278) (lf 8191237151226128269324) (lf 12618104422856248672278) (lf 12618104422856248672278)) (lf 17249067257)) (node (node (lf 120409073885339) (lf 1144037459110920203) (lf 120409073885339) (lf 120409073885339)) (node (lf 106115691405487) (lf 1144040757645852756) (lf 106115691405487) (lf 106115691405487)) (node (lf 123710025179345) (lf 6494019610548032061466) (lf 123710025179345) (lf 123710025179345)) (lf 3473717)) (node (node (lf 106113677910173) (lf 864785690750533676) (lf 106113677910173) (lf 106113677910173)) (node (lf 98531217785703672605851654) (lf 101166210834470) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 130857051963562) (lf 8560289139485441769508) (lf 130857051963562) (lf 130857051963562)) (lf 3318163))) (node (node (node (lf 1138699) (lf 864785690750451723) (lf 1138699) (lf 1138699)) (node (lf 11068532859376786243596) (lf 1035930175722176566) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 6375989323) (lf 7453178237092054122508) (lf 6375989323) (lf 6375989323)) (node (lf 206716307161204) (lf 972891882009526342) (lf 206716307161204) (lf 206716307161204))) (node (node (lf 10403094675) (lf 12886040640) (lf 10403094675) (lf 10403094675)) (node (lf 11363716796102272647188) (lf 1144019866924777536) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 122610245066907) (lf 5903633724897170210836) (lf 122610245066907) (lf 122610245066907)) (lf 3383707)) (node (node (lf 1279039888305635340) (lf 837755296490635292) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 175926223028256) (lf 126458870415456) (lf 175926223028256) (lf 175926223028256)) (node (lf 1859779) (lf 7453376403172240179226) (lf 1859779) (lf 1859779)) (lf 3375425)) (node (node (lf 1335331) (lf 94563772039212) (lf 1335331) (lf 1335331)) (node (lf 1477237857751474246) (lf 134703463465030) (lf 1477237857751474246) (lf 1477237857751474246)) (node (lf 16040911055) (lf 8191246172719034187814) (lf 16040911055) (lf 16040911055)) (lf 3408241))) (node (node (node (lf 112710479126669) (lf 102263909990452) (lf 112710479126669) (lf 112710479126669)) (node (lf 8707709976289488486540) (lf 1144026463994478646) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 5436448841) (lf 828753600296828940) (lf 5436448841) (lf 5436448841)) (lf 1007707)) (node (node (lf 85771907383428) (lf 1008918473160097803) (lf 85771907383428) (lf 85771907383428)) (node (lf 105016045559979) (lf 109956934828104) (lf 105016045559979) (lf 105016045559979)) (node (lf 53332690034775) (lf 972891878654083092) (lf 53332690034775) (lf 53332690034775)) (lf 3227927)) (node (node (lf 8117414157133615939724) (lf 8043681221830785957916) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 9445602264933327044768) (lf 1103478675661520916) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 8781695141208057757862) (lf 8781442900588476366880) (lf 8781695141208057757862) (lf 8781695141208057757862)) (lf 3162443)) (node (node (lf 1351717) (lf 442420) (lf 1351717) (lf 1351717)) (node (lf 15638077641) (lf 134704671522884) (lf 15638077641) (lf 15638077641)) (node (lf 1657385143260479568) (lf 8191291210914331230250) (lf 1657385143260479568) (lf 1657385143260479568)) (lf 3539321)))) (node (node (node (node (lf 1597579) (lf 85765531074571) (lf 1597579) (lf 1597579)) (node (lf 7046750245) (lf 981894675969933364) (lf 7046750245) (lf 7046750245)) (node (lf 42336231399437) (lf 122060287205470) (lf 42336231399437) (lf 42336231399437)) (node (lf 2023651) (lf 1044942878038360132) (lf 2023651) (lf 2023651))) (node (node (lf 1302667) (lf 105557411676171) (lf 1302667) (lf 1302667)) (node (lf 16040452263) (lf 7527136375461634375738) (lf 16040452263) (lf 16040452263)) (node (lf 14698569923) (lf 8560081960708442816524) (lf 14698569923) (lf 14698569923)) (lf 141304358887647)) (node (node (lf 972878685320429716) (lf 136347495612427) (lf 972878685320429716) (lf 972878685320429716)) (node (lf 35738356244535) (lf 126457528238156) (lf 35738356244535) (lf 35738356244535)) (node (lf 9371954918371161129118) (lf 7010483408616565243930) (lf 9371954918371161129118) (lf 9371954918371161129118)) (lf 3457321)) (node (node (lf 14966841503) (lf 8486511165991677591580) (lf 14966841503) (lf 14966841503)) (node (lf 11953832472922519257092) (lf 134704671227936) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 16040960227) (lf 972874287541518372) (lf 16040960227) (lf 16040960227)) (lf 3539285))) (node (node (node (lf 11074117765) (lf 10469212167) (lf 11074117765) (lf 11074117765)) (node (lf 12550791339) (lf 1117012562409111604) (lf 12550791339) (lf 12550791339)) (node (lf 8707854109071898132676) (lf 6272568601973985820684) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 8523800679) (lf 972886383914434622) (lf 8523800679) (lf 8523800679))) (node (node (lf 11879456909) (lf 12482723847) (lf 11879456909) (lf 11879456909)) (node (lf 105564995960976) (lf 119859250413626) (lf 105564995960976) (lf 105564995960976)) (node (lf 16711885001) (lf 8781541968785162420236) (lf 16711885001) (lf 16711885001)) (lf 17249018049)) (node (node (lf 120409073868947) (lf 16643981323) (lf 120409073868947) (lf 120409073868947)) (node (lf 140200686117023) (lf 15033172054) (lf 140200686117023) (lf 140200686117023)) (node (lf 141302345441489) (lf 7453250302382673575962) (lf 141302345441489) (lf 141302345441489)) (lf 3408183)) (node (node (lf 123708011454623) (lf 864785692227010604) (lf 123708011454623) (lf 123708011454623)) (node (lf 127007486189767) (lf 1103509463195516966) (lf 127007486189767) (lf 127007486189767)) (node (lf 7315497005) (lf 972874287675736102) (lf 7315497005) (lf 7315497005)) (lf 3440993))) (node (node (node (lf 614411) (lf 94563771711499) (lf 614411) (lf 614411)) (node (lf 95119232770189) (lf 981890277923356726) (lf 95119232770189) (lf 95119232770189)) (node (lf 14027448523) (lf 8559982881516640485388) (lf 14027448523) (lf 14027448523)) (node (lf 141303956299961) (lf 8781650087062056714310) (lf 141303956299961) (lf 141303956299961))) (node (node (lf 12013723795) (lf 981894675969933323) (lf 12013723795) (lf 12013723795)) (node (lf 11437512784544503578646) (lf 9150566950839874437184) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 999920078253867162) (lf 972862191839690772) (lf 999920078253867162) (lf 999920078253867162)) (lf 3260685)) (node (node (lf 103914654638235) (lf 1008892084880850972) (lf 103914654638235) (lf 103914654638235)) (node (lf 141300197744825) (lf 139653412798566) (lf 141300197744825) (lf 141300197744825)) (node (lf 61029942616103) (lf 972891879056736282) (lf 61029942616103) (lf 61029942616103)) (lf 3506497)) (node (node (lf 3422871587) (lf 119858310889516) (lf 3422871587) (lf 3422871587)) (node (lf 13490512069) (lf 16443441336) (lf 13490512069) (lf 13490512069)) (node (lf 140203773452495) (lf 8560289140584953397286) (lf 140203773452495) (lf 140203773452495)) (lf 3506545))) (node (node (node (lf 112711552835717) (lf 112155286732811) (lf 112711552835717) (lf 112711552835717)) (node (lf 3288719403) (lf 139646433132598) (lf 3288719403) (lf 3288719403)) (node (lf 114912858317001) (lf 8560036924712169029644) (lf 114912858317001) (lf 114912858317001)) (lf 2105589)) (node (node (lf 10256777044238822162438) (lf 13691347020) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 105015911276699) (lf 1117002666804428872) (lf 105015911276699) (lf 105015911276699)) (node (lf 69825498701911) (lf 7674566193072293806102) (lf 69825498701911) (lf 69825498701911)) (lf 3162395)) (node (node (lf 2214846491) (lf 8265060165114212745244) (lf 2214846491) (lf 2214846491)) (node (lf 5033730115) (lf 134704671129620) (lf 5033730115) (lf 5033730115)) (node (lf 1908841) (lf 8560145022098342395936) (lf 1908841) (lf 1908841)) (lf 3375437)) (node (node (lf 3020201989) (lf 900822184887795764) (lf 3020201989) (lf 3020201989)) (node (lf 99739700883462732043010058) (lf 936857581996605510) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 958563) (lf 999900284157935664) (lf 958563) (lf 958563)) (lf 3391869)))) (node (node (node (node (lf 873787397950750852) (lf 864776894657298443) (lf 873787397950750852) (lf 873787397950750852)) (node (lf 162734700625958) (lf 1117002666804314164) (lf 162734700625958) (lf 162734700625958)) (node (lf 12249124497688531386436) (lf 130856380227694) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 1859763) (lf 1071965575314260038) (lf 1859763) (lf 1859763))) (node (node (lf 1695903) (lf 119852807667723) (lf 1695903) (lf 1695903)) (node (lf 401455) (lf 9150449853951027707962) (lf 401455) (lf 401455)) (node (lf 1531287650685304852) (lf 909828289194442764) (lf 1531287650685304852) (lf 1531287650685304852)) (lf 140204310388927)) (node (node (lf 85231410240267290920763402) (lf 14630469643) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 69823350956087) (lf 126450683002964) (lf 69823350956087) (lf 69823350956087)) (node (lf 53332689952801) (lf 8560009910810986151962) (lf 53332689952801) (lf 53332689952801)) (lf 3375405)) (node (node (lf 53328528777233) (lf 139648446742556) (lf 53328528777233) (lf 53328528777233)) (node (lf 918844288368394372) (lf 134702523777060) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 16040878283) (lf 118759605174308) (lf 16040878283) (lf 16040878283)) (lf 3490135))) (node (node (node (lf 13221798021) (lf 1144000075715018763) (lf 13221798021) (lf 13221798021)) (node (lf 26941055131685) (lf 17046683700) (lf 26941055131685) (lf 26941055131685)) (node (lf 8707854107422429315212) (lf 8191029985643268849676) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 7986798647) (lf 1044953873557291070) (lf 7986798647) (lf 7986798647))) (node (node (lf 1712273) (lf 900825483422728203) (lf 1712273) (lf 1712273)) (node (lf 3959857203) (lf 136351925076026) (lf 3959857203) (lf 3959857203)) (node (lf 12765696389844703002698) (lf 8191291194421656813580) (lf 12765696389844703002698) (lf 12765696389844703002698)) (lf 3195139)) (node (node (lf 8043618171440365453450) (lf 7084324429206577840156) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 1144019871287689390) (lf 17046683734) (lf 1144019871287689390) (lf 1144019871287689390)) (node (lf 9445746397716005126304) (lf 8781415875692177211418) (lf 9445746397716005126304) (lf 9445746397716005126304)) (lf 3391803)) (node (node (lf 106113677893777) (lf 9150449846254446313516) (lf 106113677893777) (lf 106113677893777)) (node (lf 126457663258823) (lf 101166881873968) (lf 126457663258823) (lf 126457663258823)) (node (lf 1957999) (lf 909828290939273254) (lf 1957999) (lf 1957999)) (lf 3309923))) (node (node (node (lf 1663115) (lf 1008900883859898412) (lf 1663115) (lf 1663115)) (node (lf 130304007577765) (lf 1144019866924613686) (lf 130304007577765) (lf 130304007577765)) (node (lf 13893198023) (lf 7010483400919983849484) (lf 13893198023) (lf 13893198023)) (node (lf 141303956054201) (lf 1071984269159415912) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 1220629) (lf 13422362635) (lf 1220629) (lf 1220629)) (node (lf 1531963) (lf 139650862661696) (lf 1531963) (lf 1531963)) (node (lf 15101305051) (lf 972865490374623252) (lf 15101305051) (lf 15101305051)) (lf 3244303)) (node (node (lf 103914386186381) (lf 7379535384781250838556) (lf 103914386186381) (lf 103914386186381)) (node (lf 106115288670369) (lf 134702523580428) (lf 106115288670369) (lf 106115288670369)) (node (lf 61029808136231) (lf 8781650062872800903194) (lf 61029808136231) (lf 61029808136231)) (lf 3195205)) (node (node (lf 12013838499) (lf 139649520484396) (lf 12013838499) (lf 12013838499)) (node (lf 14564270279) (lf 134705745166440) (lf 14564270279) (lf 14564270279)) (node (lf 7449976913) (lf 8560081977201117233194) (lf 7449976913) (lf 7449976913)) (lf 3506547))) (node (node (node (lf 7527046280383705464964) (lf 5771788299) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 4228243499) (lf 126450683002934) (lf 4228243499) (lf 4228243499)) (node (lf 114912724066449) (lf 7305676342096147333132) (lf 114912724066449) (lf 114912724066449)) (lf 2007277)) (node (node (lf 14563942551) (lf 119852807913483) (lf 14563942551) (lf 14563942551)) (node (lf 855787295844221082) (lf 9150566955237920948296) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 105784551419033653416149022) (lf 8191120063133374562326) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 3375389)) (node (node (lf 2080595991) (lf 1035913683047972892) (lf 2080595991) (lf 2080595991)) (node (lf 13624713411) (lf 134704671146006) (lf 13624713411) (lf 13624713411)) (node (lf 8121032807) (lf 8560226086891635212320) (lf 8121032807) (lf 8121032807)) (lf 3490125)) (node (node (lf 94569074278532) (lf 1035930175722176564) (lf 94569074278532) (lf 94569074278532)) (node (lf 13893214411) (lf 999907976779907142) (lf 13893214411) (lf 13893214411)) (node (lf 974931) (lf 8560145030894435418160) (lf 974931) (lf 974931)) (lf 3506557))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3441023) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 6912663591) (lf 981890277923356724) (lf 6912663591) (lf 6912663591)) (node (lf 14698537163) (lf 1103509465611436106) (lf 14698537163) (lf 14698537163)) (node (lf 811059) (lf 936853188446388286) (lf 811059) (lf 811059))) (node (node (lf 253963) (lf 1138740) (lf 253963) (lf 253963)) (node (lf 11879702695) (lf 1117012562409111606) (lf 11879702695) (lf 11879702695)) (node (lf 941365585509941392) (lf 8560054939110678544396) (lf 941365585509941392) (lf 941365585509941392)) (lf 1810621)) (node (node (lf 1515669) (lf 136347495596043) (lf 1515669) (lf 1515669)) (node (lf 12685107373) (lf 139651399532616) (lf 12685107373) (lf 12685107373)) (node (lf 140202833862863) (lf 1044936278686892054) (lf 140202833862863) (lf 140202833862863)) (lf 3522845)) (node (node (lf 12819112095) (lf 1035913683047989276) (lf 12819112095) (lf 12819112095)) (node (lf 15235342531) (lf 101165405528090) (lf 15235342531) (lf 15235342531)) (node (lf 136904835915977) (lf 6272640672762163413028) (lf 136904835915977) (lf 136904835915977)) (lf 3260753))) (node (node (node (lf 2483200005) (lf 85767544340491) (lf 2483200005) (lf 2483200005)) (node (lf 10994466657705893576714) (lf 126450682986548) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 112713566560397) (lf 6272559594774731063308) (lf 112713566560397) (lf 112713566560397)) (node (lf 958517) (lf 1044949475108126800) (lf 958517) (lf 958517))) (node (node (lf 3288473613) (lf 136347495350283) (lf 3288473613) (lf 3288473613)) (node (lf 532529) (lf 112162668904506) (lf 532529) (lf 532529)) (node (lf 47834326425623) (lf 7453340366678639755276) (lf 47834326425623) (lf 47834326425623)) (lf 1153061708849987774)) (node (node (lf 120407194837147) (lf 15033171975) (lf 120407194837147) (lf 120407194837147)) (node (lf 69823216672799) (lf 15435874388) (lf 69823216672799) (lf 69823216672799)) (node (lf 123710025212121) (lf 828753601236353050) (lf 123710025212121) (lf 123710025212121)) (lf 3375413)) (node (node (lf 10625756967207516225552) (lf 981879282806980652) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 56630687899719) (lf 792724802137096230) (lf 56630687899719) (lf 56630687899719)) (node (lf 130857723248810) (lf 972886382169604132) (lf 130857723248810) (lf 130857723248810)) (lf 3490139))) (node (node (node (lf 1646725) (lf 94567328563244) (lf 1646725) (lf 1646725)) (node (lf 11068262641749675245580) (lf 102260353220662) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 6376005711) (lf 6493947545257412608012) (lf 6376005711) (lf 6376005711)) (node (lf 2039929) (lf 1044953873959944260) (lf 2039929) (lf 2039929))) (node (node (lf 1812111379) (lf 1008911876090232843) (lf 1812111379) (lf 1812111379)) (node (lf 29140480991253) (lf 112163071557696) (lf 29140480991253) (lf 29140480991253)) (node (lf 122610379350219) (lf 8781650055176219508748) (lf 122610379350219) (lf 122610379350219)) (lf 3482023)) (node (node (lf 15944730714125) (lf 85767678754844) (lf 15944730714125) (lf 15944730714125)) (node (lf 1581121) (lf 126458467762266) (lf 1581121) (lf 1581121)) (node (lf 6913024035) (lf 999900282681540634) (lf 6913024035) (lf 6913024035)) (lf 3162431)) (node (node (lf 15101075617) (lf 9150485875051465343020) (lf 15101075617) (lf 15101075617)) (node (lf 57729796874311) (lf 1103509463866605616) (lf 57729796874311) (lf 57729796874311)) (node (lf 69826438291503) (lf 1071957877524906022) (lf 69826438291503) (lf 69826438291503)) (lf 3285391))) (node (node (node (lf 81000833945388945089052676) (lf 1144008871808172043) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 6936768500368374268044) (lf 13422362678) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 16040845519) (lf 972867688861040652) (lf 16040845519) (lf 16040845519)) (lf 9187586568371679461560)) (node (node (lf 10182981046450943836164) (lf 112155958018059) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 11585104751532957843482) (lf 112163608428616) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 14832738461) (lf 1044936278552674324) (lf 14832738461) (lf 14832738461)) (lf 3227925)) (node (node (lf 6936696433977169445004) (lf 8486367050803601473564) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 9445602264933595545776) (lf 1071933684980760588) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 135805324288199) (lf 7674638256163890004000) (lf 135805324288199) (lf 135805324288199)) (lf 3342663)) (node (node (lf 12013887651) (lf 5637586996) (lf 12013887651) (lf 12013887651)) (node (lf 15638012101) (lf 134704671473726) (lf 15638012101) (lf 15638012101)) (node (lf 7315726417) (lf 7453340383171314171946) (lf 7315726417) (lf 7315726417)) (lf 3449251)))) (node (node (node (node (lf 1597573) (lf 774704907143184412) (lf 1597573) (lf 1597573)) (node (lf 15436464295) (lf 918844280247222324) (lf 15436464295) (lf 15436464295)) (node (lf 44535388921925) (lf 1103509466014089296) (lf 44535388921925) (lf 44535388921925)) (node (lf 2007267) (lf 1071961177267748926) (lf 2007267) (lf 2007267))) (node (node (lf 1302673) (lf 139646432870411) (lf 1302673) (lf 1302673)) (node (lf 12819226795) (lf 17046683702) (lf 12819226795) (lf 12819226795)) (node (lf 5839167571) (lf 7674638245168773726220) (lf 5839167571) (lf 5839167571)) (lf 14093884496544902529118)) (node (node (lf 1777825) (lf 123151745466379) (lf 1777825) (lf 1777825)) (node (lf 12684992669) (lf 13690912844) (lf 12684992669) (lf 12684992669)) (node (lf 1144037465621479630) (lf 1044953870872936470) (lf 1144037465621479630) (lf 1144037465621479630)) (lf 3277089)) (node (node (lf 14966579355) (lf 9150566931048665137180) (lf 14966579355) (lf 14966579355)) (node (lf 46734143692867) (lf 134702523744288) (lf 46734143692867) (lf 46734143692867)) (node (lf 136355080093896) (lf 972870989006585892) (lf 136355080093896) (lf 136355080093896)) (lf 3424597))) (node (node (node (lf 1351813) (lf 1008892084880637959) (lf 1351813) (lf 1351813)) (node (lf 11611234467) (lf 126450683002932) (lf 11611234467) (lf 11611234467)) (node (lf 114912724033677) (lf 8559955859918876213260) (lf 114912724033677) (lf 114912724033677)) (node (lf 8121147495) (lf 1044957171689521246) (lf 8121147495) (lf 8121147495))) (node (node (lf 5436219409) (lf 102260219002891) (lf 5436219409) (lf 5436219409)) (node (lf 105564995961004) (lf 1144016568389894202) (lf 105564995961004) (lf 105564995961004)) (node (lf 136904298930377) (lf 7453376395475658784780) (lf 136904298930377) (lf 136904298930377)) (lf 17249067233)) (node (node (lf 102815008776339) (lf 1144037459983581280) (lf 102815008776339) (lf 102815008776339)) (node (lf 106115691405471) (lf 1008926169741606998) (lf 106115691405471) (lf 106115691405471)) (node (lf 141302345490649) (lf 828755800259641370) (lf 141302345490649) (lf 141302345490649)) (lf 3506485)) (node (node (lf 123705863954589) (lf 918828887084285996) (lf 123705863954589) (lf 123705863954589)) (node (lf 98531217821735768226848774) (lf 936839990213214246) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 1941613) (lf 828755801064947750) (lf 1941613) (lf 1941613)) (lf 3342687))) (node (node (node (lf 106507) (lf 918828887084204043) (lf 106507) (lf 106507)) (node (lf 97318390292645) (lf 1116994970222805046) (lf 97318390292645) (lf 97318390292645)) (node (lf 6375989319) (lf 7674539165976971395084) (lf 6375989319) (lf 6375989319)) (node (lf 206716307144808) (lf 8781587036667273412678) (lf 206716307144808) (lf 206716307144808))) (node (node (lf 12013707411) (lf 1144019866924613643) (lf 12013707411) (lf 12013707411)) (node (lf 1387172460461588500) (lf 12885606464) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 122610245001371) (lf 6125012668180596998164) (lf 122610245001371) (lf 122610245001371)) (lf 3178765)) (node (node (lf 1279038238836817932) (lf 85767544553500) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 175926222913568) (lf 136354475212896) (lf 175926222913568) (lf 175926222913568)) (node (lf 1859747) (lf 8560181047596826542106) (lf 1859747) (lf 1859747)) (lf 3408193)) (node (node (lf 2617548835) (lf 981879282807242796) (lf 2617548835) (lf 2617548835)) (node (lf 114912455614661) (lf 108864000188486) (lf 114912455614661) (lf 114912455614661)) (node (lf 16040911023) (lf 972891879862042662) (lf 16040911023) (lf 16040911023)) (lf 3441009))) (node (node (node (lf 112711552868493) (lf 105557411659787) (lf 112711552868493) (lf 112711552868493)) (node (lf 8707709974640019669132) (lf 119852807913526) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 6510223437) (lf 7305658327697637818380) (lf 6510223437) (lf 6510223437)) (lf 1007675)) (node (node (lf 1237015) (lf 1008918476045942860) (lf 1237015) (lf 1237015)) (node (lf 105016045559963) (lf 981894675970031688) (lf 105016045559963) (lf 105016045559963)) (node (lf 53332690034767) (lf 8191291198819703324692) (lf 53332690034767) (lf 53332690034767)) (lf 3277079)) (node (node (lf 8117414155484147122316) (lf 8265042150715703230492) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 9445602263833815416992) (lf 134702523645972) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 9076843046387410583718) (lf 936849888300892192) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 3195211)) (node (node (lf 3557072931) (lf 126450682740788) (lf 3557072931) (lf 3557072931)) (node (lf 15638143177) (lf 118760410144836) (lf 15638143177) (lf 15638143177)) (node (lf 1657385143260479536) (lf 855785096081817648) (lf 1657385143260479536) (lf 1657385143260479536)) (lf 3187075)))) (node (node (node (node (lf 1335443) (lf 85771235541020) (lf 1335443) (lf 1335443)) (node (lf 7046832167) (lf 1008916274136809524) (lf 7046832167) (lf 7046832167)) (node (lf 59928551710733) (lf 134705745428584) (lf 59928551710733) (lf 59928551710733)) (node (lf 2023635) (lf 936857586492899398) (lf 2023635) (lf 2023635))) (node (node (lf 1433739) (lf 112155286749195) (lf 1433739) (lf 1433739)) (node (lf 16040583343) (lf 864793388808405050) (lf 16040583343) (lf 16040583343)) (node (lf 14698569875) (lf 8781442889593360089100) (lf 14698569875) (lf 14698569875)) (lf 141304358887615)) (node (node (lf 1269787) (lf 139646433148939) (lf 1269787) (lf 1269787)) (node (lf 35738356244527) (lf 136353133035596) (lf 35738356244527) (lf 35738356244527)) (node (lf 1144037465621381278) (lf 7453205266386399789082) (lf 1144037465621381278) (lf 1144037465621381278)) (lf 3195179)) (node (node (lf 1318945) (lf 9371954881531346681884) (lf 1318945) (lf 1318945)) (node (lf 112713432342723) (lf 999887086058979360) (lf 112713432342723) (lf 112713432342723)) (node (lf 16040960203) (lf 8560081973902582349860) (lf 16040960203) (lf 16040960203)) (lf 3359063))) (node (node (node (lf 13221601413) (lf 10469212171) (lf 13221601413) (lf 13221601413)) (node (lf 12550758563) (lf 15033172020) (lf 12550758563) (lf 12550758563)) (node (lf 8117504253868195217548) (lf 828744804203675660) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 8523800663) (lf 972891881472655422) (lf 8523800663) (lf 8523800663))) (node (node (lf 14026940557) (lf 12482723851) (lf 14026940557) (lf 14026940557)) (node (lf 105564995944592) (lf 9150566947541339553850) (lf 105564995944592) (lf 105564995944592)) (node (lf 136354476007624) (lf 8191264172823892541452) (lf 136354476007624) (lf 136354476007624)) (lf 17248821441)) (node (node (lf 6862900449933387776138) (lf 16644137080) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 140200551866543) (lf 1144037459110920278) (lf 140200551866543) (lf 140200551866543)) (node (lf 9445746397716005191888) (lf 7674611231267590848538) (lf 9445746397716005191888) (lf 9445746397716005191888)) (lf 3424567)) (node (node (lf 10805813393) (lf 8265006130714777223212) (lf 10805813393) (lf 10805813393)) (node (lf 113263121064130) (lf 1044926381270302758) (lf 113263121064130) (lf 113263121064130)) (node (lf 1941709) (lf 855785095410728998) (lf 1941709) (lf 1941709)) (lf 3490145))) (node (node (node (lf 1155211) (lf 981879282806915083) (lf 1155211) (lf 1155211)) (node (lf 103915460059277) (lf 12885426230) (lf 103915460059277) (lf 103915460059277)) (node (lf 14027448519) (lf 8781343810401557757964) (lf 14027448519) (lf 14027448519)) (node (lf 136905775456441) (lf 1044953874765250640) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 12013756563) (lf 981894679258415176) (lf 12013756563) (lf 12013756563)) (node (lf 11437512780695877238806) (lf 123158187999296) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 999920078253801626) (lf 8559982885914686996500) (lf 999920078253801626) (lf 999920078253801626)) (lf 3326221)) (node (node (lf 121506840682651) (lf 10469425180) (lf 121506840682651) (lf 121506840682651)) (node (lf 106115691323553) (lf 139654620758136) (lf 106115691323553) (lf 106115691323553)) (node (lf 57731273252903) (lf 8191291202118238208026) (lf 57731273252903) (lf 57731273252903)) (lf 3522881)) (node (node (lf 3422904355) (lf 123156845821996) (lf 3422904355) (lf 3422904355)) (node (lf 128107132035271) (lf 14497022075) (lf 128107132035271) (lf 128107132035271)) (node (lf 140203773452463) (lf 8781650069469870669862) (lf 140203773452463) (lf 140203773452463)) (lf 3359091))) (node (node (node (lf 112711552966797) (lf 112159514787892) (lf 112711552966797) (lf 112711552966797)) (node (lf 4228259887) (lf 119852807929910) (lf 4228259887) (lf 4228259887)) (node (lf 123709085573325) (lf 8781397853597086302220) (lf 123709085573325) (lf 123709085573325)) (lf 2105581)) (node (node (lf 10604437650) (lf 1117004865827602443) (lf 10604437650) (lf 10604437650)) (node (lf 105015911211163) (lf 8265123239698251857992) (lf 105015911211163) (lf 105015911211163)) (node (lf 69825498701903) (lf 8560009908611962896406) (lf 69825498701903) (lf 69825498701903)) (lf 3195163)) (node (node (lf 2214846487) (lf 112160655638556) (lf 2214846487) (lf 2214846487)) (node (lf 6644342851) (lf 134702523662358) (lf 6644342851) (lf 6644342851)) (node (lf 8121032807) (lf 8781505950983259668512) (lf 8121032807) (lf 8121032807)) (lf 3391821)) (node (node (lf 3557072901) (lf 102260353220660) (lf 3557072901) (lf 3557072901)) (node (lf 12175202411205714526218) (lf 936857582399258694) (lf 12175202411205714526218) (lf 12175202411205714526218)) (node (lf 958547) (lf 1044936280431722544) (lf 958547) (lf 958547)) (lf 3416479)))) (node (node (node (node (lf 1089541) (lf 900805692213133323) (lf 1089541) (lf 1089541)) (node (lf 162734700625956) (lf 13690830900) (lf 162734700625956) (lf 162734700625956)) (node (lf 12248998395249496195084) (lf 1103509466953613406) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 1728691) (lf 936859785516154954) (lf 1728691) (lf 1728691))) (node (node (lf 1695919) (lf 119856096297014) (lf 1695919) (lf 1695919)) (node (lf 4362477613) (lf 900822185827434554) (lf 4362477613) (lf 4362477613)) (node (lf 12544308434414017740820) (lf 936849886958714892) (lf 12544308434414017740820) (lf 12544308434414017740820)) (lf 140204310257855)) (node (node (lf 85232590831888008332066826) (lf 14630871130) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 69823350956063) (lf 136347495612500) (lf 69823350956063) (lf 69823350956063)) (node (lf 193520556818512) (lf 6272631660065350516762) (lf 193520556818512) (lf 193520556818512)) (lf 3391789)) (node (node (lf 53330676293661) (lf 9371981903129110954012) (lf 53330676293661) (lf 53330676293661)) (node (lf 109964384813188) (lf 101166076616740) (lf 109964384813188) (lf 109964384813188)) (node (lf 16040878251) (lf 999900283352629284) (lf 16040878251) (lf 16040878251)) (lf 3359067))) (node (node (node (lf 188423) (lf 1144000076588236828) (lf 188423) (lf 188423)) (node (lf 26941055131661) (lf 1144040757645852724) (lf 26941055131661) (lf 26941055131661)) (node (lf 8707854109071898083468) (lf 8781325796003048243212) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 7986667575) (lf 972886384317087812) (lf 7986667575) (lf 7986667575))) (node (node (lf 11879587985) (lf 918839882200645643) (lf 11879587985) (lf 11879587985)) (node (lf 3959873587) (lf 139650460008506) (lf 3959873587) (lf 3959873587)) (node (lf 12765696389844703002650) (lf 8781587004781436207116) (lf 12765696389844703002650) (lf 12765696389844703002650)) (lf 3260675)) (node (node (lf 8043618172539877081226) (lf 8043555121041219354652) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 1144019871287689374) (lf 1144040757645852758) (lf 1144019871287689374) (lf 1144019871287689374)) (node (lf 9445746397715736690848) (lf 7453277323980437848090) (lf 9445746397715736690848) (lf 9445746397715736690848)) (lf 3440955)) (node (node (lf 123705863938193) (lf 9371810775139363586092) (lf 123705863938193) (lf 123705863938193)) (node (lf 126457663250626) (lf 134702523875376) (lf 126457663250626) (lf 126457663250626)) (node (lf 8523735143) (lf 936849888703545382) (lf 8523735143) (lf 8523735143)) (lf 3359079))) (node (node (node (lf 1155085) (lf 11543085063) (lf 1155085) (lf 1155085)) (node (lf 103915728511117) (lf 918844280247222326) (lf 103915728511117) (lf 103915728511117)) (node (lf 14966972619) (lf 972865489837752332) (lf 14966972619) (lf 14966972619)) (node (lf 136904835801273) (lf 8781695136252470034526) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 46732801122323) (lf 13422911560) (lf 46732801122323) (lf 46732801122323)) (node (lf 34638576050203) (lf 9371981922920320254016) (lf 34638576050203) (lf 34638576050203)) (node (lf 14832853197) (lf 8560009907512451268628) (lf 14832853197) (lf 14832853197)) (lf 3260687)) (node (node (lf 121506572230797) (lf 102265050841116) (lf 121506572230797) (lf 121506572230797)) (node (lf 141300197695665) (lf 909804098797781004) (lf 141300197695665) (lf 141300197695665)) (node (lf 108203214782563847118798886) (lf 6272631663363885400096) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3227973)) (node (node (lf 15235063971) (lf 9371981911925203976236) (lf 15235063971) (lf 15235063971)) (node (lf 15638012103) (lf 127555697860712) (lf 15638012103) (lf 15638012103)) (node (lf 7449976881) (lf 118759605223466) (lf 7449976881) (lf 7449976881)) (lf 3252619))) (node (node (node (lf 7527046286980976582794) (lf 119852807651339) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 4228243495) (lf 136347495612470) (lf 4228243495) (lf 4228243495)) (node (lf 123709085556881) (lf 7453250294686092181516) (lf 123709085556881) (lf 123709085556881)) (lf 2007261)) (node (node (lf 1515671) (lf 119856096297044) (lf 1515671) (lf 1515671)) (node (lf 855787295844155546) (lf 123158724870216) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 105785658228184424664121374) (lf 828759098526138390) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (lf 3391773)) (node (node (lf 4228112411) (lf 1144000075715477532) (lf 4228112411) (lf 4228112411)) (node (lf 14161584323) (lf 118757323137046) (lf 14161584323) (lf 14161584323)) (node (lf 8121032777) (lf 8781587015776552484896) (lf 8121032777) (lf 8121032777)) (lf 3539277)) (node (node (lf 11074289796) (lf 1144016568389681204) (lf 11074289796) (lf 11074289796)) (node (lf 120410282221763) (lf 1103509465343000646) (lf 120410282221763) (lf 120410282221763)) (node (lf 974899) (lf 972891880533131312) (lf 974899) (lf 974899)) (lf 3539325))))) (node (node (node (node (node (lf 1138821) (lf 3506559) (lf 1138821) (lf 1138821)) (node (lf 11678310562) (lf 12885426228) (lf 11678310562) (lf 11678310562)) (node (lf 14698504387) (lf 134704671621200) (lf 14698504387) (lf 14698504387)) (node (lf 679987) (lf 118760007991358) (lf 679987) (lf 679987))) (node (node (lf 385035) (lf 126453166161972) (lf 385035) (lf 385035)) (node (lf 12819243183) (lf 15033172022) (lf 12819243183) (lf 12819243183)) (node (lf 1008921229322190992) (lf 8781415867995595816972) (lf 1008921229322190992) (lf 1008921229322190992)) (lf 1153055660864929980)) (node (node (lf 1777813) (lf 136348770959444) (lf 1777813) (lf 1777813)) (node (lf 12685107357) (lf 9150620998433449492552) (lf 12685107357) (lf 12685107357)) (node (lf 140202833862815) (lf 1071957876451164182) (lf 140202833862815) (lf 140202833862815)) (lf 3178785)) (node (node (lf 14966595743) (lf 1144000075715493916) (lf 14966595743) (lf 14966595743)) (node (lf 14161633475) (lf 909811795379175450) (lf 14161633475) (lf 14161633475)) (node (lf 136355080093896) (lf 828753601907441700) (lf 136355080093896) (lf 136355080093896)) (lf 3342673))) (node (node (node (lf 4630683653) (lf 85771235786780) (lf 4630683653) (lf 4630683653)) (node (lf 102816082665643) (lf 136347495596084) (lf 102816082665643) (lf 102816082665643)) (node (lf 121509793849485) (lf 828743704692031500) (lf 121509793849485) (lf 121509793849485)) (node (lf 2040053) (lf 122060287705182) (lf 2040053) (lf 2040053))) (node (node (lf 5435957261) (lf 139646432886795) (lf 5435957261) (lf 5435957261)) (node (lf 106114751783085) (lf 9371864826031473524794) (lf 106114751783085) (lf 106114751783085)) (node (lf 52232641372183) (lf 7674701295563557027852) (lf 52232641372183) (lf 52232641372183)) (lf 1153061708313116862)) (node (node (lf 102814874558611) (lf 15033171979) (lf 102814874558611) (lf 102814874558611)) (node (lf 96114251527134608588390430) (lf 16643981396) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 123710025212113) (lf 7453232287984164061210) (lf 123710025212113) (lf 123710025212113)) (lf 3391797)) (node (node (lf 10625756967207516209168) (lf 11543150636) (lf 10625756967207516209168) (lf 10625756967207516209168)) (node (lf 56630687883331) (lf 101166210785318) (lf 56630687883331) (lf 56630687883331)) (node (lf 130857723052202) (lf 972891879727824932) (lf 130857723052202) (lf 130857723052202)) (lf 3539291))) (node (node (node (lf 1646737) (lf 837764092583575563) (lf 1646737) (lf 1646737)) (node (lf 11068532859376786292772) (lf 1008908577555300406) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 7449747535) (lf 828747003226963980) (lf 7449747535) (lf 7449747535)) (node (lf 1693419988264583272) (lf 8781695121958818873412) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 1812127763) (lf 12885426183) (lf 1812127763) (lf 1812127763)) (node (lf 1387172460461703204) (lf 9371864829330008408128) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 122610379350171) (lf 8781695091172493295628) (lf 122610379350171) (lf 122610379350171)) (lf 3514795)) (node (node (lf 18143888187405) (lf 10469408796) (lf 18143888187405) (lf 18143888187405)) (node (lf 35738356162593) (lf 136354072559706) (lf 35738356162593) (lf 35738356162593)) (node (lf 1594330349826490402) (lf 1044936278955327514) (lf 1594330349826490402) (lf 1594330349826490402)) (lf 3309887)) (node (node (lf 123708011454609) (lf 8265060173910305767468) (lf 123708011454609) (lf 123708011454609)) (node (lf 57729796874309) (lf 134702926594110) (lf 57729796874309) (lf 57729796874309)) (node (lf 13503584176538181550126) (lf 8560145025396877279270) (lf 13503584176538181550126) (lf 13503584176538181550126)) (lf 3309935))) (node (node (node (lf 95117487743109) (lf 3624304651) (lf 95117487743109) (lf 95117487743109)) (node (lf 8707709976289488486564) (lf 1144024264971190326) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 1712209) (lf 8560027917512914272268) (lf 1712209) (lf 1712209)) (lf 9445854496202495295672)) (node (node (lf 10537312403) (lf 981896874993221643) (lf 10537312403) (lf 10537312403)) (node (lf 11585104749883086422042) (lf 8486421118188385828936) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 1008927827197264028) (lf 8560145015501272629268) (lf 1008927827197264028) (lf 1008927827197264028)) (lf 3162391)) (node (node (lf 8117288054694580748428) (lf 7527172387765978988572) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 9445602264933595545760) (lf 1071933685383413772) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 9076870068535266394310) (lf 972874287273082912) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3408201)) (node (node (lf 15235113123) (lf 5771804724) (lf 15235113123) (lf 15235113123)) (node (lf 128107668971721) (lf 118760007491646) (lf 128107668971721) (lf 128107668971721)) (node (lf 7315529777) (lf 8191210146121038413866) (lf 7315529777) (lf 7315529777)) (lf 3473785)))) (node (node (node (node (lf 1204363) (lf 85765396856843) (lf 1204363) (lf 1204363)) (node (lf 126455515504802) (lf 109956800512052) (lf 126455515504802) (lf 126455515504802)) (node (lf 59928820162635) (lf 1071971068376105040) (lf 59928820162635) (lf 59928820162635)) (node (lf 2007251) (lf 909834889216999492) (lf 2007251) (lf 2007251))) (node (node (lf 1433745) (lf 102258474139659) (lf 1433745) (lf 1433745)) (node (lf 16040452267) (lf 1144040757645852726) (lf 16040452267) (lf 16040452267)) (node (lf 6107603027) (lf 972874285930905612) (lf 6107603027) (lf 6107603027)) (lf 14093884496544902529086)) (node (node (lf 14564139169) (lf 704523) (lf 14564139169) (lf 14564139169)) (node (lf 864795044787617948) (lf 119860458373196) (lf 864795044787617948) (lf 864795044787617948)) (node (lf 1008928926708908190) (lf 6125039693076896153626) (lf 1008928926708908190) (lf 1008928926708908190)) (lf 3326241)) (node (node (lf 12819095703) (lf 9371927859933582409756) (lf 12819095703) (lf 12819095703)) (node (lf 46734412128323) (lf 101165808181280) (lf 46734412128323) (lf 46734412128323)) (node (lf 136355080093896) (lf 8560054952304818077732) (lf 136355080093896) (lf 136355080093896)) (lf 3473749))) (node (node (node (lf 1613957) (lf 1008892084880637963) (lf 1613957) (lf 1613957)) (node (lf 12550774955) (lf 139646433148980) (lf 12550774955) (lf 12550774955)) (node (lf 130306155323533) (lf 5682272791614206427148) (lf 130306155323533) (lf 130306155323533)) (node (lf 8121147479) (lf 1071978769453793374) (lf 8121147479) (lf 8121147479))) (node (node (lf 1187981) (lf 102260353220619) (lf 1187981) (lf 1187981)) (node (lf 97318457409680) (lf 12482953274) (lf 97318457409680) (lf 97318457409680)) (node (lf 15101272265) (lf 8191246158425383026700) (lf 15101272265) (lf 15101272265)) (lf 17249067201)) (node (node (lf 120407194820755) (lf 15435874315) (lf 120407194820755) (lf 120407194820755)) (node (lf 140200686117051) (lf 14630469718) (lf 140200686117051) (lf 140200686117051)) (node (lf 141302345490641) (lf 7010528444612839030810) (lf 141302345490641) (lf 141302345490641)) (lf 3522869)) (node (node (lf 12953329823) (lf 11543167020) (lf 12953329823) (lf 12953329823)) (node (lf 113812943986883) (lf 134704671277094) (lf 113812943986883) (lf 113812943986883)) (node (lf 893005) (lf 972870989140803622) (lf 893005) (lf 893005)) (lf 3375457))) (node (node (node (lf 221195) (lf 94563637493771) (lf 221195) (lf 221195)) (node (lf 97318390292621) (lf 918839882200645686) (lf 97318390292621) (lf 97318390292621)) (node (lf 7449731143) (lf 972862191302819852) (lf 7449731143) (lf 7449731143)) (node (lf 141303956300009) (lf 1044953874094161990) (lf 141303956300009) (lf 141303956300009))) (node (node (lf 14161191059) (lf 918844280247222283) (lf 14161191059) (lf 14161191059)) (node (lf 34638307581975) (lf 1144019866924793920) (lf 34638307581975) (lf 34638307581975)) (node (lf 120410684874907) (lf 6272586620770541846548) (lf 120410684874907) (lf 120410684874907)) (lf 3195149)) (node (node (lf 1279039888305586188) (lf 85767678771228) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 106115691389105) (lf 139653010145376) (lf 106115691389105) (lf 106115691389105)) (node (lf 1892455) (lf 7674755346455666966554) (lf 1892455) (lf 1892455)) (lf 3440961)) (node (node (lf 2885984291) (lf 11543412780) (lf 2885984291) (lf 2885984291)) (node (lf 119310502125765) (lf 134704134553680) (lf 119310502125765) (lf 119310502125765)) (node (lf 17114718415) (lf 8191291208715307974694) (lf 17114718415) (lf 17114718415)) (lf 3457393))) (node (node (node (lf 95118293049477) (lf 109955995041803) (lf 95118293049477) (lf 95118293049477)) (node (lf 8707709976289488437388) (lf 688182) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 6510223433) (lf 7453232280287582666764) (lf 6510223433) (lf 6510223433)) (lf 1007725)) (node (node (lf 10256632915856606773254) (lf 13690830855) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 103916399648923) (lf 13422461000) (lf 103916399648923) (lf 103916399648923)) (node (lf 69825498701915) (lf 1044953870738718740) (lf 69825498701915) (lf 69825498701915)) (lf 3293463)) (node (node (lf 8117414157133615890572) (lf 109961632350236) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 1597507) (lf 101165002874900) (lf 1597507) (lf 1597507)) (node (lf 9076870068535266164902) (lf 1044936279357980704) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3244363)) (node (node (lf 29140078338083) (lf 139646432886836) (lf 29140078338083) (lf 29140078338083)) (node (lf 8560262142083443769540) (lf 1103509465208782916) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 1657385143260282928) (lf 936849889374634032) (lf 1657385143260282928) (lf 1657385143260282928)) (lf 3219847)))) (node (node (node (node (lf 1597587) (lf 837755296490422283) (lf 1597587) (lf 1597587)) (node (lf 7046832165) (lf 13422362676) (lf 7046832165) (lf 7046832165)) (node (lf 59928820162629) (lf 127557845344360) (lf 59928820162629) (lf 59928820162629)) (node (lf 2023603) (lf 118760544862278) (lf 2023603) (lf 2023603))) (node (node (lf 1695883) (lf 5637586955) (lf 1695883) (lf 1695883)) (node (lf 1450033) (lf 105565599039546) (lf 1450033) (lf 1450033)) (node (lf 119860928987282) (lf 855785093665898508) (lf 119860928987282) (lf 119860928987282)) (lf 141304358756543)) (node (node (lf 50031738724379) (lf 1008926169741606923) (lf 50031738724379) (lf 50031738724379)) (node (lf 35738356244511) (lf 139651667968076) (lf 35738356244511) (lf 35738356244511)) (node (lf 1144036915530023070) (lf 7674566195271317061658) (lf 1144036915530023070) (lf 1144036915530023070)) (lf 3244331)) (node (node (lf 53328528793629) (lf 126454307012636) (lf 53328528793629) (lf 53328528793629)) (node (lf 112713432342661) (lf 1103509462792863776) (lf 112713432342661) (lf 112713432342661)) (node (lf 16040960171) (lf 855785095276511268) (lf 16040960171) (lf 16040960171)) (lf 3408215))) (node (node (node (lf 11074183301) (lf 1116978477548142603) (lf 11074183301) (lf 11074183301)) (node (lf 6862972516324592599178) (lf 15435874356) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 8707800064226900869260) (lf 7010438364923710062604) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 8523800631) (lf 8560226103384309628990) (lf 8523800631) (lf 8523800631))) (node (node (lf 1319057) (lf 12483387450) (lf 1319057) (lf 1319057)) (node (lf 1466419) (lf 123157785346106) (lf 1466419) (lf 1466419)) (node (lf 1794139) (lf 8560199054298754662412) (lf 1794139) (lf 1794139)) (lf 1157564758855778496)) (node (node (lf 8043492070650799079562) (lf 17046683659) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 140200551866527) (lf 15435874390) (lf 140200551866527) (lf 140200551866527)) (node (lf 8302034753247350751392) (lf 972870988335497242) (lf 8302034753247350751392) (lf 8302034753247350751392)) (lf 3522871)) (node (node (lf 12953329821) (lf 105564659515436) (lf 12953329821) (lf 12953329821)) (node (lf 1035941177416278210) (lf 909820591472197674) (lf 1035941177416278210) (lf 1035941177416278210)) (node (lf 1941677) (lf 882806693175001126) (lf 1941677) (lf 1941677)) (lf 3514795))) (node (node (node (lf 1269899) (lf 981879286095626284) (lf 1269899) (lf 1269899)) (node (lf 130303739125901) (lf 1035933474257109046) (lf 130303739125901) (lf 130303739125901)) (node (lf 14966989007) (lf 6272613637970259607564) (lf 14966989007) (lf 14966989007)) (node (lf 141303956185305) (lf 1071975472529522768) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 14161240211) (lf 1008916274136809483) (lf 14161240211) (lf 14161240211)) (node (lf 16711688377) (lf 126456722931776) (lf 16711688377) (lf 16711688377)) (node (lf 990912328639266970) (lf 6272613642368306118676) (lf 990912328639266970) (lf 990912328639266970)) (lf 3162383)) (node (node (lf 86322065875085) (lf 1035913683047727132) (lf 86322065875085) (lf 86322065875085)) (node (lf 141300197744817) (lf 16443179131) (lf 141300197744817) (lf 141300197744817)) (node (lf 61029808365607) (lf 8560226083593100328986) (lf 61029808365607) (lf 61029808365607)) (lf 3547567)) (node (node (lf 11208532131) (lf 126455380754476) (lf 11208532131) (lf 11208532131)) (node (lf 14027399367) (lf 134705074077790) (lf 14027399367) (lf 14027399367)) (node (lf 1144045712428351662) (lf 828759099868315690) (lf 1144045712428351662) (lf 1144045712428351662)) (lf 3391859))) (node (node (node (lf 6346382602072256233604) (lf 5637570571) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 7449485359) (lf 123151745466422) (lf 7449485359) (lf 7449485359)) (node (lf 123709085573321) (lf 6494019602851450667020) (lf 123709085573321) (lf 123709085573321)) (lf 2105565)) (node (node (lf 1319063) (lf 1144026463994478603) (lf 1319063) (lf 1319063)) (node (lf 102816351084699) (lf 119860189937736) (lf 102816351084699) (lf 102816351084699)) (node (lf 69825364451415) (lf 6272631657866327261206) (lf 69825364451415) (lf 69825364451415)) (lf 3244315)) (node (node (lf 4228128799) (lf 8486421093999130017820) (lf 4228128799) (lf 4228128799)) (node (lf 5033746499) (lf 101165137092630) (lf 5033746499) (lf 5033746499)) (node (lf 7047274569) (lf 8560181050895361425440) (lf 7047274569) (lf 7047274569)) (lf 3440973)) (node (node (lf 94569074278532) (lf 981886979388424244) (lf 94569074278532) (lf 94569074278532)) (node (lf 12175256455500754599946) (lf 134704671539270) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 1007735) (lf 7453340386469849055280) (lf 1007735) (lf 1007735)) (lf 3441021)))) (node (node (node (node (lf 1409392645) (lf 900805696709787676) (lf 1409392645) (lf 1409392645)) (node (lf 1400875) (lf 1144026463994478644) (lf 1400875) (lf 1400875)) (node (lf 12249124497688531386380) (lf 1071978764957499486) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 1108019663920054450) (lf 1044946176573243466) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 927837191354318986) (lf 123151745204235) (lf 927837191354318986) (lf 927837191354318986)) (node (lf 401453) (lf 8043681238323460374586) (lf 401453) (lf 401453)) (node (lf 1531287650685190164) (lf 999900281742016524) (lf 1531287650685190164) (lf 1531287650685190164)) (lf 140203773386943)) (node (node (lf 85232590957989897410068490) (lf 1117012562409111563) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 34638576148527) (lf 14630469716) (lf 34638576148527) (lf 34638576148527)) (node (lf 193520556818464) (lf 6493992588950267789338) (lf 193520556818464) (lf 193520556818464)) (lf 3457325)) (node (node (lf 53330676293649) (lf 94561624293420) (lf 53330676293649) (lf 53330676293649)) (node (lf 112163408068740) (lf 134704671260708) (lf 112163408068740) (lf 112163408068740)) (node (lf 16040681643) (lf 1044936279626416164) (lf 16040681643) (lf 16040681643)) (lf 3391835))) (node (node (node (lf 319495) (lf 94561490010123) (lf 319495) (lf 319495)) (node (lf 24741897609229) (lf 864793387331960886) (lf 24741897609229) (lf 24741897609229)) (node (lf 1695823) (lf 6051225687487578062860) (lf 1695823) (lf 1695823)) (node (lf 17114800375) (lf 8560181070686570725444) (lf 17114800375) (lf 17114800375))) (node (node (lf 14027071633) (lf 105558753935371) (lf 14027071633) (lf 14027071633)) (node (lf 12550824099) (lf 9371981919621785370682) (lf 12550824099) (lf 12550824099)) (node (lf 12765696389844702937114) (lf 1044953870201847820) (lf 12765696389844702937114) (lf 12765696389844702937114)) (lf 3293443)) (node (node (lf 1286173) (lf 94568469331996) (lf 1286173) (lf 1286173)) (node (lf 9371810785588751483038) (lf 1144050653250650198) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 9445746396616225063072) (lf 7674638252865355120666) (lf 9445746396616225063072) (lf 9445746396616225063072)) (lf 3473723)) (node (node (lf 123708011454621) (lf 7527172396562072010796) (lf 123708011454621) (lf 123708011454621)) (node (lf 1646665) (lf 101166881923120) (lf 1646665) (lf 1646665)) (node (lf 8523735119) (lf 118759605190694) (lf 8523735119) (lf 8523735119)) (lf 3424615))) (node (node (node (lf 42333143965709) (lf 11543085067) (lf 42333143965709) (lf 42333143965709)) (node (lf 130304007577741) (lf 109956934729782) (lf 130304007577741) (lf 130304007577741)) (node (lf 16040714443) (lf 8560009903114404757516) (lf 16040714443) (lf 16040714443)) (lf 9445854497302812360920)) (node (node (lf 46732801187861) (lf 1117002668079775816) (lf 46732801187861) (lf 46732801187861)) (node (lf 32439015923739) (lf 9372062987713613070400) (lf 32439015923739) (lf 32439015923739)) (node (lf 14832853149) (lf 828753600833699860) (lf 14832853149) (lf 14832853149)) (lf 3293455)) (node (node (lf 103914654638221) (lf 7379562406379015110684) (lf 103914654638221) (lf 103914654638221)) (node (lf 141300197695649) (lf 936825696159399948) (lf 141300197695649) (lf 141300197695649)) (node (lf 128108608643271) (lf 6493992592248802672672) (lf 128108608643271) (lf 128108608643271)) (lf 3162439)) (node (node (lf 11476983971) (lf 102258474139700) (lf 11476983971) (lf 11476983971)) (node (lf 14027399365) (lf 134706147819630) (lf 14027399365) (lf 14027399365)) (node (lf 7449944145) (lf 999900283755282474) (lf 7449944145) (lf 7449944145)) (lf 3375481))) (node (node (node (lf 7527046286980775231620) (lf 119856096297012) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 7449468967) (lf 139646433148982) (lf 7449468967) (lf 7449468967)) (node (lf 123709085524113) (lf 7674611223571009454092) (lf 123709085524113) (lf 123709085524113)) (lf 2007229)) (node (node (lf 1777815) (lf 123154631229524) (lf 1777815) (lf 1777815)) (node (lf 846779546229620890) (lf 9150593976835685220424) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 123710025195727) (lf 8191147084731138834454) (lf 123710025195727) (lf 123710025195727)) (lf 3440925)) (node (node (lf 6375596055) (lf 981870486714236956) (lf 6375596055) (lf 6375596055)) (node (lf 15235326147) (lf 1103509462121775126) (lf 15235326147) (lf 15235326147)) (node (lf 991337) (lf 1044953871544025120) (lf 991337) (lf 991337)) (lf 3178833)) (node (node (lf 11544076420) (lf 918839882200645684) (lf 11544076420) (lf 11544076420)) (node (lf 13758980291) (lf 1044943973456347206) (lf 13758980291) (lf 13758980291)) (node (lf 1007715) (lf 1044953872617766960) (lf 1007715) (lf 1007715)) (lf 3359103))))))
set_option maxRecDepth 524288 in
private def p31681 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1a4633486909db7016476d4ecf8c4e3b3a333c6270ccd3aae3138eaa9d5b189c7564e8f81763a3a204c05b081101fe02a807e80f7015403d423780b208da73dc0591cf5197e313865e80f3015403c407780aa01da03ec05500f9198631386608ccb189c33246638c4e198a09bc057026d04d602b81348277015c09d4eb787023ada7dec02d1d353cfe05d8f3e9f771ab43434fb9809e03140a0811a9f6f152c00d4fb58e561c7e3e8871e9f671a1c0b3c60d0b5105960b3868502c93ec62dc82669f5f16e42194f8582fa00fc1678f848e8f061c28a4719860a0bf237cc7190df10dae3d5874686c70dac33c83628ee31d243b846f38fda1bca077c0c301dd3eb61368fab81660aca7d4c017073d3e9e02b818d1f413e9604680910a2d1b76016804881131b740444fa3895e14fa7d0c0c108ae027a7cfc28905653e7614383429f370d1c0d047618ec21db63f7876c9f330164141809e9e73022479c80f09f2f02cc142809e9f2b024404e82ae92bf0d1c4af4f9381220aca370c6e101113e460468099055d3e3e18981a08daf1b5c04447d78fea1f5c3044f2d8dd61bda35dc00501123cb435d4f8d813a12223aec7dd0eb93e2e0ec826a8ecb1d243b24f8983b207da36cc6d901111bd616e80890dea046a7c3c0b305553e1606380ee9f07124427584bc9f0313ac5a74f7781323dda111c05104453dfe10c87130fcd3d8e3108f629efb0a741a64f7b86320d227bcc8030e771fd439d47198f8a1c627bbc08d05653dd605e82b28dab1e1c3a486d49ee711541bc83b49ee30a141594f6f838a14fa7b6c7e30e9d3dae14282068c9319247b4c6710fc21fd43f94f678e561c4e3e887128d8f1b1c3c84f25850a3c927b2c48b0a3d3d8e31586489ec3200c3cfc7f50f3d3d7e15283488fc71f943f146df8dbe02227aec79b0f6e201a3c5c7f50f153d6e31282bb05913c261a487399e121ce27acc1bf06d11a4631a84f30d213d5e15d82c69e330af419082e28fff20043ff8f189eab188415d82e30e7220043ef86489ea7116404f4f5183160d0a7a1c0af1e851c5611280891e5a1c527a7c09b013a0d0a7a6c8010e711b3e3f786ce9cfb18243388e7d0fa93d2e36586909e931fbc38a4f47837e0db27a2c1730286022403286d70fda1b327a1c055005201da360c76501121b0437046db81120eac36d87638fba1d8a7a0c0c70dcd3cfe0168ea49e7b016c79dc453013d1b9e37380888dd71f743754f398dd61f7436d46e78dba1bb407741f58fda1b9a0f9c1f303ea269a79bc291040d3cd63e286f89e670a341a14f3182f603ba797c45d0a2d1d7e3f6875e8deb1bd4796c7ef0db13cae38381a29e5302a40d080891e521c1a09cc05702711b8e1a1828706d907fe3f786e283f307e400581fe827b015c068813c9e531fb436b4f27811e0d0a792c1d7040d1f3e2f686c58d8a1f3a791c62b0d1e3c8673886469e3f0de41dc4e95805e3a5278ec68f0d971ffc36587f18fe219c278dc0b9055d39ce02b813c867b18ac739433b867a026419d473788de15f476946c98d921cda77acef50e71078e0f081e30c3d3b7e18584e51dbd1b1e36387e89e3318ac77c4ee79dce1ce278bc7e10e4f1fd439346c38fc61b0c3a783489e2b0a5c1a44f138c46123424d4f1183260cfc787c09d0a293bee33885211df61fca786c7b50d8e1d4c1a54f0b9d72006a784c6cb0e953c1e28f8623091a1ecc3c6849a9e0b18dc3484f038e961cc640087309e030a947464eff8a3a3bf63c58efb8fea1ec277cc6690d211ca6394834b0d861d3a77bc7ff1deb20043924ef385923aee3388ebb0e51192e310864a9de30ae410282d08fb31f643044eef8dfe1e363f2878c8f3b1e7440086fa9ddb18fc3514eeb8f4a1edc3a047898f123ba6400879c9dcf20043ef4ee5837e14fa3cac8010f293b8e37f8ee18fca1ca276fc1bb00d605aa742c60d1d093b7618586869db70a3411b4ed98b6a3b5e26e840108653b56334868d0bd61ffc40087c89da7191c768c51d09171f8c3f287b289031204048848a9d9f1aac3304ecd8c6e0c6c1684ecb8c46123424c4ec983b6076417f4ec7865e0bea297c3810a5d199e35886669d8b0c1417f47458fda1d12761c6af1d830c2434346ed8f8a1bb22afc55f0aca187a75fc19101e93af604b801a9d771f943fb4eb983b6077430f4eb788b60ed275ac63f0a193ace232809e9d63138421c4eaf830e143a756c6b30ccd3aae32086649d5313bc29047a98fda1ea2753c4e108793a961f580489d47189c3334ea18c4e18fc3314e9f88ae122274ec5910b16190430f4e9b8172012274cc63f0c86161a74bc2890bad14be02d845b0811144629785270d0d1436288809b0a193a3e22a8e8e9d2b02ec1ef80489d2711541eb83b69d2311541eb83b49d1f0f5c2444e8d8ce20d243f987f50e993a2e2dc860f1d13139418686869d0f183c742c30b1d0713943434e81897639fe338879d1cfb20043f84e7b83be08da123c2471cf319c438f87d10ff139de30785b909c21a1a067c0cf01ae05a273ac47708fe027a739c6490d1e39c63ef8e6f90021ffa736c6210c5e192a735c6190c2a15b42b38293040d39a631086310c95399e2d882a30be1399633682bd06260b82107c1df0516083a731c66b09d6124425d4e61854616c41234e5f840a0862323c6210c8d) (ReplayFast.packedGroup 6 0x1ffe3ff87dea217123c25e5109a1ea027c02b82fea20f0a8c74651058bda440e36287e6a2033d8425e50ff8b5616d420450fd89720fca87dcf350da6019287cc287067143de3d687f2a1eb0164146809ea1e714bc878c5b50b4943be217909c8a5314a40b081c8a1db035473950eb86f200d4218839e9e7300f479c50e982f6046c79680f0a1cf00ec0fe50e58076006a871c6ad0d41438615483090b7201b413550df889e15441d550dd8312436e06880f4a14b116c85250d983160bd41468338a1af0c4410f82f8856b097c059807a855b0ad404782aca1ab3b843a750d3864239a47388ef8a1a3139403a816ea19f14e429d84af090943362bf8a38a1970db40c78f9ca193430c1b650c78962199a862c3112059430e7f7853ea17b123485e50c18d22147c85fc7ad100d42f6348849b0f1a201285dc4b109c614e285cc6b30d0d42de1888366a16b08bc62150b3851a0d02858c5410b4542be31187d4a15b11942eb50ab816a121a854c6b3214f0b5c33150a587020eda851c705029942862db8686874318943ea4399873200341d0509f8faa1b142f8509d816a01ea84dc37b0735426615c872f058d425e3c887f2a12b065429c509389de147a261c4f709854246246908f8f161262846c38b1db1422e18c82e4a11301340289052a10f16bc81a508585720c6c16950838f1a1262840c73d1dc23d6a83fc22f1d8941c6838849aa0fb06fc1b3504f89ba413a83bc4df20ed41ee3c584f320f31ec428e50778256134a83ac5df0d1941ce27784bea0e31e44837c7e90c9541b602780532052123c3d0906b8f1a126a834c60705cd419e315864aa0cb0a3419f50638fc2192a830c2a50be1417e236905d8b5e107a82dc49b0932036c1c5816f087a06542338522a0b30134028829f0491415e1828686a0ab3db41a541ad837a06b404f505385460922828c0df0299413e20084d0a09b0c441a5504b9e9a1bea824c22f0b49411e3d284c0a08b04240b450438dfe1c143f190418ce217dc325503f8fe20aec7a682e6a07b08bc17c503b8ef21e8a81cc2bb05cd40d6029804d206940de7b4864aa06b11b420f50338d3a0bea818c04f009a06740a5502f9f0640ac3d0502d832a0d9a815c7e30c950ba615e832105d140a624784c09ea30a3417a8f50a04f139476f830b013e01540b5502589ba135a811c379079e0ed2810c1a11fc2018a80fc03703f9407600f803d0146406c07781f50d99406e0a38062a03315242d1501789c605ba80accb90ab632b2809c02900f1404602b900f8a0a027a29ec5b9087514de29e86770a6d403609a813901ae13427dbc54d1f6d402e25b850ea013115c28a4385870a0e0c30f46f580a209ec37a435986c20d64343500788ae0fa424447b78f6e1e8425d5005891e12ea801c0c10565400622286d69fff16d42d44ffd9e060d227fdc5cf0d413cae0fa8f2a84b309640fc4ff985120aba7fbc3ed02253fd60c983389fe70a1c1594ff1865a027a7f7c28703263e827f6c1931d653fae2eb8fe98a9216a27f3c37107513f962db826c8193032407a4fe3834601947f0c6cf0e113f7e1be839c9faf11947eb4fdd88c20ef2759c2951d653f6e23083ba9fb311841da4fd78d3e3f127eac2bb05c13f4e20c80649fa3023c04683389d4b02ec7524fcf995a155465b4fcd803207f27e5c45507693f2616387270e9a0d22131c0f10dda1af2130c26304c21a1a7e3c6d71e553f1614a85d69f8703c4796811c9f83064c2874f559eaa0ce27dfc37907793d5614a86a09e970dc41d542698b6e099a132c2690d0609927a2c4e51e470c2c0b44f198b6a1a1a782c0c702e61b3436986f30e1a046c0d082db068a0ce2750c379073920062db826a86ff19c43aa834a86fb0dfc1be861e8ffb0a5434a83408ff71aac75047f985a21fde39887248feb1b2c34647ef8fe61fb63d6851c8fcb1dec3f947dd891e0e4424c47db8cd23d2a3ecc6311ea91f460518f44867b19a419e40ef82ea03ba3e3c66d1e311efe3348f228f7b19a478244c38cd6130a25fc66b097d12ee33584ba8237013c08d422580a2089208ec04f0239047e027811e875701041d54063809a018a1fac05307e90ea602083a8875b01041d640f1807a03c2079c03d01e50fce02983f280cb013403242cb8c4a0b2a164c62505910b3631282cc893f188c24f449d8c46127224dc62309350b1e31282c687ef014c1fb468d8cd21a32170c66d05c1130633584c0897b19ac25e42e98cda0ba2173c66d05cd0b9633682e485c719b4171464d8c42193224cc62309311a3e334868e8f6f1f943ec47b58fca1efa3ccc7e50f311da63f287688e6b1f9439a47758fea1f6a3b5c7f50ee91c763fa871c8dfb1fd437e46e58fba1b9236bc7ed0dad1ae63f686b88eaf1fb43b547558eae1d523a1c7570e851cbe3ab872e8e471d5c39147058eae1c123d6c7b70f691e963db87a48f371edc3cd47918f6e1e423bdc7b70ef51c0e3db87028ef31f443bc46bf90021afa3d5c8010f791d263a487ac8f0f1d243c345478f56151a3e2c7ab0f8d1c363e2870c8eb71fbc3ad46718ffa19c23f9c7fb0ce11f6e3f986708fab1fe433847bb8fee19c2304c7db0c111afe3ea86088a8f1eec2a340058d7e001235ec6bd00091ae635c80049e63031c01e8f309f7305cc7dc4f578c4a3d5a7c1c66b1f05)) (q (ReplayFast.packedGroup 6 0x10ea451c4ef0975227618685b900ea09aa445c0091f5121d618d834a90b7016c02c8fe890af0d9414b85ec90a3189467b4845840a370a413c625104d20f632088398d661982418c0130612015402c8d131fc9209e3dd8ee1058d207e67e8db1059e37b240cc4e90a4107de6f08ca1047a37d2009c8b703ee004c35a8819103e208e2588662903f025c04a805b00b2184c320863f1089206640c8934901b0c4435147979116037c41c40139032004c49a44d98b6a208c21b4013802624421f0c05b00ae137c26a401380260c2c0fb86b3012e024c04583e10c7e136428786a1036e3fe41b644d98616015402b84df19e10f8618581f70d66025404983432281004e45181f7012e0254049805707c2143c009863f068613646a28e090642227408b883c89b3136448c84f31245136627584f71259004e0fb809701260f8428780570026209c47f84d911f9004e0fb88a307c2203446c86b30cc2207c04b80930a1e0af402d8055091a1e5c42888311232045c27b892d10ea1a94009831110461a0417184370e7a0e2c84148518c4615cc04b80930a1e19b427584f311aa248c35085bb0b6211bc8aa4823812e022c24447978c7a0af46878055193e1e5c4118dc08f2f1234311866d0116016c02c84ab19f61e5c11e87d719fe15047fc85aa90470254049808b00b20b3c6ef8e09047a0d0c6f98ff90d41207e04a8011040d203604b80930a1e015c42d880d10ae136608b84eb1a890f860fb84d91046218435986610cc6240c1f088510cda207a46cc6b30966198a1f0c05b00aa004c1f383e10869004e04b808b00b60154009800709120e7421a487591b2188c336885111da0e4489a48239146218434084d90c7a0af402d8059104621c630c85a8903f188c84b881e904719b448184dd10a2189c00780110c46123473e85410586187a26cc0970126016c02b86150c7e145426c481f891a3c4c24c84b310e2037c4118391103d21c643a839110e1224687b851e90831384420487f838a044a43cc4790a7d210602d80550026001c2da88408c1318243c8849890d7139421c48518b6623ca424c7e11cd121162eb85aa90332184310866d114618c432587e10b621dd240ac5bb0d1d1b7e26d8c5685bf1c9c7ad41f785ae24d40fb82df0dbe211440a8818908310ec21c84790739206615e863110a2203442080df19ae0b2240ac8450c620c2c428864b0fc21e2c0db805500ae05ac0b284df01b6332442b46df9146454c2d68cca8a8f015402c8d1304c90b7e0fb8849102a343c16b893511221b7c40c83090c62025402a80590022015c103857f0c961f9c389886b03d616dc1358297069e0d6c10c854705be0b3c6118141028a30c2435c30900aa01647f2481585ae24d444881f710921b7c8a2481185720b2236fcc4103d61b7c06d886b05720b2c39787eb1cd11b7e184805500b2015c0b2816d06b61a0413541f785ae24d40fb86df11211f16185805500ae21fa36fc63110d607c415c8cd7058d07ee3e286de83ef0b5c49a8d0f10f207ec0088239000e07dc408823918c6015c02c8d1d012a0044103834f22422052408c1f1021604146128810867b1884190833c83f7025411c808b055e07ea614d0a30ce10b7e02a8057185e151a0fdc2d7126a004411c800703f60b7c667866d0472188461487e11cd2228a614c7270eea0b1c61441fb9aba07ec61f4d8983e233de75d8f5698c7016414f8d88902b33dc63188149b0b1f843938f569abb015402b823f0476311266bc72f0fd6192a667c1f11109332e31888e898af016c02b850109a9309602c8ccf184a050c0a28cd6984b333c02a8059184a050462b4c6380aa016463181431ab923a633688e38c4240da43fc4e3037e05aa43cc30b012e0254049805500ae06dc0b2816b204e036c26f88791eb61cb4397879110fe238c66488e890ff19b43108cca90f319b4310887510f221fc2d9913699ef362c67b82cf1b09457668f8cc8999716cc3384cc9891e126a611ccc91846050c665515b8e5a1e4424d51598e5a1e447895157893635d61648d1f8e5e1e4a61fc05500b2015c61f8d1d047a347a678c1b702d53106185805500b2015c132826d06b61a040b54c2f98820b3c6648cf1028e30ba687c093001e03d2666c19d1ae9310602a80571a1e33340a38c40a2ab1f5436285eaa2a70c2402a800700b200448a8c1fd04d91f3e3e787d4999f015402c8057188634440a38cce913b248c190889ca29709ac04a808b0565344e003801103f933663ea86c50bdd33463368774985316c4420454780aa015c6148cd0800b151c0024c5b8c62452a614cc2919b2051462d4cd199a2344a8a7c5af0fe545368a482d2a2631cbc898514b85a6192c8a4c6c90fd5451e15d8ef2a28b003c00380eaa28713bc25e5141836e0d9a89fc05500ae138c0dc816aa27b1b1c24d513b812a022c15751398d8a1f5289bc48f20d741ac3dd5135a12e1262899c68506d944c63f5864699a333440a38c48985305040a18c2898bb051462e512f850a44a2896c673225707940f3861ea253075c10451278a2a449604684868ec31d841fb5123807e073435c5121817a0d6c155511f80624476059824f00f5446e319868ea23302f488bc185013d445605e9113830e027a888c4630775443e14182ae86ab0614143835506714436650801f19c9) (ReplayFast.packedGroup 6 0x428a618c02918612ede3558eec970f0a2c73d4b83825613525aec12b09a6187417f48db809e014481c48d988ca1df6147809e897f118481141bd88da147203ec8db0cd6246c44181bd11b6236433686690b6e12fc8d6840b0d0619d4029804d00a213345c18bb716ba1df403e8c77016202cc17a8368970746b42d6812b170631dc81a892691b7220c31285ad0fca1df62d686750d02220c8d681bd097e01340299035124e107c233846b038a14fc46d84af11a112fe31285ad119212fc3388723170d12fe2d691ad119212fc2db877d0cd219ac8d589368efb40d43be87050e4640c4844880a897f23242d684bf170f42248db44bf89d246b431285ad009e014c38d87210e461c7c774877b0ce2470c25f90350cd2249c46c891b1707140409588b891b3013c0298051170e16645c147778cd21f520dec88323721ddc0de88c918ee16dc46c4c778ef2470246cd1ad0d0219d42d68053009a40d420f892708ce14d446d88ad109e470c38f90888eef46b431286810cea16b40278053009a23643bb841f08ce11ac29d8535032a236c8d88825120a410c0a547778b6e189433a85ad00a601443bb877d0ef21f8c39188c90faa471484491b50d4216542cb8bb691b316dc8d6840b0cea16b40268051124e11b481a87770efa1de43f18723238a472c8df86a0837b1a0c34081bd0256134c26a861d0b320bfa0ded1ad081618942d68053009a471c49381bd121e1f5446c91ae921f19a4335892091b3249c340867508ce243c29a41bd8d0219d40278053009a014446c84670a7606f42ca859718fa054469941bd8d0219d446c84670a7606f42db8683009a014435086a70c2e184c19a82b118fe0bfc84e8c870bc631da63fc04f00a60bd42cc8d510bc634f246cc5b70cea013c029804d1bd21a8448886a70c2e184c497833518fe0bd42cc820f1896349c6a78d510ab602d46a588d508aa236263fc92f0d06013402885ab05fe43cc84e8c7f190e31ec229855b21fe31a400c8208a13b16ac2db86810cea054429d8453213a003487f4de98096013c029804d00a216542cb85d10b9e37a463e8d33016a048c04f51c7a35a102c33a85ad0a3211b481a87770efa1de43f18723238e472435091cb8b2e014c02680510b2a173c6f490ab18f947262d6804d00a216dc8dfd1b504920a8c46451b9910646b42d691b9124e40d43bc91bea38f16b48e2c6250faa19a449b51c38c4a19b43ea51c18c4a16b43ea866d116946fe31286830cea16b43ea86690cda22d449b832f0d4e1a942cb91bd8c2e0be28ddc29706d146e63408675121e071429c490fa35a16b446d89008d8f1b1c73648db80a6013425788db08d60e4420f87770f1a3b2c48751b78b6e217a8dac6290c8618fc49788630aea191a8d9c7e30c8d23ce0df88f2a35746ac49351b1895a236a8d7c779083d46b62da88f0a357140448d51a9850a08328d3c015001207f28d2c1d70415468e87f85a4a34317c4881864ca33f11940c9869f0a25467635686a4a2d300dc0754d198aea2ae262ed16918ba34628cdc0c1017a14da8ccc5770afa2d42583c57f0af22c1a8cbc0b90565465650b8aef01be25ba8c9c5810afe2c0a265c0d709953ace0578eb2a02702bc8094f218c563c84346519186e610341f9518f86860d0418182fea31b15841db518b81ae133c73950db8316436a8c4c5630419461e22e84cd0a2546162da854b07fe168a8c1c93f03e2251a8c0c22f04cd18162de868f100a1cd43da82d10c0a1572796c1b706161abc1b3411f9e5a047a8bfc03500ed45f615c8e7ca2f713940b751798d9a1d5c1fa5161828e45828bbc48f093145d63c587b10a4545ce3468e710c953f8e00f8fe2a2e3102c1cd50f7a1ee148a8b6c4cd026d14c6298916ca2df05d40548f38a2db14cc343516b828e40860519020a2d3051c0a08c4ea2cf0d3429191658f5a1d4a8b1c17f094e03c28b0c24300c5057e0af8686a11f12343178647211e1f828afc4dd087141be31784a90f3641ba37bc6cf00c51b960a380a300c9039607286e50ded3f8e0a38fe2a2a31cbc1665145833a148a89bc64722433c5c16450d18ffe3d8a851c63f0cbd420e8988810a04f17243514ff98bfa0b227f4c7e10e4e20423e8c04f0fa115be39382cc8ad715bc309856a9fcb18ac3464fc98802168a7e1c5b900ea10f2767c307067d39763f08727058d394e31f8ece9bc30c1c6f04e51854a36ca6eac2b91f91374e152834c8fdb1fb43e94dcb9ca2374c6e585511ba9394672e8e510aa6394a72ec5550ab639727d4cec11df13d662de868c9d831fb44034ebb86361ef4741c3491c131d544044df3861a43426f0c4df025605a26efc32f1b170c0c1b44d5d89be1a1a6a2cd1f1eb5347628e87950f5d343e33f915099ff167c2d0856699fb186430e81e899f70c1417d4cf789be05ba678c75d0edd0ede23183b6999f172c2a4856699970dec20444cb899639ca0f1c1e3040d327e1838e8298c70e2430f4c5781160dec01c801a988300e41cf4c3f82f6031c0a08fc2986302bc0244c2f8f1a1d3a612c1c708fa14ea611c30d02d6405c0658e72925b06b447949238f3a052a48cc3030d0d244632186a0920718b432348ff8d6a3b0247ec5fb0bfa455a479c4e30a7523b634186751eb123660c290f491ab1a0c340816b02d200c403d48b78802))) (q (q (ReplayFast.packedGroup 6 0x2eda815d02b0f9a17aa881d1030be1494e9298670a5e70a7c2f652f188da15fc14f91a0a5df0a8c3e74cd985463362976cee9097941ee83d8eca9d5b12cc16b8eaca5d713cc7ac47d38f5a1f4a974c46d17a14b9e27581bca5cb0e4489a52cfa572135a859c2ff21660bea24bc0150032125a822c625259d1f2608790448f571574150c7ab0f910a66150829901114b8e14e85ec936b0a7c15289b4a5c30a7475d52df83ae15b296ec0910a294b6e2368ed0a5b30e4476552d78b761a8296ac2b91de54b4e35c87598eb20e4a968c4e90d494b3e15c87bb259b3b8494b52cb872211a424c841b0f1f1de43c74ed19da2192a73fce7f22154b260b4816d016201ea81bd0410e5e0b1c30185fd206d450e24791428c0b18dc302420184024b1e15c863105a14b1614e8348a587143471352c1a55e0be295fc46d08de283295ecf8309d641e295dc45d08be493a95cc45d0a294ade0c281689ed318847b452b585f60bf402c92aea567015c02c82fca563146c6fe4d719ae238d428d8e38a55f0afc160801aa55b015c02a816c9de718947795239a4724a8a955c32f06cd41063f59040a5530a3c35152a78cea1a8a952c59d0c3d4a8e357832f0d494a8627590791cc53d0601e8f40a53f13cc7608fe4a53b06ec1b442b7856e0b1a94dce830d1d4a668828f62a52f07c416352958b7a15d42f552938ada15a4948c46307694a3e901831b1d054a3608a84c0a4471244911528b89663aaa944c1f124994a1e3189234a4c719ac931525b8b7617b220fc46d00c2107a927c6ab249d462618191890d5e496a942c6250dfe1c1477086710c060b22941c49109754876277921ca5030c6c348527f8c5a18bc59e46498c4219228edc19d23b549f630d82f8a4f73d94325527981b6204293bceb70ad549d60ce8874a133189484c527386363a324e5c49113951b0e3618646a4e33b447b1526f86363752928c29724a12c762488b1ca4db1a14271813705fd49ae2468b30a4d3057413652678c4639fa932c1950a6d498e2479134a0c70ae43eb9062a4c313dc59951ef833a47ba92fc60b0c1a159a92ec4f71455496e19791bc9aeb35d424f525980163daa92bc4f30d19495615c863b0d7d3c561888f14a3c71eb43cd87910c6a123427991e2a4a71d547be515b891a456c40851358c4644d272ece5d1cd1491e183812b248d49460ca834ca49f18fc350524d85720b1a5aec4df060e2d72631c38718c545468a88670a4970c0c85c524981820aaa923c4d3248b183c3435099a13219c2921c0df23e949060198078a4770ae491d523f852e099a91ec4530a6947d647e91f4a3df0c6c8f7523b83d60b1a099c4950266134a91cc61718fd48de396872f0f2219c4300849ca383037c8e052358c4a40da783c4f31e0d48ce2798890a37b46f4352523185f2062c09b4e5d85723972917c07304d541b606f906c992b32f464a85e9198d48b67778f12a4571c9c912522988a61222913c6410ae148967ad82c9057229222b7c56f0c95488e27b84baa443026c1a0521f8bf63be2245c51f0916191a90ec4f3165d486e315902aa4330c2485c52179012205290ac6ab230d484e0db8df2a4230a340c5833ea41f18e473e50798f3e41e2906c0bb009140e608a9038a417416c3265209802a39ca903c47b013d481631386b10d0d480e31b831b0d1d48060d4809ea0b713943f087e90f161eb482d51ff8d5e1a828a3c66d0c4a451a78bcf5b1e2e3d8a8fece7f205147ee3218570a37315d47ac91b91009240e2ba8902a3f3204477b868ea3ef15f432340d18312034409b51f58c9643fe3f087270f1643fa8f9c607093547c605f8488a3df1ca44085189865e46227fcc7750f761f847708ff90c8d47b606f819d029d46468c8849aa3d7425c24e4f598c663d628f4cee10599479e0d782d706cd479625983ee8adf15bc3f051df81be477a8f1c49909520f0428e51e1891e40a43c48498a3bf067440891dda1aa0d328edc34d1eda191a8e5c48d2395476600681fca3af182c3435071891a41c28eac2a904dd46263579188a173189c85c51d3a0723bd47ab47ff8ffe192a8e8c319157543062798319033a43028e7c5710ad216141da517581be06748ba8f12a39b11e42568534a397037c83851c98b0a15a2838c62f20e1471e01d843ca38b0e5c21e4fe99fd239a28e1c79323831cbc40851218572037c8908e68a37f415473451b98fc63d8a8b6c637063645b2513c6210c46289a88dc5bd223546d67708810a36319a43ba87e11ec546be334862b11c546b6152909ea3570a0c15951919a3e0b328c4c59f0d4d461e31f86a4a303032c075516d840a18128b0c1830391449e0ec81fca2330c441b450ff8936181c164503f8cda40fa614c62301be30a27b4cf690c9943ce2798f20a1d318bc81b50d39726146c6084c2389c6308a85dc63721a51bd60be86f48fb319b43ec50a3815245827f1c0a31fc5343e33d8d0e908b15ec422509d88ae449a808c18d20213ace02a8eb2a11316dc8c048b789ba22da821c1b921753f4e0538fd28a53061c2945035850e446280dc0c721d13f0e00f901a898712442614b8389be2e0a0f0c1e104153bb622091909d8f0a148c44e7b831a461a6f4c18d22d91b9600f86e49aa313947e14d4b86361ef2077c03d01dd31fe1818ec6899706342654c778d56) (ReplayFast.packedGroup 6 0x3f862d8909e834f028c0a386e51fc2069a078c0c701e15096185816aa84744ac11b542183160bd4806541f896e04daa0ed12b1db5506e3228590a83309f436b43ab86ee11241d554178b62270aa0ac08d01361212a09c2bd05c550460c68134a81f01440278c42a81b00b40fe540b861a16dc9b3540981760fac2448c310902114c21d428b8d6214fa0efc1df0516081a7b8c0b91ee1501e22d838107793a0e88d82a51d0550161448f931d2d500e22884470a395006352919d0d5e2b529ffc03d007e0b529fec4db0a02134a27ac5bf09ea1a329fdc293041948f627f923d09a1418e3129062a7f31174204433d8b7a15d419e50b98b6a42e242bc3110f96215a9fbcab706422a1a9fac40709a14fce01d8dd8a157108c85550758f62200c83a851c8fef18dc3fb53f18ab6154c70c53ef8b5a168a17dc30705f6184479dc5b5193d05860c18057017e3cea0afc16102bd4fb61de801904154fae05b853ea7d311241bb83a8a7cf08dc0f385a2a7cb0fa405d852b09052fd61d28bf4a7af4f5c3a647678f161d9a8acd1591eb54b4618892d0a7c715248244f23836e3c8a819c6170c2a04ac83b830720654f8670b85551b7d4f7e32587eb0eaa374a9eec0ad06994f6e18382faa7b30fc42d153d78e764f329eac40120494f4e08b8f82a7a3037c40853cfa31213429e6c2bb05c54f2e336932aa7930af416853c7891a12a29e2c1150f8d4f0e39d82e0a783480c9b48ecca27b44f43235353857a0c4c168503d860a40f293ed049045e49f2824c5b72091479e35991e6a39b13848e650a3803e428a955c6af255514f603a853c90f3138443c533f89be4cfa479c6b511e53ace0c98eb2a1130c1484448b78b6a22da821c6b1208514a605885289f87028c7e151878d56461a8bec4df26a51b9e312917c886f00f43734435886e1a0421a53bf82ea4dfa9dec02d1e1547768ee8f5aa7770aa4153809ea7531ab426d93a8a7731d347af51878c7e1a8414a91868bab190c2ea86a2a207440c32553b781be3d6a9dac5070a754ece05f8f529dc73b8c7ad53b1838e4eaa82ad0550c8d4d3e2ba934ea75f0d949d6c28922294eae1998331013d23b635683310d460a2447653a98a0214ea955c30325554e9e0ce851ea74b13bc3de51d580d247529d1c5a5170e15c29d0c05700b6135a9cfc6150c2e03629c0c0af00f506d604681b527014e7618581bf202d4e6e0c9833e95bf41940c2818b02d52b065608adea73306140b253978036049c95a539589e61fba84ac4e9212a0d2a9c9c2bb27194de60f89378a72308ec1a44d978d16365a9c7c21f1fa94b2e02b805905fd1f9633c816e883711a4965841b0c021f92904d209046d4e06739816a9bb3016c9c04d8d83260bea640cc811bb2323c11f8d929903363411d824319013636632823d1b194e3618c82e2a717402426a5389862627ba9a9c12926a54e1e14182890b494e161418236a5634ac46b34fd380463f4a9c1c18b1ce54e061bd801aa36318848d8537f818603c21c3c38708111ca639482c6944f1894513537d85220822842c63721092b06560831315214dee18c834aa6f34b1486a8f56a4d7381c713868b1c552c7658e926b16411fde92687f72109474609284d2a29b18ac8a6906694b3474452c51d383e2474a9bbc1f104314dd60c08e068907115c24152ff852608228b9c62b25fd2a6e315917294b32a6c1908a58a6e70c6477c8f7905c906a609281a902d14dc60b7816d035239ca9b7c10702c94db603a886aa07f189481f4a4586320c6c522536b86320b829b4c73510094d9e271920494fb18ac53e5201836a480229ec4e50a794d9626f84d0a6c70c6c4f153619b0a3d8a77bcef724054d7e1528ebaa6bb1974708535b8632446a9acc5af0ce14d5e034816aa6ab06b404f806918454d4e24a84d2a6a316bc84f534f8b5e192293fc6471ec649fa4f8c9e1064227c29a6c5af11c5397e7b38e5e95c311bc2368ae0a6970c6c98f47cf854a1f3a9a4c4e923793fc61958ff0a68f048c17e53458b6e138c47f5343861a01a4154826aa6830a24351533f8256135a99ecdf11c42178c715533b811e02341a053398a6a14fc28281aca66f0a1c1a0533586360d22976d2ed0fe13d7631a8f5d0d1929f631a863714f912b632086b1095a4cce2c2865ea20318d427b849122021a3243cc6b1095a21e2853c6b10962429a998c307066e048c17d532f88f23e8a4e5c48f13952c762478b1ca5530cd495482f888fb11f423a809ea65b07c472e532b8c4243a2994ca8b01b64b5286bd0d706914c9e09582faa64b13a43534f5d9eba12aa991c60709791ffe31587fea4371a4490d8804a5af13a496b4a758c5e18c453a53218e3a1d3298fc4ef22863d843de46d58daa11c298ec7570d99418e31890628f2b1e543ef449d9a3e127298dd2ed0e494c6694e809ea62f18d424884f722023be298ac07122f54c4e08a8168a1ef11b487b53118c6a18dc53c530f9a963bde77b924ca61b0a8c73392fda5fa0d22985c2a3220e496e3ba83110f96496c5db455d840a1572984c6ab176e11948c3530788ba143a903c473240d4c16236909ea6073b84944530189d6147a97fc64b1ce21a3a97ec6c50ea140be317902ea5f70e9472751a18afe0a948d052f988ca143a97ac2a325e94bde32186a2a5eb336474685bb0622)) (q (ReplayFast.packedGroup 6 0x1234317913c9d9f0a540c9869f233e3b3c34f8193052a119428b812b068554ae0ba81a29d9f05aca128ecea33f137c271919eaa53158c9fd55278c8614142e986a086cb1abc1b38365275a1a8a991c8030e761e7c99182e2aa4b0e141da552385223fd27efc0351fbd539e35a8918849b0934a7355218c861a927aacf550d49547e2298408a1fb112c87e512581364492018c16b006205a2a8ec5b72431546e0658136aa3300c403c5517870a0ee2528ca4514a146668cc8b06aa2b140c8e84fc98b6a3f22a75c60b29d543ee00c8237051e461286fc54d29f11b0686f844f0d81008e01180a3028643ec08e551385ea132aa88c5b7045e0c14136550f88da17aaa86c5af2361542e3128e8caa131d349d7873b043e0b8297ec30d02d14b9697e85eca22716bc9724c6780b61174889423f847e324c633823b1909541e33a868306c9541623c8ea6aa0716bc58755018d0a0d9aa7fc18d260d4bfe97f85a4a0fb1ad4185907c9f6b09147da82c6a0ef0c1c83b46f9a87e1f1c11286f902394ae618d92c4a0ef41dc99f8d8d257153f60c98514a9f716dc11785a8a9f310047ff536d816a01da73fc6231cfd445e2dc936c9bb70a5488b4d8f86160da211fcd8f1bb608fc6ca4d8f848608f46c747e58cee1f929ccc18b273140060559000a9ef175c22f85a8a9eb015418394f4a21f02cc127910ea9eb01c49cb54f387f653c62da9018a9df14ac74f4f4b8ec63d2aa76c48529be1224a75c5b911fd53a60ef8f2504d9539e0168f8899ab02ec66a54e583ae5032a71c45f0512532a7a5c44307823d2a1e8c37907a153862dc82aea9bf12142708488a9bb16dc1374f5381823d4aa6dc4570a56143aa6cc69f1f49535e04883b4a92b0ddca4a86e0a54b1a6c95254d58d42184c2d14f5385123d4aa69c3db1d6d53461e08fe6a99f15242cf8568875b129c1d654cd831e03d2749c44106e60fd266ac3d719aa3a4aa65c0b9013d43960bb82750dad3a461c08e9086fb0df4872500ba0163bb292cc3b501220122615d2590091309e6158111184d532684093cca31b0bac1868eda87a30f448c654c7861a01a40b754c5a58a435494b4abf95920c645544a9995322afc1898a8ea9872a3456d831315795306a5f8a5506422a5aa5fc31b06322922a5eca9906360c645254ac194b22b02a5dce69151952be18294aea3a3137c8e854b989ca10ca86fc37121bd10de0618436a96f00c4075439f806a0e7aa5ac03901d50e7e1bd839e877b118c1de54b38c4e0b645ed400380060ea2a58c4b10cbd52be762818b05f152b61c384090586187a0d8c1b10a712b3e0f59088948f0c6418d8a469597035409a4aad94e62ab41898aca95632ac453f8313159d3e3e57891951e25046e06386d10d9a1b4c37586f30e1a3cc47c7811aa95700bc0244e4b878e392aa54c00b00320e72a53c31928c9529623685228603016c02c805705fa0c04342861d09ad3b9e06f8ef299a739a47738e6498bb317466954a389c63eeaa16d42d1a9552862d6885aa12f3c4c3119096a93f0c0c965549d8b6e216a744c5b91d11526e77584c0a20f16c48834feb9fd6169aa4cc4910979525e393924c802702540498013067152563b883f6a927050c0d1549180b2015ca47471980b2015c38c548f86060bf2a2ac6430a925152a46c2b304c90b0e00c80170585504600b8493204a5044268548b860a093c14382ff0316027a98cc30d263152262dc82a7277611f41fc8eb0a90f08bc1829089290b09b4a41c0b300f1520622f8fc4a8ff0fec2d1547d8c2219fc33d805900aa4b2c1358012a8f715d451b41d38c2219fc0088059000e01549658d0f002503ce06180f2839b07340e982c6a8f3117423285a2a8ef18c4898924c9f9b00ec7e6839ca8eb07c44ea54738c4e1642a38c147230551be01681fd03b207e433f867b18623ef41355319a7764c62212c1bf0a710e7e212839ea8db02f4137546b8b5e2c32a34c67d0ce606c482ac1930a713a863189054920f00bc7504797a7ee2d3a377c0db0cfa19fc31392ad0f2e241a23fc47f27d50dae33e860f012e4e8428743278dde0b3c1b58326a75f16dc9bbc5490b49157631d855c9ecf3d9c9bb5309865e4c2490a8bb706061abc9d792aaa8cf15242e485a4a47f0c4c7328349043e48faa32c66d1d19518e235909ea8c30cbc1b2545f869220362dd880c9c87390c9aed35d1c8151760f18570a8b708ac76254598b764552a2bc5bb0bd551562e4856683c70a440f154538cd61eea9d6c465275951462e4924ea89f10045c1544d88ca117480c4d8d831a3632a25c6430b9215a29e4c20527915126340868302d5511e00c801100160c1c9604fefa49e3fbc5db544589de3f92769c62f09d63b4aa21c4db09c604daa20c6810d0a09aa678c37307ea33c41c9538180524e02a1fc321057a0b82a1ec5b7045e0bf417c861b01aa37a42d4543b8b7a18cc76a543980b20a3c9d954378cfe19f40b44a9995ba2a641908a56a86b18ec1029352a86711541dd54319cca0c4c7844d879b0e367c6fa82111b85361e6c38217042636c26c3cd91042a361aa17c6af27561a92a16ce0910e9509e29a80bf0a7133767e58cd5801a0122669cc2b19a6050c66d4c2d99ba30b40a18cd49a3715fca134145828e051468d542b83e228e2a14c9eb03e226baa13c57916a1) (q (ReplayFast.packedGroup 6 0x413a684c54325a51b6e36d8d08a6af06ec9ab55ed846a0bfaaf5c5b7045e41fc17e86110c36064c34387fd20910bde30f82f728455186181832f2566518295ec117257957a69d58364abcf168c2d4828f284557961888364a793364432e8d92a3d748dc16486030c0e47aa150c2a10bd9452618993c92292240aaf1d17b09ca1a0c21e5475a8ea28d24c0c989130213dc4ca4e018bbe17a47004f43a0263d0c2708faeabc3045c81f55df942e288c1c88a1c9913464c5ed40a5814a32740568c88814b02940538deeabbb32840a38d6ea4b349640058207013a0ed2613c061184d576e19c91ff0685535e1bc83d329ad392e1e18e4a9c9f391472783c11ca9312e026805318953d060278f40abb3132422e8386aa7b15fca9e4e39822e4c5a719c30505f11d6e374875b072529fe3178a7e8db738e42538e32889f010422786daaba7574c28755d7892a124c00d55d59c56178c6f855058b725412ae9c5170d5a1a8a724c18503911106221844708823922ae8d003013a56a2ae7c5af08da17bc2dd924f09d206f2ae6c6250cda496ca3255cb8a7e061c29a55c98d5a467429c95590a69571ea7d845f2091571601981fc959f0a5c56755c38b6e153411685a4ab830c141178800ab7f189406f915091b3016446c4acb83160bcc56555bd811a026c2445261a4c22d3a6c2cd850c8d56ee19795b986060be2738ce691ce2480aadbc669213133d60bc817f19e956d60738164ab6738c49f88dc2ab63152c20385aaab5f395c2f08dfcab5b025c20284d509ae3fb430c85aaa75b1a8c9d686a4ab5705940b784df270556a6060848898f701440268c7aab4f1abc1978d8ea2ff10e48bf84328ecf2c542d989d887933b2c3b383c8ab4b119c9d455a3861a2662ad0c5af0fe1567e20094f098b7045462d5435aa720d2a4fbc66b0cda27da7fec3131ffa50d2acec18d0271566e39e878d19913bae77590729deb204477a937aab334e1c80155978c6244daacac46d0be13fe63108ff8a813172480c4c5f9d2a50220a2c14518be05046294f6d86323db29ebcd9b1be208446df4c5ba7ae0d2a61fc2d9022513b618982bd1cd246fc62d87e10fd605e406193bf0e761d543758e6528260d24385805104e6050461f80a922de13b40d1542d89d250b2ac9c45f081150b60ca942cab230154132558f852a0cfa7b6c34b1eda3d8aac6d01304c9562e2d78b1685bf0b7c3a655898b5e2a9298dca75226d03e607c85388293045c06f814894e7173480c4a43822e4c6c7ad494b93be252c06f8a4292b3256406f8a729a8b3514664538986360c644ef49fda71227f2ac3c3190cd21fc43ed8f4d0bfa4e32ac2c66d1ed14dee18994129afb16f4a874d6b833a4dea6b2cd6b1aca17846be4d6b8bd2177c6b54a018c4618945004ded9c0a37b42f18e0cab07530c51d558188de459a771ca35128e067450341499dc605228dad1b50dfd55fe55493d112b955f62d0861eaaf709f413d8dac9a3f05049bd42cb9a3e0b2aa61cb292486266aa60d4c12985034e06994cca3f30c848fc5579892213dc254469186421a42abbc3210f791e56317849109d6191c3ca84a894ff18c43158a7e952329f431e8a90a92705cca4952e38b624b8aaa5c5492a95556605f9558875b11341d652578c6a495aa08c3fd282150f6182943ca53b0c2c94e523d89b648f28eac30b23a93a4e2068e92aa2f1834a8b552781825552212c6b5084953ae27094eaa9a3110ca684c2b817230aaa71c05b29c53e5e02a8f96a8971524a25436b81260daa855c453215530962708c24a39b1ac48e6540f8d5a549a9cbc04d281d04f60c4813c8837188c20d46098c461822997c307272d40de3129036a08318848204cd98b62336291bc623246d473e32091cea5e316c4978526d89b649b2923c4e1265d06a626f81a89ee7137c9234c258d6a30923beceb71ee610e2231c5a30b52118c3be544183f207f40ec9440a9ff1334a7f4f0b806e3c2aa49c0a3292503c60bd80f0aa2f184c30d9516aaeb0a4410655738a3a12ec23383f1297155c6246905aa69f18b49a75167833a459aab7c29708ce17c27d4c4f31f5155b639a82d0aacf13ccab3556b8b72327a96bc77508de1ec48aa92d70a394b4e2a292d286cb1abc1b2522f8b720bdc91792ae9ecb3d94736421b8af6081410d55698b0a20f2ab3c19d2859543e2d7950e9c1318d418c8f7b1c123be2864c6b509c60c2c864907caacb13847dd5563822e4bb2882d1050c8d3b962718ee4aac3123c66484bd2627036c989442589c61092aafc5b920ad55762d887baaab70c4ca098141237d556622c8ddaa51716149455427a84e121429a555781be127a0a4c0df0291555622c8488aaa7554c340867729a9554e26a84d1201a185430c92a30d5243642d55551aa9e027c285942eaa9f14242e791feaa9b018473c824aaa97172480c85ab0b6e2e1aaa4c62315dd551e2d485a32a8b0a3c2eb471580a21c52aa1c03907395506152874d1ef554fe19785c9176d54f61528df48f13195c343440f8922103c20b84bb0f123b2aa9dc62320d50d961b286a4aa733c0c16855378c621922a30c32f06ca4a8a9a8c46d26a12056357830328c11ed63da855c8bf315042fc88150b4954d6a7c861927a954ce6c290668d830104360553186321a42a97c3e3073154b61f38480a33f) (ReplayFast.packedGroup 6 0x270c343830b12de4654075807f184d0e2620483890c4e52b250acae50d2a14bc50a859128a926fe184836c8d2b1a544df8ae514bf2b8452f8af70b5e18fc570954915de270c5308ac301921fcc3d690a715e24b9c57e4a619426032497a87750f961fcc3c8848f25c616ec92784e915e23a042068eca94bf16dc2d4854115ca2bdc2d7954901922a8c5778b01142e2bc424782bb241d26fe34a8ae10192297c8cc8aeb15d226fc57385b114c12bae50a8ae18a9217242d54a19942a2b9234ac21f0d2a2b8431386ab0c7e2edc89585d10b2e08dc343830d15ca2bdc50c896e95c32b9434a8a1514c7190c2e492a728112986316864894bf2b942db9409142929762069458943703243244695843e1a545728af7143316bc55195e1142d285658180c9269e2c0234ac28d0d2a19ec34185b7284608dc31486430c7e002c4b792c901b62bdc8cc8aef091e250689e8b028d2b0a3434a823727ce079434f85c9254a189c50a46958622087caa480c9045a1a5431386ab0d0e46344ad896712823f547a695a08d2b1a5430685a30d3e172450ad1990b0e30145c58c1d09722bda34ac22d0622087c50a869520322b94aa480c9143216bc3f88f4d1faa2a8a50cc0c914364d3c50c4a158d0e46344b74a11860a57aa507d3871f0d27164e282f527a927162da840129f2169c2a48fd68f87413ca27861912e1032606486691609122e2328514821f0c1c6ae40c995de043c24587c30a02583406486ab0c4e3cec26f848102562bf4b06830715ca11b460487c917a125c626e840129f2508426a47c395de0324b06848b0d56163c087c6030c0225bc50b80df22ad032608784b5091619a44b8854f0c8615242e48fc918360e642408bed1812111c06486a317ce19d414090190b8e3adc3e18f4b17f125c68cc8587182d25a6aeb93f50035237e26d85010c32184c268859b12d5043e087848b0d5a1404b0982d92332161c5ee46978b2e1a9a2c7cb831ee616645ae441f9f6e187a099c5010dbe57244b540c9821e0b644e2960d066e0c4424585f70cde2f5406490410c961d5439787e106961e2c0ca841f0b1e2f6425a84db275204cc07a8b770d2e129c5e68eb71f96124c268469794be28444b493d115d5163e4e283110cde41043aa834916ae122cb0686970d3e14045f085e317a2163c240441fac1a180c3008de101b60b2424d8a0e81932f544e2848b2c1a237c50a841f01922d745c184b50b3e25aa064cbd915e6583419b848b12e203245bb84a7179a3adcaa985c92221032606490dd01f62dbc5c28141171d28565ab848b2c1a1a5c34f85010b1e2bfc574848125d128362f08348938b043c561441fac1a0cdc19a8311091619bc30a861320661a6c34e904f12e24124aa98ae9138a0fc420282a300c2027c1a4874d0ed6107c82e8aff08ce070c9d449c18b924f8a4b5c50121c517b615292e48bab137478c458f89ba10042da85a705d61a1a2aec3350ba21a8a150c66f0bfe0a94150855c891719ac57b410fac1a17dc337866b0d5e0c0c197949112d6043c28085070a0a122c57d858f0d4616ec2e485d115f2027c2ba9105038e46ea2c7c96b021e1404245866b2c1a185c32195bb14c22be41078b070b1e08145da410f8cd6043c2458afb15ea25ac274960d0bee175430b86130d3231fca7f85a31da216d457045d58cd6043c2458afb12d6583419783030d5e17dc33786a30b7617242328af90aea441414b8eaf06d1122e335960d065e54fc5db8af927f6298410285790b162ed2087c96b2c1a142424582d7021d122e197949128c220549558617222a08ccadd410fac1a0c0c197949112d614242858c130d5e19bc087836927762c0c820848b0e5e298c4e092891429043e35781c1021e027c60b85d50b1d122e4b5850b0a1213a4b06832f29220c0c35785f70cde191c24590410fce1fa40ca872f0d8a1eb41b48297277625ac274960d065e1abc33785ed037a16ec35186131f9228344df928914b9304eb06832f182648e6357902b8c86409a609d60d23322df61978aeda9220b5c9844a138af22c024b5d60d065e1abca90896b14264f3c5be4a13a42a19ac57d857515f125aeb06832f242a19ac815846716fa4f3c4798aed15f625acb0180df14252df6b06832f0d5e48543539521222248e486e8303237a083c25a8c1317ce2ec45fc8b7d094e0b3c52f502bac1a0cbc35786a70b76585481592a30c2a0cbc90a918909a2137425a8481181140ae90a85f70cde19ac8155615ac1a0cbc35786a70b7648542fb866f0cd64f3c815d02b15f54f3e951861509b64f3ab09c5c912213a1e26e84010b6a413c26a8e87092a04d2b08c63f214d583e28086ad0a711f4e29187d31ccd58363368aa29e1b3c34291560b8a9217242d2867512213a063358e80ac130bd409c56078b6e570411794fb0b4e186ca578f52a35702f48d556058a9216dc2d58b87244d580e2fb86012279580670b8dbf0ab638aa7a3c6b506163d1aaffc4e90b7647faafec0df22b5181610285790c090c7e2db85a484070af4101831f05a157ee3358648abf308bc71995f78c3653ea08ec0c702390ea622183a8abeb12dc204411d896e04729c8c31327223992acbc2b92b2d57ce15c866b1de557c618680750b7209ba97bc6ad25ed1b1e3638ecaa11b423476555ef8c82198a969cfc90c32))))) (q (q (q (ReplayFast.packedGroup 6 0x333c22d901895d72bac80c41b18a0e06c2491c923098108061888200984b4fac04f4c1bab921a82609c46728ad30262e49185076a5152602c6430b921aa25fcc5af15c92fb646c86a297cf048c9dd4be197c22f9c208840d19312f9e707841919352f8664e8e1d08263842009c01327552f769c18e730a0e46725ecce7328492f462828507179b0cc49aa4bb5aade35425c7d24d102207ac06d8aec970718fcae4924e94bb100452e4aed9be64944af84a9d861a01d49b84695861a1a524a0caa316062b0c5328a9d142d24b67d6826685870b0ca92414f925a06b404f80b5202d04ce0c592b680ff01fc0a7832f15da2bbc581807f029e25045c18132970b0cbc35792a325f21a8a5c1c32f06061abc79d81b71e5a18441b495b9221e16448c9917b021230524a0c9412a9203245788ae5232a12342d7906a92832504240839900fe053c1978345027e06dc2c89193096a38ec7228e551afe02ac0bb81a10e121b3c7e98c31197d2dde30b95ba96df109454f85071f41250603f814f15f20cbc18186af16062bc457b848d0c5e07141b4864b23261f844a0878b0f3e036c8ca939d09c6443c9a4956095f314049e74a9f89c62be2171cefd2601053e5778ac3153e0b8c03f954901922bf44b78a17232a06745b786ff0f76053ca0b805d2b820a5c8ef8a6496df1e347898af096af06746e942e3953e0b8c355862700fe285c8ca8b570b5a16bca0b905709c22b925abd54901921eec770881114c92a7e1718b570c4e01fc3558f3b2a92032457e8ae50b5e1fcc3ba87ad0f962a7a5abc2e300fe0c1c9b385ad2a92138c06487750f9612c44ad8c7708ce15cc8304a139f6e4122171ca1305c52bee2d790f69427284c03f83072a922c0c5618af115fa12345ab8ae50b6a2beca0b807520b639a45324afb95f62c0a5abc5af08da4682583cf7d1cce0654ad24aff8a02413a57dc0c921d12be6356933894272c0c57882e30c5e2be45728a17019247d491a80db1426505a57cc62f019216bc91a8a1695eb037c8ac4aeb9d6e15c2171cb0302672bc48ca907080ff2bbc171807f026613745758a19282e2bd4aa480c90f761e347c74af585c604cc4f98aeb95d62a8c50b919522b22bc2575c2e3026601fcaa486ab0c4e3a24a0b80c91586270c97a87f308ce1e448468af082672bac09984e92a9203245728afd15e711b42d787ee826704cc1718aeb2a922b9457e85af08da493c2dd80c905ae394c2b9915495d704ccb0882e295d3403426a4aa181365054496413385c601fcaa48ac301922b942d787750f961ec40998afd153f0a94ae741338d5612c4099453d8b723b0a0b0c0751be6354429e816102d929869bd8e6514bf045410f953494370d2410f8297113904ce26d85010266509c30a923c8bf744d42fd88e285c701fc52f84dd153e286c17185ad282e3b0c2009409096a46642c38c1494372c0c46e850114c2309453286311542466450d4aa18c86503ca174a9f94be2c0c577807f142e2a7c57e924312de0b8c2d69417061a01d4200940915e24664246920a953f2a8c50b82bb00fe297c57780c914c23b9c4b786ad0a022c0c56184dd14ca2a74b099198953b0c4c31882bb226e1f643618ea101b60454151819525fa270a530c6ad0a021374a0b840111be413c26a94f90c2a3a2ca10919c94bf2b942d782e3960603241714a198b7248624adc4b103720a2a0dac4e500d606d2448c30d00ea14f40b683f125190b8e9958af083c715249d1407f95de28640f1807f2a920b8c4ad8af7282e18fc853848f01922bc457e84eb2ac641ac73f889112de036c08a81951e8927ce18584e52171256ea0b863f01922a7c24789f30b6a429c54e8aa109d61fc43f9953b24c63ba43d680df071655cc4ad42e39432078c355862700fe0c247448aa30c7e2bdc46e8a17232a25bc15d81172b360b8c16b95e49433078c03f8aa30c4e1aacaa48af714323a240648ac313862994189910694bb16d4a044a199586465450b896f022e3bd45324a158622441a0f1d19303c601fc5518b03142a505c50b82bb14ca285c318913701b6484c8ca4a15943618bc5784a13837237ca34ac5b900ea09b20f1c07f2a922bdc5518ac314ca2c0c06482bd0626441c4e18e690fc21fac39d875505c60b841a48117043e0a5c44e896e80ff2b9457785af00fe1a540f181152a922bdc06487f11cfe498c77484e92052493c5098a5c870f0c4417141e38c7e189ca28854909960634876861e80ff078c30786150c32187434a86ab070e01fca2885c92812552cb02838508c2473a03fcae515de078c34a86ab070e01fc551954915ee284c530407f8d2a2a8c03f8ac31426285203fc1e30d2a1aac1c38a5f0c1e547403f8bb7092e3b6a03fc5d10b2e08dc005801500fd1a5650c859107135154a25852f2a950e1e30a83872bb23fea0f1c3890d021a545748549281214bc0f14ae995ca2bbc50983890d2a2a8c57b848f0b5e552453083f1019256843ea8e811dd21b1427484c1249e045c2dd896f2a1e138c57e4a61891e2c042d78a1514c22b0a573c2d71ca5298631f80c914ca0af431d8a61214e2bf2530c68108da455473e85bb216128562d782a52b9a285a34ac3890cfa19dc3408a190c8615242e494090d4614bca2e43898d2a285431f92bb0711078e313863f0b92489c0f18bb680ff) (ReplayFast.packedGroup 6 0xc6c5494a4194820c64527520fa012483a910c6850d0610f421d95bd01763cf287dd2290875164e7db859300b23c9a75ec3e12bae134a727c12b09be124c20384d69c97027491044878176121a558c54b21f6579254ac08f0122175a2c9cfb70b3a164c04a8ebc948b29145584a518c6e1a3cab68804948b29441908a4515291fd633487f49c8308ccaf24e3d8546416a1d7ce4f1c9639041e28e3c87030e041d79546a90b52141335605ac0a2c9ab07c9cf0b662c22b06d53715192ab655f8aacac1316d47ff95250b4558161c88b14ac0716bc58a55ef8afa3da2af5c5630b4957a6335866d15653e067c08b489d7b152c7938ebd0bad57961ff8ffea59f4b3c26955e1aa3e14bc1f755cf8cee0d84a1255cd8cda2af2ae4c5b10b5e272226cc05500b61362ad4cf952b5156be6808e05059e36f2ad2c53f0a72030422b8484ab37005c1ce55739d6e55caac7c6b32bdd386eac785530aaa386aac7cdb90aa23712abcce251c2610646505573a22216aaab7d4f70b49549614782369e9f3c9c74b94f70a963af2793c5a50b4e016c7db45658aca5492735cf4f2b7a3c9c2444e5b88ae14e272ac6190c2a39aa700cb39168e13dc5aa4dff9c02396c6ff85e31ca91fb62538e1a8be31fb42f840bf817e121a1e4c46b07220e941e455638c5e192268fd3931a3e3d6aaa9c9eb2a9b2554a9fd24314dd452e02c8055229549962749264aa43136cb075403986209ba794c46d0b5e543ca5281bd0be2500c13b81791e512246664917701b62242a5ec05900aa09b2a58c3131ebd495624892549e5f13340c68f2ea95b0a947bd49b3853e26caa48d5f123561a52a45c6152339521e6a88dd9222d2ed65da95f0a8bf11bc58844998b660e4424c412d801e04b296fc30125bd06c635681b080270cbc009535786124d5a8a4c62d22912a463178a90a8bb18d4abc52e78c2e4b9a772c6b51dc950460c5960892b7138c4ad522f89ba5042625c04f18950bbe177922ea8b31ac4a58417d80aa522a08dc17d0235106e1c8841aa1cb02a4872500182f24002a2bc5b7290d4956312925490a319b442852c1a5664b02a13ce131c320f04712542187224b648bb8b2ea5cf187497393fc8ba7174caf452e38fd61d543f386c50546517c97153f5aa6e2a1a9e7c467213d4f0e19b83352211380670095aea74706fc271939d01965092448c38b11214d26183816ea257023489553398cea19e41334f9d83263e72993c49109ee558a991c575132d4c662578f6f8d6a3dba97fc6b5038a491a97cca2b1e26288a97ac45708b2576a974c62f0c6229e295ac18b0ff9468690e91a09b1b3d5c9268a48958f04c456384d50c3a3632563c13109ad04b6182801700124b0495a8227025a027a54cd4bd153129ee3168a7a954f2b1c1898aa6a5bf0c1c95793269cd74b7c7354a7b8c5e18c453d5251a4a2099a3dfc6450f7d4b9e2808acb233917ee9e18802893312642fd50b7860642da812c7250e623b3224cc601093104beaeb812f2049040e081810906cd3f761de8fdd0d414b960368438a5bb00cc01b816ea40348040b752b7984a141460d46cb8d96495a955c66b220d3b7627186b51db94a7eaeb84d0a1870d9c8618538a52b023c04e8486a51b0d6429d527d841e4bfa930c18b2b1d4946920826aa47b024404d81c8a44f037ca9d5213878e44d2907d0d522fd483626d8686a41715ec56b5129841e44a4133407b801201ea8fccb371e262c928ddc9a72486273a8d0d261168146362bd8b52a25706ac18584df024a4456018807b284943de9f385a6a1d3044c015920ca1c718642684cf7861633da86ac08d25b942468488802a193134433e861ea17314540c684d6a163099cae2826aa11b13cc4e84fdf88663f7c21c5075801201bcad5506b8326027a09dc0cb027541860e18ddaa0bb0e54219505b8b665532612c4af0d5a06c473a8c24a01b136c29f85390a0639d27fdcf5721aa3dea60dc6ad18353f5e2d79452953f1ab427184af153e06c473a4fcb89fe10142684fad88ca4c627c7c4f30c4241d47c787749e3b19a478e4f8f8bca176494f42cb891a037c165849a9cfb13cc54d4a678b6246ba46ec30524f91efe8c98a65160a1f643df807f14ce1f843938a1711ba4a244e148dd942e01fc53387e10e4e299415c82c703d618ac89b9195045e237434a8bf891bb23742db822f268639f458093e30b9617347f8809f0246523a73ec7df1cde1f9c3628f59252a13a42338b5d11e639f457b416189ca0582722c22f05f91efe5828a651586285c18d80c91c8a0c6c31887bf2a6e17743614f7386424e94277811726453d2e247849d1eb53d16270853e9e47101c2d14ef5861a3abe03a84e502d53a8627787da9cff05043e34e7d89de2bf270ec1171c39333e152933492831ad40df8d8e8fb32c0c57787d915462c1431580c914ca285c8ca896f057a47e477385d91e2d1f665518b0514ca285c1908ccf09be1f640648e448fb3299450b83211e2e1f644a080db022a3c8a667ca6515462c1450b83210192333c722d2870bb245ca582c07f160938763f88f4d0f8d333e53286310c8e1f843cf878b01922bbc57b848f199245dc7b48ccf01b60e2c44894169c1f06fc3e290c908492246272889094cf191c7b1863114cd333e3f0954901922fe43ba4c998b96173404f4c278b96)) (q (ReplayFast.packedGroup 6 0x8c4796510f8d5e06dc185836d065e16249c08105022256acb05888b07dd3f063e4857f06a223a415a91ff0c523f0278dd5750b123c6c6c34fc18f9215fc19795c92bd21922476c32f06664e045bb42b586161abcb3186a30d4e3e447ca860b0a1e23b45bb82b529453cb6a048ae10cf6522a474c7c90afe0d444748f2d065e0c442bf958525d2191c3f087270e76489406d84df061606dc0b48115279a3f02796c7c90afe0d4447486af2cc61abc35186130d4e06dc796810509be0c2c67b8169221e53fc2d548e989be44ac18586af0f8a14044b596130d4e45f430a86170c1655d41988fcb2c7a03a40a748159696543c58943518f9223a440a83092cba0d42b38d57f14910d463578621146a27ac50e846d0c6239a42d791030fc21f9c3f4829719a21b143d689f92a1e0cbc1a84c7f906231fa40ac7c911d22054b2ed50d25d2191c3f087270c4259dc668932c98ff0c2435786a70a0a141c9dd8c7eaa1b0c243579297865e416e117943d2379205631089eb143a18c473485af0fc233444fc832f2a1a0a5cb38910486a320541b485bb06a123a64748621252e17dc3188a6912aa26bca14829f20b5409e314902714f54a5eac295c90c964a5c3f087272ccd5616ae489a7143a28d44f5829f2cb9543619783030d5e31fe0e2836891d31f24ac28c7f2b924cb4a86863111d24cb263fc7c9065e31fcb36c5c925ed31fe57c95c914f659242dd8c7eac935924471866b13a531fe19783030d5e1a9c35186172b7231fc11981c5202202e41b45585ab9256144fc866d0c9218c44f5558595f228ac518862f0cd6238aa86c95514de2bd453c532d92ba43fc55447c98afe1f24b36932d2b165434b0d94c2aa1b561455e47c98f9218ac33496792a1a46c4586967f8c5613cc73e85db1da159e68d188e2ac3716dc844951123aa01540378be71fe2571c30d8fb7024e41fa7a8c7c509c63f2cb0d47c9a65a59e49a2860d0b6e47540df84e30d6a1f247a885a90b4a16ec22f8f2109d2433ab3cd6792cd959f6a7d95c7081159ee9218b08acf354344ba90ff161159de2d78975154a59d69db8b08acdb59b451d4f6f8fd21eb4a524be7845e57e4a4788dd08be2f9a7a8c2a709c606fc184824f273a05ac7a8907d02123dbc7d38424a8d316dc1179049295e3264ab747c9a68a16dc27183091e8e25048448267051a3d441a187c928d159ce18896718b762372b36c57f2cd959be2c88bdaacdb543450e532d8afe4cb2b34c29f2b294cb6b348a3b151a4cb44ed566b853e092ab34d5c92361599e4e789a7127e4f444d75661836e59846c39381020a33dab32d0c52125598e0db8d8eacc3077c10593fb2aea002c00a8d8f0cea3c9aaddc29506d1509e0889426ab4b015c02d84d4a3370c2c6ae4fa59f4a466a94fcdd9253d4f3e15193ce9cb7396c29f51158b764f6203dc07b16ed2f660df84e3061644525bbc1bf09c64e8c5ec48ed837e3b74ad295a71f2a1f140df84e32b4e3094476828316ed56960df84e30d6a0c2c19795a72b4a040c9ce910f016656ec157861711d943fe06f88fd21fe191a4d6c5b10b5e26b224ec0df093a4f42b2fc5af2b29597631886470fce1b14aca52978c8e1f8439392970c0619224e3c5af0b62271a514ca29022e2512b2dc4011f921374a7d954708ca026c57456398d0a09baaecc18d013d46ce2fb91b2a2ff10047e49547152a11648bf548d80d201bc9f3cc991e45483635a920c8117022c04a82b30a8d47ee02c805501160254a4642318c3217241c495d90b222e1cb1c83b323f608c433a852f27cd582e1cc858d075e01faaecd60b2bb22b821dbd0a5076e169ab2cc45908ae1a9a575c54915d526ee15289baacab501cb2a56498b625922b2bc681281159561de85a6a5e317442e7809e9f832a9455b92f113610ece32185c92c261a8c1d98fc0a34716bc58842b58a0a184c34e8941221e0ad400691a2881f103c28e49bb853e26eab29c5af1589594631693deaa97190c2db85c92a965022b23c6af0c8616dc2e494092c261a8c22e83330a1d552eb238ec2876717242a483b308ba552c8fd564f854e0d6cb26ce750a7d4d3e20084dd27aa135430c86931f914c96544934f14d10d46357819506a24c9428f564b969a26640ce8ad8ac930a7c8825647898a47fa09ac333026959161f78453090d547e23c951eac7f1ab42e493af2c264bdc114963ea54f4a9ca255643811e1222977c5b125dd517e235945eac0b5814581564196723c4c59352b7895e4ada4b9c46f08d625cab1fc507067158f626f86152742184ca51850126ca25a42cc81e8ac774fe43505639846e3b6c04c809d0ba2574c354548b8b2e522ab1bc5a50b4e152c20456358272062c0c686a4ac67142c8e85631880658be2e785a2ac5b1a649fc85a29e473c9c02c8fb71e46006ab15c4652a8d548e25d9283091e2c62953c5490b92190c5c3960b0b4a548c95356298aea2a22b13c5b1136158962d889d4a917507435149718a02237c57f89712915588e32196188d2f1a5c17c56218b6a5592b0fc5b1136d587627485bb25a5586ea8a809eac3315248788b870ad10ac606082b0ac2f0be41a0957385f2062c17f5517aa2e55cab0ac09d041155b62d889d8a453260c1d2899688ff12bc342867908fd164e2a685929527435457442b1a70e0ac2520ca410642) (q (ReplayFast.packedGroup 6 0x4a8c7d686a29f43475c35286a3031a0a247d08e73099a10e28ecd1af1e152f9e5f395c0a3ab46148788235003546ce0749314a3630c2c30d92cb0a9a152ca7a932f236200e48bd51b18a9a152c30d85b509ca56e4a7a85a108752f46200933e891713942008fc9289e2b1c245442589ca100409284d48687139403a85b90d6a3a140df9425274637cc74587c51c8210940c683431ce652244a044258d6a0c2c82784252706040a1a1c19306860a3414a90f086ab2f441538354a35f00648ec5137a6863fc25e8c1bf0f8a10944a095212b4e2f42813cf5b26264f32794c7e90f5a1f9c36287e10ed6421c7944bd9a04e4cba03dcbd900f639ca895c1f9004144562da92f128fd443e08b914298e731cc2ad8cb0a127519c0ef944a9e5b29847e487430b763cb21fdc5b5060a08bca88807300da1f0c02a92af258255cc9e192f107f6169a06cc305045e4224a8887c300aa01cc95792c11c96036283ad2032c3a352a820d3d112c1409e11a92c094e715242da84dd05de3dbc200922f14e653c4a7c822d003604bc64c920725c93fe62e4962285970ae41654e418b72138442088ff0c2218347204f8f8d5e0c242dc84010baa22dc8a9860b0c1a01b42d482292aa13dbe0398397116d3c562dd93e29147511488a88a285df1004a7d95f90c320bba720c22f207a571c8708ff0984b33248a1814121252c1e11793e30b9a585a4bfc4f312fd2a7600b813691970fc44514201840225d4b3d8a1c840330945838a9d119608048e5953f164639a40ce8f6e840316bc4658a9d160e309499589551e2a410436489911cda1fa43d687e70d8a39042b99323037a190ca2585c909d208043544e418cda25744c8959505460a5c844893e984b00844658a351dc63dbc7fc4b07930628ac9218b18953b00844e2c963140e490c56448cb8afe232c6129075204e27142d791cb14de54dc3358b1f119616bc612902720ea27148e58a6f153a54dc3368ebd25ce4ba432387e70d8a1f843938f8f1c822c1cb3349c58042188459d86ad138a15d459b8c7f2c2659b44e8850106224aac59749c58b5e2714871c0df163141d6813802111964ba42d7862113d628ec356907528f631fcb09966d134e140418892ab146141d6a9b86471d7a19ac33687e7146227e436292e71c822c1c4d350278b5e46ba612c8cb12aa260c97480210b5e18848d7899b0d5a4f2c4ae8c25264631fcb09966d127e140418892ab13153096a9b86471d7a19ac3f3898b0d8a4b9c7208b07127d232e0108963140e16bc8d78adb119626dc63f920b20e9232e01085af235e2b6c3568acd119608e481390e30ae6482c2be96132cda5154a078ac30a020cd429796571849438e0108963140e41d687f8ac8a04f18bc54b866d0c9215cc953920a9ff339b45154fc194f2486c5434fa9840a28da7c7d32d13f13d068d8960c9e5b20249014f1b8cd2573278ad1af13352a768d88b29153a28ea772c00d2cf93af6310874d0e9e46cc3ba4e41aa22515c83f903d21120364004818b026e510cae384ff080a438a70ed03d1e2a422263fc9c12c7d2dbe274831118092a861088ecc953f19a43dd4a9d81be27167fc85f70c0644da4b4c5af1439244605d848491d31ab49da483189be3af2097c009025d05861868160902b152cb1847c98a9639023e1c54b2bc91f0631a8f8e8f6f1ad494646f78cda3872360c66b25d9174e33587b68b8f190c2e94547a55a4802201c4e515390f0e1e186c0825f024c09743b7861a41d21aac7c516dd0a862bc82a086a356944b442ef938a1f0a118c17b1e81086e31a8fa883f70244ad6417d80ae0bba011c17300450366059817c80431f24118821b065e036401082a9066620c497840d984361f24010857f06a208c42a3832f01b2100c19992f081b30cc41db40218f9208c410d80d90d5e008419989110b6e5274a2693ba80431f24357857f06a208c410d832f102a03641aa834f06620ccc09f86450b1255d44188d9f1b8635bc9dd843f1c6209fc11c86890b6e07ec22e8fa108c2169c71293f1049e02ac2e38ca10f82008437b41fb887e38c413f803f0d1238b4a6a81790a5e114c9f88e25125e171c05581fa81b3086c3e4857f06a203641184403861606ec8ea80690d0251240b1c16f01964e0a06cc30b0a8e1abc2db91d504de4eac037816308ba168c30c861b0c1a3edc761815f01b1058e03785b72b860c2c2a386af23fe535430a86170c16100c761815f003603660ae816306da03f406c48158f92086c19882310afe0d441dbc4df0b6e475476191530c16554215ac61526c9086e11887c90afe0d443579663054e0aa414b961b056a172441892f114f60edc32387e70e261b1447495e90b764c9410d881491d358cc30a9550876f2a7c2838aa0856b16dc3579663054e0aa41858c7f0d461a9c30985a30b4a53fc633824f02ca04141b3423191d208c43e4857f06a219142e785c90ba23b9400982b503760cbc199830b270204140888047017605bc0b295ab2c161a049048017076d3b9611887c911d216ec2bf86af2b92409cb2448ed86163b94081939c91d31f242bf8351046219142e485d111d21624b30834f1e3523a62e885cf22561abcb31869da276532a15ac6451e3508c632287c90afe0d4447482b51f821a74476832f06620ccc357850f1f2a4bd422e8461221e) (ReplayFast.packedGroup 6 0x3c245304fa78c760c6c2de929a86fb01d445b93f9080216e47e495c30b4e186430d860d0c2608a49ea8fa706fa5372b0cc16d2073087c81c4a11825608bc50855d38c1a3f22757cf5b0e4a3d3415d830d0d2a57c410f829705ce477408a81951d5d51b61898a1aa7f304a424a93d4a62716dc186826f04d201bc9894a5f8c6e0c8434788030e7650fc52f87c6a59b07e41568d94a2af43d446c95d29f4f139488b8fa709a12d76300860322ad28465088b5ca447189433685af2b420dfc3388f4d032a488a945c3110d4a1a8c27485bb1df60d1c2f74c5b8cee19d4186806928da531a50dcc5b01b63d6c39287271e9a1d3450d8fd498b7139403a830d1be605b40ca8c5a874f16c41d35273861a09a28f5c62323d5488e3979026a40f0c2481e822f11ba57e4a1e87c30c2e0bf4870845f285e3a5c0be5189861216dc11788dd2bf250f48c4845f152a3a5c92851f78b72481c8e29486a27b16dc81e822f0c3655ba76cc63706423a82761c5b1251207c4395871f2cd52bee0ca8afa9d8313742da860f0c323b0c563473da59a1cf2717c66924e5341e16b928a8fdb38bc3f68d069cef216c64c4aff8b62269c57f8947037e3a2a57fc5b1134e1ab41848e7715fe28c472089f909c214f4a758645027e045cb1a92ff00fe15f42c88b8a868728ec2d889a712d23b647608343128d3b665038e6d0fd61d544f58e719ce2177499a4ec1947625a42708a231d8225a42d68e6d0d8e1f841c5879f08663b641f8922314613b062d889a7144612344b48e4113f213842d688ff0c5e191423c8a1723ee15f43f0913d0e7607142c88b971cfe27aa20ac59119110a662798ec124ad088626693f883df1b4c20a844b00a6028c7e18089034207bc1108299048d4c7698e80649d673acc767560d896e1432b05cf5308ca14eab04d56d0fe957de91784d0974307e4a158ba08873030421c542ba8562762825d04b20a157ae0c990f490471ac441152f38b624bca2e9c49109ee174aaf2c4f315e14da631b82d126d21ef2ae6c29d03e249ba7b3d289053a3d9aad6c1eb004156ae2bc829f040a3d9c944559ba35e59f2a27c62519a12bae2db93af03be2baaa19c2a524dd3fce99d8ff2a46f0a9414f89b69a3f1d5439787431a3d46862798e08986b30d41678c6aa2ff281c0f889b6a12319e433a82ad1eee3e641364ffb927e27540ce89b69f03273c0f88a229d633e048d08b3a97a30c14357832f17ce416a563c4dd0b6a596c8bf4805abee41fa3adc2a51ff5144618384df0b6a10045e8944f158e183c30c85111d6112a62469112874f07c442840ef891a18cc279925721223d744018805100e1e2c3cc87ad1e2612a428f802701de0e9c3ad51518b5e48da78fceb728663c7c21942c385860ed2451c62522a11d7e3f087df0f3e39bc45145618ac244420fac2f321d9000e0fa875f094e11340019162892f125c75c5595962e29a418d8ac49f0346847c04fdd830a061c90a4385870a3f7249dc2a5127526ce15289b2ab2317245754f93813a3e4aac2c1df23520992ab1c0092b35318e6318408a7d702ec9f55543850e2edaa9fd57527f62eda967cfdb22221a82899c459249d175e22c85d69b07137c9674d7b8cee44ca6b4cdb9089a370213cc03f04f135966b28d7b1b06178c6b4550593162d1c9218a3084f3074413c8714a35709b48d5826eaa0313a457952718a1e1a82879c66d12ff16bc96b497389de25fa4b6c97312d93bfe2778eff1991176e334956321e6176c938545f89ba286276ac5bd0c6613a476a4ae5a8be11b457254d58c4e5352a7ad2bd163d53563558e88982f305c32445fb8bf61a3a3d5c66b09d62bca264c4c90a1d17fe8aa85eb0bfe17dc3d551398b6215e42de9138a97316c489cd13925e542fe2798f598a3a42fc7ac54918cd219ac5a4548b8a922e1caf55489960a13bc57b547f88d62bf2a2bc99b1476037c594544b8c46189451154459bb210e27a7d3871e9d4fc62db8407245e0d429e5c38b116d431627986350cd248cc86287daa1f743ec24053c3872e01c445b53b5861606dc8d953a388de086a9cec6692729424684892568c13123431c86088efb3adc3be843aa0f711a483d536d8cee54029a7d04f1f9253e49ea90d5031a236299fc509013d4cc62da904f080248ba997c4011db222dcb04800b26d9402664c856888e716d42008ed908e6551c30c93d5209e0634804532d993243c2992cf270b52117c6ed5313845a0d42976c22b288d30266138c08a5cf01cc1cb9504a5cb469c8b452cb80ae016402a944904d94b2602c9590a55b138c0dc8fa281cf002409480e725914aae2da83ff072a52e2953c39d2a864c52946c7270e76409a8e3c4e500e2471a8e2c4e500e24712758c5b51d62168c7ff806b11b1491609382fea45f58ac2d1500387fe006a62bc075061a16d427294910d2a57c46f9816b045208b480180cb056621ac62b843c9f973f2c900520b820e04346f95201860e2f4430c848a9f9716d427283071f9649145e84fcb82564d3a1a8c4df22fa0d427d6c6151f953e8609380e702d11b8e272830b22f65094073938287631b8c1b3438187620e020f1c5b503c60f54b0c4e8b89ca16e48a9830b0d5e475c29e86111f5a3a1474580751be6509406592011f420da2900d3831f921a7c8274fad8d5e0c2c19793312552)))) (q (q (ReplayFast.packedGroup 6 0x146c6e0845d29fe3494236803d09fa337c00f800100ca1f4408d827120d636d2069c443014e007c20880d2834b06040868d6101fe33e40ba8dbd09fa337c25f8dc103de146c6dd84111fc506066de8db71fa61b343ab81a5077e0f040c041a59b7a36dc7e986cd0eae106427e8cdf003e01746df81a51b720f6c1398eb715e236ec21a810d1dda2b8c4b384eb02ca08f46e041a59fa61b443ae8419034907be1e78eb68313108424240e382ea13f466f80c3007a051c051801f00a600045d38bab277e3cac37486eb0dda146436781ff0e161b94071840b082636dc01783df0736120c1b78dc103de1af2011c40b07e2108421185651b6e31ac36886d30d9e013405186eb0e1a008c6928e910311008e27e8cdf08ce0314a498023254203c4b1e41898312063426694da831336e402084fd19be00046e08d6902f20f4436c937f04e233e40c48f3c890b114c00083e90909159627e8cdf0816108c3728c6a89f702a47cd43f58186458a1e8c4a706f358f46df427384e636f41bc83d1252237141da8461013a00045d485e31b620fd41cc84e129c21df21fac379006a43ac1cd84e10f6e0aca1e8c3cf1b7d09ce6df810d1b7e35841ed8eb72c7a36dc6de8dbb081a02ac28c84fd19be05d47f18c6b1e8604fca9594d70e1108f623094ff031a402c6dd41a586e20e4a0c0cdb91d6e1592075c2b9204a2042069c06506ee45e2066c10d1b7d02c61f48dbe80c7344c8ec4001acae018c6e080b71ac205e405d8dbd0a361114b1f80a1019a11c43c2870d034602c466f80b71ac20004046813f02860f42066c0bb0eda36f2058c0bb1b7a018c6e080b71ac2146c222963f0142007c0a3811d1b6e02c436a80648163000405d8dbd0122102c2088ccb1b75000625b80d3000234940588c6b02860fd2058c273096e000469280d3027e02c46b0814119be0334a5b4001acae504413980d3027e2b2c6da80631b82060405d8dbd014202dc6b0851b00020d1c0d240d387ea02bc63580bb1b7a018c6e0844504e658fc050851b02f203ac6da80d319f204746db823d09f61d2438781a289fb041c6df423d80c6370404884a7204636e208ec4190daa3f4a075c0631b8205e405d8dbd0a3602bc63580a1034600060318dc102f202ec6de851b009a1114b1f80a10e0e1c3c3d4878709fa11c434584111b8a36ec2cf957b00021b5c0208db880c708f405b8d6104e602bc63580630286051c6928cdf01aa00ac075406380c636dc05d8dbd015e31ac05c8db1047a09cc05b8d6111763f4c36686f30bc637144af80d31596536467c811d1a49257e05c823d016e58fc023895e87b336fc1ed8db8847b04fc0318db704e602dc6b088bb017636f405080b9015e36c46358fd30da61c342f18dc51d663e6c6da406384e602dc6b088bb2c7e02ec6de80a1017202bc0178db118d601346df84bf07c636e402084431b863a4c0838cdf02ca007c11e80630d9a0f6436b8db504ee3b3c6e24e93816e358401780af18d636fc6e183e3017209ccb1f80bb1b7a0284046808f12be034c5658cf91a4a3c14b18495f9b6235846da836312bd370e09f8143028e34948c08cde917705dc0ba8db501a633e211ec2730c36185c30e808f175208e411e82f71b5915967498dba84e709cc6df43d1aa363492139c273017636f41e88db9015e31ac05c8db1117636dc2b283ed1b85159605d8dbd083258fc03f856491770f8c05c8db1017636f41e88db90bc658ac6e24565816e358405d8dbd088658fc05090d50a3211c43c086cf2c450f66188834721ca0d8c45d43d1a82209cc05d8dbd175202446e183d90aca3f6a139c3d104e5370e2f48dc287a3370405d8dbd0a360fd2139cdc107a236e40578c6b07ea013402080bb1b7a1114b1f80a104e640043bf84710edb102c2088419017236ec6db8db1005e17a46e183e5213509ceb2480bb1b7a1114b1f80b91b6209d41398db51b5a596c3c187810ec61db42cf8dbb06ee10449f490fd07e6129c69284b719f20bd409e565bac7e02ec6de80a108e210442cf8dbaac3b178c6e254d78eda3a4a25cc59f1b890f466e0965b07a236ec05c8db104ee09ccb0e8dc487a302ec6de844507a21e043b686cf0972504605c8db0897302ec6de827504e636d46d680af18d612e4a6b8db689733bb47e984b7097204fca088d2487a358fc05d8dbd014211c4208840d18d636dc0598db104ee0f42b2dc0012caf02bc635400180020fd605b8d6087a317a46e283d11b85000602680bb1b7a370422296570eae4004000965b1b7610441fa565b808e3adab2bd63f017636f405080910efe11c420c8db72047408c6df563f9b7e02ec6de80912c7e596c6e183c72cad596eb1f83bf0ac25926b248dc4acaf408c6db4f2b828e3cac9df5649817636f405c85e31b6158fe1df80bb1b7a02846dc80b9015e02dc0208443078236c46358d611b6e0134b1886cf2c56371413b963eac57010405d8dbd088602dc6b080af18d658c436687570d9e00bcb1596491b760ddc1fa5649817236c405b8d61015e31ac02680a10b3e36b4139963f8db205d4b1ec0ff19f158ae05d962b1b7958c601796232c57102c208909b1b75588e372810719bd58762cf8dac9feb1aac31f924f1fea1a8a784c6270d563cea52fc4010b6a0c8452f85bb25a6169c274821f0f7a3de4a1f4a618626) (ReplayFast.packedGroup 6 0x4d435244fd8d5a136c9fe860f09f914b635689412cb24eea292d2f1142513f618490a089eb1abc6ef44bf854a529a25cd10f09de41e2242c671213e1d54233834d032a0a2a241c4e12abd112e9c38faa886b08142f585ff0f9a17cc3da442992960b32213c0df23d510461c88af0881b0ae430443f99b2e3672187c233061d0f661968d8a87a3386cad943a993b607c451d439ba30651d40ce917e87273fc4adc42f98d0e184417c438799324f8a1a1c6230c4a2792140c63509e6123433486232466425c9ce87f30fea1f6c0bb80ab0f36111c1408437095501eeaed807b05ab18547a84203833e4f74291412dac6e392c46e4119840a0002058c119016216b44f58a6f14f2472c83889551cda036c18680752ae237cc0dc8a86823304b408c86310162192c3f087eb0e4e1cec3c5879f0eaa0e1c738834305aa251c5118a2b1e261234aad820327be0bbc5188305128e16b4771814109c23eec260860d07e253ea16ac6310c961fac3aa80b11fd239740f583fb29620b521c3ca0705372b249e88962840759c44fc412d823202c403a86310c961f843c5879f0406288c1ba812c840718c432587eb0eaa1f8439d872700ea3fa472e8b8f01b607ac1b79511152d04b65158a3127963b2a08cc63101620c2408c84e500ea06dc0b7864b01b61f847f4878b25f1046614d83430c6219141c386af01620c242d6864b1fd239743f081eb0e760fec16a839302321384a7581c525fe3eecb1a91930b2246545c58c09172e4b3c0a0922917f9046632286310c961f8439d88db0fd21eb43ef87310f3e1e2c7f485af2c8e346c1cd80df2a0a26444c19177205e3b4c3ca930104060464096439b92f22c6459193d3163d0e4e357830914ba13742ea84011d82135c30690390b510e1e32280b1144628ac86689470d8e191c8cf8aff07161fa451a8f8f0f5a28c4817814126010d0e51d94571fd10b4606f899085371a2414d8a2b068659fc51a429b85a20e1c2bf829b24862c64b3f8b228537260c14d8990870f02c4184864509c21ad497f91930b2242841bccbdb0222305216acaa901be2572168c0b1061201d40db917b01b63fa42bf8a23233e28aa14dc4f30bb502c62d8857f0c8a00144d389cf10c216b44d78631057251dc73490830fc2036c06f80dd0e761e7c8c193b509ca0c2c0db816f02d201ac08a829b0162276c3e382d12c4e1ad476e92ff1f42048c742859123aa2f14b058c991d2d02c6002830b0b6221842d686af23ae0b547ca80b085ab1abc4d389af0572569cb31838713610b462d889d50d121f1c8a196272402274a14dc1b71cd21fa43d687df0e6239bc31885b110be0a5c2f3829b04220b4416a83111282363c4ea86af0a3a148c4ed84f309ea45ba1bac48f11210dbe272830d00ea586434a4273a8f628e211ec5bd12ad07cea66811283df01bc135418989c248120c0c5b72c5d038e2ba947681a716c482240d189be2842002d23701c60ab4002858905b237d2002c54f030248dc07180d3055a0b645df864d0fc2289c7c08f690b6207cc4d3885d10be274406891f503da18bc24682c501ba1f5c1ba8004830348dc0fc82ad1b2204446c9417389c2138c10040e38afe034e15689bb03f250ac16c8d9081a3276436389d0819b14044b58295233902c635782af27564d02011cdd10aaa3932001c75d0725000600080cd1ac10006001800101a1000e1ec83bf000636dc1f18dbe8007000c6dd8377004600046de851b0156112c20684710f06038c3b183a88003000406980b101c633746dc40e387a2008a069c379000636ec74a8db70046038c6358c3109fa337c06180031b76112c1df83d703de36e2011cdbf1b82008c0b980d181a603420b9cdc100460004a7740d389fa337c0a380d281a330c4635402387c60fa40118db7077e36e40018dbb1b7a103427e8cdf004e1124678402387b611841da800d004501de85c850c804700040244003800631ac0668d6109fa337c0a380d31b7e008c2424003800636e4a698dbe800713f466f80cd1ac201dc6928173009e03440018181084636f420581891b6e016c000812d04e2027c0c9823d1b6904b61e0844306e2010405580270dae1d6203bc0d1030210a42138dbf175201dc0ad86870a5a53fa03bc0030002016c068818d013e13346f4959d001201dc09683350a2d03460c084231b7a06246db83c1088603346b080ab0816370428d84710f061d8c1b740038302108c6de81891b6e0f0422180cd1ac202ac20584fd19be11741fc8dc1073605e428d81a308e204fc0a0877f1a4a000c0688cf8830303346b082731b7a02ac0c0845d086906066df8411090636fc5d4901327020c340c0852d0a4a42820c0d381202604fc01482731b7a110c0208483019a358405584fd19be53fc69292fd018a137c28781931b6a1bd46d6859f223a0602241c0cd1ac209cc6de80ab086b37040bc851b0736068c09f9012873736fc1cd8411a9a636e21cdc1891b6e1c2c3b18dc106df0f44a684273890a36fa11ec281097255ea0ffc3c1088607be8b184a7034b1bc43b28fe6831336fc27e8cdf073e31ac0c480d3028e04346b04189831236fa0c0d61d1b610396062814101ca3ee2069cdbf030236f427e8cdf005e0f8c0868d6101fe33e40d28db90886034c6dd837b03de05d48b88fe283df016c6de80a70a32)) (q (ReplayFast.packedGroup 6 0x176c25c8249218204bc4af88032aee2a22097c5b50d12146426e840108e62b1c1cb86190b26413c097920f28be2b5a124d0c10bb612e42c286410f8216d442d8549027e0b6c476840114e6567ca7c8b87265e16ec10f856d079e0f3492b865f22be200c359805d0e3a587c4db9237049123b62ed84b90b0a19042a488ed022e4f4c88087a10b761e642b383a328b923b66838ad08973176c47684b90c821f042e585490b6a0b6c064846f053216ec8c290f10b46473c1da8cff15d6522a25cc077168a0324592846f0971257e03b879f27a62d12476c5db0c4e1f042da813f05b61a2428c84dd080223b456386190c36184c82790d51d3e3f7a476c40109ba189c2da85490b9619049a7861d1fbe1224ade8a928bb71f042da80770bb61a2428c8b510a9223b44af84dd0802567c9a785bb0c1e185430e8fdf08ce0a624afc5db09e6257a476c7c100ee176c5a8813f09e618d4476895f92be200cabb8a8a92bf176c3cf93d3168d23b62da885b2b3e29cc2dd8a272c1101de3e085db0a9e16f497587d91006201c064873b0f161e7c3d693d311da2c9c16d8b1f027e1a2428c84dd08022b1c30c86130966413c9ea8077215243548b084651e222afc6668ac88f831f044b3895f12d6341c589496b85b613cc31a896b14823be24b5c8090eaa35ac5624967819213cc237851d0f621c9cb3a8a1c8f832c542edc4f30cd21f042ed495f877e16f497588030e761e2c40387ad161223b6279848d01de126c73f851e91bf11b42d78623215e3a34362928a91770c3434092688f87049c3e18f3b1f6e16d496092b50b491fe615c87f910212246320933290c30c3485045f78c4211b498285f72205052e152965e80bf017c0cd814a90bb1894a8588510ce20a5c0f58743271e099a36fc6690f761cd436f8e2e8fb311bc85f47d78cea46ac3f247d1a2ba204227dc17709f50e4ea4f839283df0c340f747cda34a56123dec39120f51ede1838fa08eb3026c3ac47b580f62f72288c5111f951ea618692ca825f005409741f5831607d22e5c5cb29e51e562db948c86bb0d74b274787a1860db23c2d427075d1a5e34186968f07184cb16477d8cd64c9a365c6690d951db6ad2929e8ecb16bcb34475d8d6a23b22a5c5b120a50e062a583808eb3027497a45938a92164a3abc0df091e045c52192d129911d26358870fa18e12c4145853907d63a9487480091d7d1bd616b84b11c1d1bce2d895ee89f30b5c27c46f1881612042368e228ddb1894aae81f123d11b5e15f90b0819329943df8b030dae2b0c50b82b901922bbc37986ed15461bc44b791951dce5324a0b8bf9022e517c57b46f18de22c1437a95e515f91bd637884e90f7e410c58146ed95de1bc427487bf1606285c15c80c90dd91bce57786f109d21efc5818a1705722c14064832115461bb63768ee712de1bcc8218afc8de7579458246ed8dae2b0c18186f10f7e2c0ca0b8bf90dda517ca448afc8de3285c15c8b050c6e0324378896f15de4f447738725282e39bcabb87bd0d1a59cc55146f18de22bf436b8ac30f7e2c0c379831105ae41f2379caef0de22bf427186d7158606fc1858a17160a1ef440187270f3e4a3455192791bc205a457b811522151bc650b9549160a1bc4551957710061c9c39d9225249a036c0f58cd1282e0dbc5fc46f18a321b5c56187bf16061acc3138f3b17f22b94aa480c90fdd1b5e36b8afd14ca2c14af2935e8daf1efc5818b0514ca0c6c36b80c92a92441c4e183051e021bb62d6818917f11b5e55186d715fa2bc458282a523411b5e55187d914ca1bb436b8b05063251643208e8316011bb65828bf90de225bc3768b010a923cb457b811708ea2bc2378cbf9282e2c14a058afd054a4d7c53094888ddb2c1418c8e828dbf0ae455095b68db30a9424246d7960a0c6436b89c326f2285a36bc591281625bc0648a1705763b9c57746d5a1fe2c8a304d207231117fe08b949b211517ce3c5879f06e917ae2e49467138208a47fa45e78cd655722b2c2d9023114b6200959f1826445a280c5b51dae02d445b44f98d6645020eac66b0ce21d0cac3938d211613e40ea871489fb189424ac5b10fe511d6190931685ab4d0c3409356838f12348c841b399c61974675414f81be2c8a09ac5bd0aea4a6203dc1352752548428084af00f65054212897080f71b7c03d8135275202ec97840cd98e6331a03dc50100f6237c356924f12d61a9c30a93fd21b20332053c0a7023904d636f85010d5a04d48ce86a70c2a4ff40c181c325e104d636f85010d5a136c09a9559021a14d209ac07b12d6185430993fd21b20c7c280807b249e0012066c31f000901ee36f85010d5a01ec06681b32762071c04f85d10d4d033606680bb27510336280807b019a1ab426d8971219d03369d485010d5a03344a0919d0d4e0a2406082d4819b4ea4066807b0026548436f833106161ab42808333029e03042b2407b819a140457c86ad09b60274048809b026a4ea422984752cb2116403d8ae8826b026c2808af909b606fc2028ae8819b140457c86ad09b613f424a813509a2101426d85010d5a2be427e8495026a134436f83092142182c35280cd12d655449d8859f05524ea405a8800892b14041aa86df11e613f4092852d06620c243568af9092a053c9dd856582123d1a24ac4db1f5a4bd209ac615092a) (q (ReplayFast.packedGroup 6 0x21be03e924b09ba21bc48080ed009e013406f90510dfe1e3424f8f130966104620888e490df03b4446887710e612cc43d87bd10dd202e3598627101622e4334887f115a21a4027804d185201f48cd881690ff16c42d7884728be22aa405c6b30c4e21fc03e919b1106013c026805111b61cfc3a087790e0641444179087207e16c4405487f9646220c46d873f0ef2421c027805111c240fca2f85b110bd0336497804d00a2033443f8c6918da167c2a88c74819b24bc39e804d00a232142cf80cc90ff01342a985551966167c63d473d80a601347e78c6e857b1dec8a7414d910e24cc31f814d0e7a20fca2f886710e60af44a78868857b013c029804d00a20af4173873f0ef2417a39ec6af01da18fc16b84b328c220e443b886f10d215cc311866d025d05360a6887f12522df447688db05761cf2476c04f009a22b406f90511dde23b24a7c2d728c124a60268ec31025053603e814c91a32134784884690172084a2f880a829b03b431f86270d5e466c0a6880b28be208441282d7096620a4a30881d091a205c3369112829b013c02688d1029a24a437f48d18c4a03b431f86af01be213c16b84b328be518441c88d111c222b42b990f292531e3477088110592181c24d889691db18fc16b9461115a3c4c4574887809e01344948a3510fe20bc59180df20a248b4486487f8c4e1abc185885b80fa357242bc66b24691fd632280048fb337840ca94a48d874c4c11480690a164cfa059c22f0b6e0c1c84495111c3a52f414b80b300de0b04361852506224d1a3e0d5c30f670c3426f931325ba0d423ccc5b1134d0f2626e853c846328ac51183c91439025e1188a34812b016402d8095012e3faa3b8c74703f91dbe06084810b7243ea3b0d2c1153a0bf23a4cf8b04dd1d1e00c870e8e5719c4324872f2c524934a3d470f8b6e153438741dd8b6e07f40ee870f845a16fa370ca8b169a2d1c5aa8ed91575197e00d92af28b5176e34081fd2979170602d90028b7f1694ac985a88a4306ac6c744f996da1a1a25cca7d15222cfa076c2d701d912ae0eb95c4892b51040b7419b930213cc0cd448783be46a41334473811e3e32227c66b24a90f3e6d28da30782369a1e6c1f113910ee601f941883c3083c0f095751c6508f61248a2a83e719a489c40ef84de00b4a2040ed81da08f44f540ed8ff608f454686b31d46198c30986170c2a189c74e81f30b7a19a411e86250d663a8c2b980ed06120f32076c23d0d6607cc53c83bf0b7a18940768ea30ae6198c1dc82cd0e561b1497980ef135d0ee6359823d03e629e41df86250cc650a4077c0ef03e616f43598ea30ae6198c31483b881df16f42d78a6929d629bc0778a86879b52e44d743b98cd23c743ba8856847b08f40f943ab87720eec00c961483e7563c54481f301da563c8e191f885ff2cf4547915b165507ce0f9958f144907ceac78a2d01da563c3fd86b313da28f40f98a3509e63c4c85e878b06220c843d889fb0a3e0c0c81641f38d6607140f9870f0ff6563c44386b30cc6184c30b84db26da35ec7d282871f3a51a415741f3838a1accac78ea30a6e0fac2c540ed81da563c51b80ed01b6563c3fd82ff03e60fda17fc3cf0c4a0f3407680db0d66198c314958f0cd20bfc1d58b23161613cc0f9897b08da16bc0208efb15561f6c0ca90b68757037c17f8669079e18941e680ed01b6563c0f9814f12ee11b42d7939485ff0f3c06d86b30cc6185c3fd8e0f038a21fc86e90130e921a1426d936d1af63e941d5832b05fe0934a8882ae879f03b406d86b32b1e07cc1e7814f09c2071438743cf8ff6563c07680db03e60fdc28c83ce87ef267406f8b2a829f053c4c943cf879a1acc33186130c2a563c3fd84f326624b0a1e6c0ed2b1e2c6c06d958f01da28b406f81f313090eae3fd86b32196044a076c0ed047b1acc751958f040a0004a94820f2aea082c8d4800b002a541c79340ed879e27ac1fb83cd14de037c4a780ed0756254a076c3cf079a27ac53780df129e1234ac7823d01b6071443f80ed0e92136c7ae84f712a10fde4f580db2b1e29c406f81f312ad0f3e3fd89ef12b20f3606d81f386161acc33186170ff613e40db836d022607cc14380b921ba063c00495b5055e3bd488e918e875713cc2de87d91eb211b4077439793d6037c4aa41f38d6607cc1b34377a06a4eb2191cfed06d109260f889d084633d6c55b419b89d6263a0cbc2a512c5050e1449542828319b424a412f8b624b5a02fc2b9261e0c6c75d821126d10106279866900ee2bcc03b840b0b5e11b409785c10b7e146434481410a1a427425b805f0336065c02094fd0a2a2f8c0c6819106422e241188b78808311742308c0117e6014c020949480bf1a2428c81410a1a12dc03b840b213a17d42d7846d025e17042df863509e614845c887b10f661ebc3a386fd0ed61e64737845d08c2421c77c957718022fcc191804106ee0fdc3b787710dd61b8402f8f310955050603b840b0b5e11b409785c10b7e16f428c84f3181612041df8141172a148405f87b108aa114c3cf8bfb18064f4c1bb87610755050628c8481077e066c0cb848708aa114c5fd8c0306ee014c227412f89e618d4344851924ae1fd440387ad0a4204bc60f8c0b08b2121a097c13f213a435460784650a2a06345c4814102862dc4a8c8b5e80ef01dc3e0813f09e6) (ReplayFast.packedGroup 6 0x32cc2538c3c86a301346548ca3186e129c486891509de242a179c209249e00e405f8081009e01346288c5504660cec62442338d1609ac49584eb1241082605f8081009e01340288209031a064c6258c430b3e2edc2864209817e00e404093071d6a189c6258e7321da132c00a861f0a1e0134029809d08ca11842a48209125d00e60408039009e01340288123216900e6040804f009a014485a82f31e1200e417a9337113900e697682f3007208cc44e83378512237201cc12701020bcc18686271e7616d419b8d51290e471c01c87d6866f012c09391f7066e1394210876f2b810cde2da804b2c0e21aa179c0bf0102189c1a883370c7e4aec631822f06f60bcc9cb4337866e02042319399266e5702231c081017e0d441bdd51111ba166cacd4351810201340298051045e31f2104d015041231ba19bc0bf0102544415ec747203d02fe06880be84a722e4378888c817f02fc0408253024a04a42dc830d0096014c0268051080222dc1be886b18fa0a3ca1c8f53045a47dc13791af254d094e2008c4a817f0c3431380bf019f1aac42d40bf89be0204186804f009a01444188927019e05ac6218adf189224a4625804f009a11b420280bf189903a6523892a819f094c86a8091011e04a4040804b057a4d9420385b709be0c34313854701d20d443a4822d2b863a5c067826c857b0c3404084df0096014c0268051099e31f411695d701d2151a135c8c1122a0c644574253810204942db862709be21840258253001609ac30c84cf08c6168c73b892f24fa013402983370e7909ae025808109be094c00685b7024a0c3407482bd04d60c7c2d18229080a151a135c5b7061a01340288549125e0dec136826b2caa31ec643912f0ab631a21bdc549125e189c26f8861061a014c02682290b42151c2688cb908c232b42a88cb7066f196464d42bd8b6e014c02680511cee0af463e859d2bed0af62db84050b3e3a5c13542538b6e04a4092830d0b26094c00d8749045a570c9c38e772add094e2db81290b26049400c93e727e1033e3208f0a81030c3431380810d56216c067804f00a622d448d888311b61d043d2824fa05224020eac2bd210d021e83f822f05820bf419b8524810b1de43bb408391b62232040c075047202040418085010e013c0298051049e094c0678257118a23ac48b8ab70b5e422c0ea87410bea411a12bc04f00a6013402884c10ee6417c38788bc84a724ac32788f6819f0c34067806900de249c025804f00a241fc2db8805045e186c16090ab1e4e34d417e93251fda344428d8d38849f033c03a84df06f6247c03a804f00a20344418825711ca34d46a48253049e0a349cd931291cb013c028846d11ee22ac8458743101254c4472425780ea095c236892991ee0c644554257861a189c027805300a2353c69a8257049e167c6ae8d3f1ab217846a186591aad247e8559125271520c60278051117a22a42d7903f10d90dee067806f00ea23ac2d780d1125619a4462804f00a22adc845874310120dec41884e92aee227a1bdc04f00a208b45c08670819f247c33a86ab019e0dec092812900d201bc2c985a30b5208b446c83508e1f22ac4738eeb2115130602780511e9a13044618921211622c2260cf4d1dd2013c029805120e6130483488b88ca7164ca7d464f809e014c0268921122a417c81d8f82819f033c48f86ab1cf605440ab806f0c4e0dec26783511d72194c32890dd02250dee493891f0d56232449b804f114224049a5891a819f247c35586750096033c06ac06900de01d40688123024e08bc84483870e8e164c7a740cf8096247c3558e7b0cea05440ab806f00ea30c406786ab215619d41c0840706f604f48f286591fed033e067933901aa0d447c9840881ab01a403a870f2b8604942028e771d2d033e0a8815d00de0c34313822d049e168400d80cf01aa187c32786410ca6083c6c3491f82ba189c430491380fa1a1a41bd40b106d24166388cc50ab632ba41bc14d106d23b634588650546233241bc88311da20da47ac04d00a2152a476c307208613a447688b511920134028888691db013c02980511096213c42988471086236c31e874126e61e94432902900f6215246bc8430c6e4dca467c8a9111e4b8445c48a5809a0144444c54b0b6239e2443c8db10ff1cfc43dc71f0a9521be2a593211ef905360a6893310c712c4076483780fa4d9a3d1d26720511e3eae385b7045e44da208d3450c2240f20a6c04f00a601340a689270822247c48290290f421e9c770878d0e0a22244529051106e4a24431878f01b63c4c489478f829a249c20881b700a6013c48f890520521e8c3bc804d1be6417c47a441d8f1e1072378d08111b5104648d80ed00fa12cc16b86b30c4e012c0278053009a202c3d387050e86220c46d88b52612143437888f923c241442088c9f10511bc602582d70d66202c3d3874311b622d498483030f3e1ec402786f11212599498b46f189d60b5c35980ed0966202c3d3874311b622d438287a10f1a013c02690510c4e21bc40e8f3b0de2233a437d2d9106a3cec478480b809e014c8148e6311f10536027804d029a24cc31386b301da202c4378a350966243446b8b2300fa492c8cd84dd105e23ac8288eef25b121be40580ed0d66189c437807d2496466c26e887b1076208425988290f7a207243dc4df1049)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x54c444c40bf809e0144845874310121cfc38f88f510b24a044294081809e22a446688c511261f1c3a188090d222302011c04f004613a404080bf1152224c3e38f792aed02fe00b802309d2020405f803901ae233a05fc04f00a2235c4234081802e00e405f40238072005c05f80510046020401c80cd11520cec447831b1bcd033600b803901020144066804f01ea18d49b980e881eb230401c80170102033406bc31901e9033602780511096211c46b8864810300e400b80d7019a020442c84f310a5020600b803901ae03340408ab709e622ba040c039002e020400b803901ae0334277804f00a20b9439f877901ea230c2009087117903d6027805105ca1cfc38f804d0a950336027804d00a2233443280cd1171035e01c801704d6035c279808081af219445c804f00a2474c44640cd90fe0b9205fc04d00a2233443288b9110e2232011c0bf002e167c5c385a10046033406b812101ea24bca038dca824349dc49790a51b95035e0ad85990c4e0574343859f0b42195c32c8150819b005c2cf8023019a01346628cbb0bc60ab464840cd804616842cc859f017e114c855804d198a005c5c3813d056232442f08cc3019a120406b8488819b013407a83d5120a24ba011c5a10b32005c2cf8b87017e00e4011812102a604f415880cc827b00e4ade80f5125e16f449b40f58c824722066c4530b42167c5c386272316033432085690b0a590ca1140cd8b4248442cf80cd1f9204f4119940706a10336497918b0b4248445c38627009a4a5411b82f7002a03d4a0385bd019a233443288a72a5a19541518c351bf1054e09080230b32005c05f82ad002e00e404092110c4e01340ab815f0a36178c2ef8c59192605540a9878882bf01340ab85e3191d055e0268c8d11da329a090c0230b42166400b859f017e00e4313815b02ba42ac3438081141e04840af415182a2055c08993811f9204f20afc15102be195c6b2415f9af2178c95841218b3216842cf8a0f170e146c09086570cb6194425994cf1d6e0f4449741219bfe19647104023804602fa06bc08f1f924822011c04d002e00e404085990b3e008c5b38b6501ae119c09084f310a633644604121919a336443240d78b3e189c0268cbd0a363304630815502a6060c343918b0cae194489693851929008e00b8039010216842cc859f170e189c0ad815d02a242ac3438a0f01ae146c72b86570ca23964a67892f280e008a06bcd650cae360205fc0bf0b3e02fc00b804f009a16642d080d718a2356c8558d55141e178c6a040d7817e005c06b812105064922090c1212156013c0268c5518a617846224121809e01348558c4f009e013432e8c4681af02fc2d08599002e013c02680d7189a35645078d3f0bc2355c0278d530cba350a06bc0bf0b42005c01c80810a3611b409080d7119a22f42778fc91185048642688651f9213bc42a40d7809a014443740bf809e01449cb8d39215634d406b80bf1a6d035e01c80170c4e02049cb804f00a2146c688807d02bd02fe02780510cb634b2040c04f009a0144462892b156e216443f908a8073005c025804f00a200e495d8081017e4854927859b0b3e34e47e88ddb1a224e5c02780510b2a42ac5078d351a56146c46282a310b102fe0408039002e1aac31380bf01ae2edc028804f1a5e4e5c2ca859b02be283c6888d2b068e212c45480e9a3a621b206bc039002e020405f869f00a2013c69d80d700fa169206bc04f00a215242a6892f280e34c42ad937d1a4502fe95d863f0c4e167c5db819309925072040c03929fe48548c3818b067100e635580170c4e00e404080bf002e013c02980511a660a3406b807d21ed035e029804f00a234cc00b80bf1db6076469081e7170e349c01c8597141e035a05fc0170072013c0298051176e02fc6998b872a4a165c2ce8d2703b2283c69080d7842234f205fc01700721aac313808182b6057448940398c7e189c029804d00a231f46258039242a2edc26585970b3a579a01cc6ab0c7e0134029805118fa312c3138edb283a0794a898cb528a20e1486d8cad055a30e425389b31915005e3138053009a014404080bf0072082400b8c7d189603a490a924f270607d406b92a481d302040268053002e02fc1048eb11969005e1048039017e0204313804d002e027404d92bb08be116c19f816d024204f4876918b0b42187c3208351125e083c1bd8904802f082401c80bf0102189c074939702da005c31f94d5242a07d46314017861a4e5c129804d00a2498463c8257113a3ddc00b425780a201349cb813d1866320c2978c7b094e09aa00bce73002e032c7ba8df30811094e144880082db082401c924f067601340408051190e08249278c83007202fc1198c7881d3082401c80bf010201342cf924f01d2190419d892f280e083c0908905027a095a074c209007202fc2cf924f0c4e03a4832812121da462cabe41218412493c01c80bf0102013c0268c5118aa08cc62440e9841200e42cf924f01020c34027804d01d2139456f812118a231540b68c490d16036c1294121861a4614ae180810096060c090917b003600dc62b425786f60d42074c209249e00e405f8081009a14bc6658409002e0bcc09e938306a209ac1bd8b63187632bc65584a504ae03a4462425780a613043d7851d04ae23dc49084171d010dee135804d0466) (ReplayFast.packedGroup 6 0xe600b80390c96005c31880818c5e2262025c88311b622d201cc7e10e76232401c80810d5e08e48db83090096220c46d88b5065e2f44117905b291e057417c40818fc200e400b87df1cde1dac39d804b00a6013445089370c62021445a822f010602041888be7082201d4493905f11e10206347911b01010216027805105d1020e41a87e10dfa013c026888320a22402040c5bb275e24ba01cc85f0b621f8438e9058802f00e40a6886d1126005c425804d1d8500e601c801710bd00e601c81f1110500e601c80e9053a013402882450e421c0c818871f0ea21c6c774804f00a628d443392b9111a01ec43e902910ed00e631282a3009a014401c407d8e723dea01ccfb50c062292011c1f11f69005e01c8023002e05340278053009a01f443e886d101e28d443b848f033a248a03ec0e90072008c0a6807d11f62c8c45f880b0f3a40c203ec04f009a414483686ff11363b849e84039809e014c01c86ff0df63b84774824f0046005c415887d11f6037c408889a8073008c00b804f009a01f401c882b10fa414447d407d802e0534027804d1036033c4364039802e20d40278053049e24043d387431dd219ac01c807d1266189c027804d00a2188c82888671cca21a418295652b4221ca01cc023002e013c029804d0072248441d890920521e9c38280f4807300e4041808100462c8c48b804f00a6013481487a70e0a414451a40838102008c0a6804f00a6013404188c3010a40a43d3870520a221b2042c14d117d020e0408023121e033405f88f9019a02fc027805300a2188c814848f0f4e3ba42ff87050106568404240cd926616dc3588023009e013447d80cd09c2239c2d78c2910f9033601189330c4e415c458887d01be1bc205fc04f00a6130c3d2880709ee124402885ff1a964c5c88083110b76237444740858b6e24cc027804d031202148288872810b16dc499818911c1020e18288ae8103020c3d280808107008c00b80831055020600b88130b6e00e4417814d1036008c4998741100e02049018305045e16ec0c4812c8107013c02984c3105100e60118017029a00e440d883b105603344094039829a008c0278053009a00e449088cd033a248c24889148073008c0278053007240c437d8ee920e621f447d80df23de226a01cc023029a013c029804d10da230c83987a70e0a033a011c0230072223401c8933002e053403d880f10da28d4818819d0e061d4c82680d680730534027804d010a043c01c88bf20a2037c8da4039810a02fc03e893300721aac08780830c4e053402780532062067437f87031dc21d4c92693d1069a0d2c0f5829706224854456830520ae09bc26384c50a52345205fc03900f6043c042804f009a04843968703017d048603d93d1164500e60878085004605344668121007224aa090d0310dfe3b849e88908821f008c087814d119a021401c892b20621bfc484878d01be3c4c48a40398106008c45c8305007224ca087c07b113e02140a68893112e40c406f86ff0f1a3c4c44c4085802e204c00b8023107601ec41789330d56020c40b862700a60134412807d20ae13744108829010a12cc40e92d9072211a420e4085829a24cc2f58051125e0784102822f1b5d020e0748085009e0134041807b146a043c59140838046013c026890901061d0438180f5a0a22232041c0230105021601180851266013c02890310df63d3446d82e50622223406bd0310e0a1ee490a84e9274d021600b814d009e013406b881a8047005c0a6808501ea206c01182ef11520104460402381ea05340428669117a421c2d787790045043e82588da81eb013c028808501d240c437d8f4d211639bc380877900a6013482f88f105de41d444740e9802e20d2042c5b71266189c00b814d009e0134042881b118a1ac426d90571152035e43688db0e821c0c067d051117d02162db8933010a0c1449384db2409021604288b4817f41445914085809e0144845873b2a81020600b814d009e014440b908b103500e626d807d2409008e1d0886c802f24cc0a68053106e005c011808500721aac7848081122e215444d887d11ce16cc47d841b11a612cc44895ab125d020601180391e12005c02780530cd602fc3128081108622540678896817f19ac0278053107e21cc43b85b30f4502060118039002e3c243358081109e23842d990448103189433582db009e014c81487a10f4a3b843f992890b5e234201cc081002e00e44958859113e573451a4039802e020404280bf121e00e2067c5b323f902fe42a889b10fa02fc15c94c4807301340288039019a21944468625111100e60278053114e210c01c8866819b0c6c027805320e63d849d240bf91360c6c490408580460c1c31380cf0046005c2888081010a2c8c4958859113e188c4e382a31c5d02160428865107e2134334862503a90216029804d00a202142d8854b0e421dec82f88f710e618943bb4085809a014443d4081802e008c313884b118a02044618511117a16cc436807d0c4a043c35588cd010a421a040c893002e212c027805310da22fc81493030f4100e627e87a520e5008e0118039002e014c02680510676020405f88471172223c18d8de5194a0a8c6fb82831f0d02fe00b80390102013c0268051017e2194453831310fe504a05fc01700720204027805121161d0c40480bf113e)) (q (ReplayFast.packedGroup 6 0xa5c058857f22090706181832f06020364951850b0d5e1a8c0e092f087730c0c197830101b24a8c28585090d5e4eecb31905a8743190cac8438581c23fa20cdc19b130225cc4c342ff85fe28f21bdc31b05721d5439786c906922a8492642ff87ee0bfa1b9c30717b10d462e486430d5259b42748737164509d677986072a7502260bb827509f61c34044434789ee26ca19fc1f90401005e00b83b884c7005c13142fb802e10da140c01705010be600b8fc685ef005c68442f3802e0f0a174c01721c90b9600b86ba8563005c8b742ab802e1af2150c0170d71022600b8088853b119434f94fc851b0a7c15289bc84d714cc298826121dd095e282915684a7574c2ea40818b5e18942368080849f46942434245a6ee2d42121cd130f5108de2c4811b0b1508ce5aa8999169a3dcc55d420999320e1c79993ae83ef18942c0846f03eb0a7c7f041e789de13dc53b41e58316063490a41d58c7e3f7428385370cba51620aec1e501662d24518815d123a1aac31f8f771f260ddc0c784b112b63d145418b1f1316075458741e589622d2405983bf02ba18fca2c858b15a20a9463f8a3113a607e40f88d9283ab4f4406f839122a1063e7a98fee82bb58445a4415598fe162a089c06123d9038e58f898b01be4c6a059cb4902ba05540898a3100fe02cc0714183811e02449aa40b394ea2b440c1866f2bd227045418b450aea51dc75e81eb07f602cc1004183831e060c58785af26562cba0c1cab315a22c7c5978af50306262a0c7c91d0d5a0c140c785b92aca1384308860b25524ada0c7cb0f0b5e31fc5418b450aea54da071c11314622b445a0818f01c62c3c2d789c115062d142ba85f7159e51da071c18f07f6270454181eb01c62d120c7d5e915662c7c921898b03062c3c2d792871505060ea368a82822728c40c18ab30afe044c0f58a830c62565c32380db0fc21cec010836f163e490c4c5411382263d5a0c1c32f0e3201420b6c4af06a901461978051138218220aacb4902aa2d1a0afc36f0e722bb20aecb49146205545a389d30afe07c4a3b8a8282af0c1482d4155946201fc0ab815482b72d142568b4082af1aac259889118ee15cca9f86250c4e0a9458f891d168a2a0cad582051ffa18ec4e98ab3060a42840ab84e32ad62d04587846d26a2081415282a1174a2eb42dd8fee82af0c1482d898b0622037c3fc415580fe054e08d8ad082a354fc08c411b896603b2089ca75226103161839366803b16c40ce92528007000c0838e288007000c02180b71ade02e46fa80a118623284672801d2bba3f0c369870d09f6382c0628d05022605d4a9581510a320d1499d8e530969031607f8e28803b37d46508239048607dc7c48d9e8007005c6188ca100921b740158d9f19ca000c716801d1c3211340aa86d10e1638a407f810d1a0a33d46b795dd0186129c05190a31f86068479c8df504720d1413882aa803b38a4024802b19ca52ac0068c31021a57740a983b48007012400680031fb23862001cc3129560124004802b018a00745ed80031c4a38a408693e50fca059427293151e7606343418e73099a10ea062cce502ae577200ec049001a056c00e83b51c31007602494ab1c2600740048c3119420dc40ab8d6f014603146a3818d026e37a425b8e1f0892104c98e83f2818b005c6188ca10092002ca558e13005633940018e2502ae35bc05183710dba367c00e80c51c5203fc9f28d0508160194366811b2246382c79b800082b7118422b8e19000638920abc10d1c5105563758e2901fe0fd46824003a956384c1b88049003a30c465084191fa60f0400186d082a710fc7098ca108b6115470f8e252af20dcc8bc8fd2829b1d24a06400f801e3ab407dc5810191003e41c86130c2e03b43598e530612053407d836d06ce0aa4153818f299a0ec40079468829b3ab40768239068a34140a68d6f02ea05466188107194244348b58ce4829b0434076413d8c8618fc5a8861305b20464096c1df27f60c7a090c64300a5043e06f91591e2629348e0879281eb185c81e40d981b2182c1e4802103d618fc32186290c2e346c81e80e912d23614ac440e98c4240dc395866d13f1036606c86af0c16175489540d980f618fc35786430c1617543b38a2703f250ac68d858917461f545a689d9162a1b143b240d7845e0fec45d84e6819f115caec40cd86160cb409183d902d205ac17d911f291d02fe19786a71ea613d2042cb5500f62d32041c139026e00243b0408190a2513c8aa87cb042e17ba029d5ab16a10146197830b0d5e2f4411791bd11ba01a417e818d25e101361178549070e1e3c9a3404b81b60dba01cc54929f1008e3118670802f008c00b804b0fc215fc7348f63114d008e01c801700961f84481892f00a6013402889c1054a39a43258867108617f4011405380961f8400b80531cd2223a029c04b0fc21ccc00b803900a2014c318935328620854323405380961f8400b80530102191a029c57f002d013e1fd80d88097240404180850f3e013c0299029017e246c177873b009502fe029804f0f3e40a439d86fd00720d1402688e710e6236c82888ab01a22082042c71d00720134028808481071c7401c804d00a2020c042c54b10bd020e029804f0f3e2404814840b0e7602140f58082810b00e41a280170402246c068804a81071c9c441924d1141) (ReplayFast.packedGroup 6 0x1fac39d8755019a2aa406c8f80819b556c189939112f2286c4e740258c8618a40668043021e2c8c564864b0fc21f7c3f487270f3e1cc43d6813d14de2c9458c8811249a00940b580f5163e13ac9808f83089e124483780e50ab24d4a0b5c0cd0c7e043c314813d0c862c94513864b0fc21c9c537924d03d6080409f8b091022036c3f18b230aea16bc7eb944f03762c7a09eca23021f033402186430c521a2409e864b0fce1fa436287ad021e51ec51a8a371456281c50e950f2cbe06f4a5282310b760a5c15184e909d6065477180b30f82269a087c0cd0c5218fc321864b0fc21c9c3f1813d144e06042d7944f036a2d2c5438ab70aea4f447eb816b2066043a0dac0cd027a06042d7862910ae033492186290c961f8409e81810b5e513c0da8b2f155e40cc4c141b5819a490c314864b0fc204f40c085af289e1e2c3448f1325b2036c05981b503762924819895483771f7c39882b927fe06aa0dac6431a3240cc99141ab8fd21eb4a528195037a13a423687e70d8a1f843938f292cbe49340b58e67052e07ac6f093131361060602186290c86192c3f587550fbe1f843938a6916262c444778b0d158a4f441c288110d8e05ac06e8181161e40cca588aa48303113c275873705ed05ae100923b12a904f606680f50c7e289c32186290c961f8c0589453168a15d4087c0cd0c7e18a434480b3077e12d474c8c1681eb184c30a8fc90d32413a066c63f019a28e206cc6130c2e40f434d9048819b18fc5138b27019a18fc3218b51151656ac4ec813d065e03d2066c63f0c862d445458b39169a043c55d8999019a2c5433686890af256ac579960309521eac98289d909d22144059829703d64c4a066c63f15762a2c3218b510c161394ad589d90a7a51b456c40bf954a513c50e40938b9e2054b1d818080db026c88a40438d5e036418580bf09ca010c3058f188087036402181ab017e1394185808d0126026ca17818d02d2036c35780cd066605ac03695e925d2192c1b588e282d73bd4744818d0c161a9205fc06d225600848d7802d03b9010e05f80d9061601b4357804309ca3c642da8e850c16074c0b181bb1dbe01ac8bd80cb170a06d20b1c6af25e2445493840b5816a058a021d12b008605aa0b6c6a508ca1a8a0b5c0d900da1abc2db816d02d6363c74593bb0b9e205435187830d4d05b60db80d8808703640db80d90d5e05ac021816d01222184978860b0c1a0cc20b6c0d904d601bc03a816b008601b4340816d05790cc6350845d03010af63a3833084d70364197806d02c613941358165057a0082198c815003509ae06c806d065e058c272938302db469c01041638616058ca12416b8616015c008800700aa176c0b5404381b24eec9d5806901b20c2c357836d065e01b437181050086125401040bf81b20c2c03686af0f8a06fc198816d017e23cc28293bb09ea2f341b440bf81b20cc40b68355037e1f1403686af0a5602fc0c1826b0d4a1d64a17426b81b21f1419883550a5605b403686af037e02fc611806f00ea138c185860b04d600820b6c1bf09c61f14357808d01360ccc29088e902da025c30594ec866303643e2806d22560f641c98331065e11f45bb88f300d6403a1c9c64501b244ac1ec83d109c60c2c03686af0d461a9c4a092f70c2e475c28285891a364bfc03f83bb0766023c141839316ee10bc2188784876725043e2847d07660aba1ecc6af06663e4429043d18d5e06fc18583d10f8a11f447985050d3e027c1d9c06b0eb90dae3f0922b0f3103661ec820103d61abc03680d906d60f841d98689077e02cc33586450c4229ec68d872b12d251dc0e043e181b201b497f820103f21d1c02281fc87b301b434480d9077e0f0e059866b25d2094a1b5c6af065e40ac53d950d00da1a2406c83bf016619ac129912a81b31abc1b58309252e0f0c03695e901b229ec12943d581623da21e1c06d01b219148cc83c287a30a24add43c3840207acaf483011ed10dae03680d914f6188432587e306d628c43cc945286d7036453d807f0c961f8c2c1836b00da188454185e7135d0daea3b918324863e0204bd3bb0552025a06cd41b01b216dc84940d980da48e4197941b1ff20e2204bc507285d01b604b80d925d201b415ac20103d6188432583010fc240dc66889f880db036415a92e907860c2428585090d5e13742dc836b22a6475c9dd864b0fc21c9c1dc81eb1f6209bc03693ab17d90f0e04b80d922564ba41b5864b0fc21c9c1dc942923064f447c043b99eae3974524436ba5d227e433682538162238a121c2432775025e26f830b056a142c284809704a61abc2db915323ae4bc49d586a284a70ad4129912a812f0ad4129836b0b6e44aa02ec3f129fe05ac0b4805d01b6489404b905f14390dae15a86af0376094c1b58d8f0d3e137c03d919b0c1a168ca7f935722550dae154912a84a7137c185850b0a1201ec3578253080216d478c85d1053a0dac04f929d00d610e215ac0d90d5e0ee41e1808d1d0e0ee415a83c3225606ec04683e1061616dc9dd80690e921eca1e1c2b507c21abc9d5942f0d4e1854b1992f0856b101415a954e87731abc06c83c30d4a0ccc743820103d6584c1dc43c38d5e584c30a904f040203640f583b994f603a6074830192d239740e0c5af14d1036619786af0606036435185bb25d20ee489581c109ea))) (q (q (ReplayFast.packedGroup 6 0x1eb409d851f032a01b4186805d02e602fc349810909be01c47d941738b6e01b2038c0350212137c035804325d2192c3f087270fd21eb4274813b0a3e0654038821f021e489406d94c700d902fe01280350212137c035804325d2192c3f087270ed61fa43d684e90276147c0ca80711fa2023c05f86a3043e19d433c810f00ba0ee491290f702d707ac06d8c5a80e300d408492e90c961fa43d684e900d61f8409d851f032a1dac39385090a16137c01280710b9205ac87a86a314c619e402e416b8b92519c9d78ae12b62088446a4071806a042402192e90c961fa43d684e900d61f8409d851f032a142428584df027e01c405f92f100ae015402d93a1289221c2038c05900e2027a09dca35156e468ca2740bf806a0424974864b0fd21eb43f0876b0e4e13a403584df0a3e0654036830d0b6e01742d34071a5d2192c3f08727043e08a408795c9244a02fca2780db1492346455b88b3035501ae0218035021200942da840114ba4fe453d864b0fd21eb409d84e90a1201ac0b585a30b4e186430d860d00b2107c03893c30912457a0b5c5090a16174404f88d900ae54d2035c4010b6a1914035850122be0e2c233847b0a3a4664591908f166504ee20085b509be0094ad2904f25a6109424985d11eaa4bc433c806b0a02457c9d9847b254d042603686212bd205cc2b981090fe21fcc4718ee90f2218c453d8a6f15060dd41c4410980da010c0848ac914aa05ac424410982e615cc036830d021204ec3f08e690c9627acb148a6f11fa0e242e580db09ca04f603a8546827705cc2b9806d0b6e010c09d874f0fc639a4b148a6f150617cc1c4413b827a04ea0b9c06d2bd2010c2db8f690c9a1f843f58755027605ac09ec13d150616bc2f98a6882d72b442f99652827b1cec393830d027a2e3c2f98a30827b0c040f5923f2b1104ee3938ac914de288c2d78b8f1611042602185d102121fd404e85b72b8608a4b1b8d5121ce1a52084c5d1013a023c01a929509120424ae182290d2a07f48d380370805042634483bf0166119c01281e30cd600d40849625169615d49fa410994f6010c33580250c963b4447187e109d213ac3cc96272c3e0424393873b0d5247d42768f5705760c444d7824105c104262d889ce81cb0c3413486c329b900d60218025006a0394186913f02761ab4271886118fe19140848587296504ee0218c7f0c8a4664084c5b709c61ab403d81b9256e491c04e85d1045258da072c07b004a039408489d3008601ec53a86470d5a4b8c568410980f61a242be80b281cb19ac06cd2e9019b238c05895c880db010c3fa403580da01ec34492e9006a0efc059866b04a500d6974806d0f7e15f405895fb006a1ab403d8043004a1a2453a80b30afa191c3f08727019a036497189a521fe24f206cca5320822812066c07b0d1202cc2be80350d5a010c0128ac925c62732036c03500f601b410081eb0086188451889a7140e251c50e866b1c7901b601a806d040100d6021864518fe554c68d8a7b00f6191431086470fc600d45188fd7019a287201ac07b14f60ae4a3b80e303d619ac10080b10c910096305863f144e009403d86ad006a039408480430276036407a896913ee1fc43ba8f4d0fc239b44f38a0313ea28a49bd413b8212009403d803501ca190c314947b2b9219243358a30821f281c4f58cd313f1042631f80351471039601a80e50c7e28e2072c025006a01ec321863f0c52033651382730162191c51887e328a500d601280e5006a01ec31480cd01b257a40589234819b182c01280e5006a010c06686ad00f618a40848b2f13a229e4566866b0572043c4c180b11dcd043e79d8aaf246a39741208cd28213182c012807b0d5a033401a80e52486042433595e91e76262a084c03501ca02c499540e5806a009435686290c16039406c80f5040207ac66b8d8c81cb00d4066802500f618fc51386290c961f843c587e32b921a243dd866b161e5084059406d83d639744d69036806b04f431f864316a20334036807f1d3246641d280352c0a0e6471f8bf122220eac7238dc90aae043a01ac13d0c7e190c5a8806d00fe0e948cc8e99019a0094513860b09c216d478f80e502120014ab1802509c2190c2da8f1f08161ab428c860b068a3b7448c81c5296a2ac46bb8ce9073a069c01a8cb0821355b45ff86ad00f62d1c4ec81091dba24644cc8abb01be045c674813b1a99042656c93cf0f090396036863f019a190c5a8807f1d32466409e802509c216d478f92fb0c1658841d295a301be33a40848e1880db18fc545816b019a009403d8689077e02cc09e863f163a190c5a886ad0c52184c305817309c22104b108479095e06c423f92ad00da03920b9c2b90cd6289cb01893115b21b9c0118ef30fe63b9c2a185450eaa1cbc3a180e101ba1e944cc84af05564934271886103723cd429c89d909d23df49c88fb9293105ae012807b0d120efc059863f0c86033430592ff02d6346c2c48b510d5a01ec49a82052b5627643a3805101ea082c55d8999022e037c694813b19c105ae31f8a8a827b18fc59c410f9516103459c40cd8c7e033459340f589c62182066c0250d5a01ec31f8a270c52182c066864b0fc21f8c3938a6f14462c7c926945303d6583c0b9886104010396978809f21e208a418740cd8086288c5378ac90c52192c72e8fe90fc2) (ReplayFast.packedGroup 6 0x63428194370206591204dc627219a2c9c58e840901361a540ee80df03c5057e8e8904f2905026e33e8eb12a3e4c62049c221034e07841df867d0c1a182c339867b02e6064404d81bb02be30740da93191d62058c049419182e608e45fe860d0cf64e1c305861127760644a3481c90a9e15b40ef8f6b1772072c118824317d209ec16e822517161c5c0c690dd0ec630741d68b7e84870d3c5ed42318c4e2aea0e4c62716a2083474b8bb30ab630820c8c171068a182c3398689275651543528be9041a06340c881c88443183433d8230834f02e40f0860d0cf6069c1108231a70e0aca110c4af0cfa183433f86730cf64c6497f81c50f0e11dc867912b00420d7428191af049a16fa0d3c1a70afe0884a5941a784620e2c01a8a7f0c961fa43d687e10e4e183430586110c1e094c13484671da2148c2748eb1032a43242298259145629e49219289130627448e88243034d096601a8a7f0c961f843c582591e2509a61f781110afe2f6a12cc0db006a29fc32587eb0eaa1fa43d687e10e761c9c33e860d0c16184433f867b0c1e119c768852309d23ac427981952192134c51d9457151a05bc095928904b2108c55e89db247e008456d4231806a29fc32587e10f1608c4129803514fe192c3f0878b0e76184433f860f0d8e45dc24f8a2b167629e459780db01be260c83b81a91b064f145574253806a29fc32587df1cde1f84393861116322ca45118a6f24361a449448311155240f44e7423196463b2c59941e18c1a19ec9c381e11eee3e4ca6541e18cfa07841eb931883c7189c8668abb03ba290c5a341d38cfa19fc339860f06ce064c0c581d317ad078631381e11a36078c59390cd04620e8c3138b390c1a19ec9c3861121262a2c25c8b550cd213cc06993c713b21e6c1549469100e1a4455d42318c4e2d32110ca35006a18445ac8bdb069e2fa4543879701a640f44ea41e38afe07861ed8c1483bb189c4cc41d389a63ac20e4cb7f17162ecc7c2827d064d057e04d8091013a183433d8f5302bd06ee306867b28f106d6306860b0c22183c20290c8835751dc51d41a7834e3e4c33d867f22963ddc30693872995069e7bb862705b207e45cd942b22fe50a401a933707520c6c5e3418588161b9205ec0bd03910606306867b270d05ce3138ba082d716f4546415f9e7a168a0aac229270e200209dc4df0b7201d41fe8395087504be82184e900bd049e06d815e824b1d345ab410fa4b63a32084c5b1261503a67a4822281af3db40ca807f8632409a038c6250dbd017602e8035164e288c03889cf01ae01fc2568b252b5629ba06bc07100ba01ec01a8b27004a035c8538ac881af16044e785b1053e07e47c0944b068a035c15692cd0cba3642038ca6f00ba00d45938a23004a01c456482a501d201fc2568b2501ca3ff41888aa9281650f48ce40e980ba00d4593802500e251641df815481af2c7c3359463090a1384584407180ba00d4b088b2680bb00d459386ab0c4e288c02e8ac900e201fc2598891164a29bc15295ab1ffa273c55485b7060a08bc82b80e506224854afc905b05fa131479d80d7235e0882072c63b1ebe3c0c77840bf8b6e17aa038c035164e1aac2c08b2308de0efc02e8ac9017e2c6455480710cd62c7c07289cf05de08bc4e084812a2e2fd459240e5854619ac58f866f0be21f4c274819d0b1e25e2038ca23164601c41df80bf155200d4593805d060a2c8c2378035164e2b243558627289600942c082a512fe459c8508b0909ca25e205fcb2300fe11bc01a8b270d56512c012866d00ba2b2405f89cf0b020a944bf9167161253544bc40bf944619b40fb407183ee273a02ec63f05ae518403886b302362b9c2b9863f1646189ca25807f144604bc4bf805d1612273c744897880e319b4554405d8d66046c57385730c7e0b5ca308b230c4a01fc237812f12fe2aa458c89cf1612517ca7a403580e2017401a8043017e2c8c5648979164a15ec31682a523b502fe02180bf0c8a017403882d9248625544cb8963229208142bd8f67023225740f0893e817f00d4021805d00e23b8c5039651146d021e51a86d5132101c602e80bf2a9a02fc043804300ba00d4038807f0c62397415c864b03d61f84100872714ba0a6c072857d01c619ac3798ffa81cb017405f807100fe18c432587eb0eaa1f84393808706960c441a88f7d27a224fa05fc04300ba00d451a8ee313d6281c31891bf16de49ea043c04300ba17242a4807100fe16dc4e0831f2812087c1f8810f0afa19343f087270e761e7c6c6922503d60b141008a5d01c6021c7ea82e70622045c60284e9200a25e2043d57f129501c602e807125d20cfc4e082b480e30efc3448a5d0785016e02c805b1ffd01b615f95ec80bb0174036806f860e010c32285b701a208bc4e0806b04da16242bf94b3229646bc8d3802d03ba1f0c32f406b860e0154034806f010e049c091852480bb01b418692e90b6e042402e917d09be56940358043004a192c3f0872700e2101c05f9467024a03a40f5826d01ca01a403792f1003658cc7b88cfc824b16dc8be86a90b4a3c9c30c81ef2c6643e205fc5b722fa137c2cf8229045a1aa479183390316061401840718b6e137cad2804309aa4d9409286191eaa168c2d492f1043e043c1dc816b2449017603580350212137c27492e90c961f843f487270ed6)) (q (ReplayFast.packedGroup 6 0x38c0b1ca33131a040c5428b2122b62cc2081c0df1641038e54180978afe28c415c80e28127490c536407781da12c4518811b0192024c58f846f012e19a4597898b0f7a478c9d1829900ee13f418885bb156623744e94097965e0b5c5a4863f28c22c7c4c58af51565024e51a898915022c8cafe8b2c811319a49a6405580aa258c50391211591021e2a68015046a0afc03694f92461015601a8055010e153c31880930fc20222049c05514761c9ca2b88108113463432340878afe021c01a959700aa515a043c6310c8e1fac3aa8055054a28ec51b8349069a0c44b368ee280ab15fc31886470fd61d5466740398e4a1c9c737874d141a1a3a015c6270072164401c802b07da03f45e9403980aa00e4043809301123062049c3e900aa040c02a83db012d021e01580ff0c4e058a015c6270056021c0498163a3263052049d473010f01540158c1900722f0404983eb010d024e0158055183200e4044cbc10bc23052015c02b00aa189c044809324be02ac68d8055020700e46108bc50bc63032055c0bb0a56401a049c3ed28e5022602a860d0cf60f6c75b85a2805700ac02a80390ce6024c33e81110216022460c8bc116f630445c98539018609dc2288e8f0562129c5fb402b80aa00ac049862701560fa41eb8167182902ae0b8802b812602ec1f58f3f007219f433f867b18620124137802b020604440858089173e2d840558b92820719ec01c867f04de19f43398bd3173613e45ad810d171a02ae0b794708127189c08180930156058c02a862707b62ff40b3d25f1a35040e02a83a30206497c0b38c1916f6304460a84a70aa22cda0b3c10302c60f8c088805500722f7c5ba8bd7179e2f6c5e48bbd04ee05fc05682f282c719f43398627096a043429d41038c4e024c055c3ed0b21024e02a803918322f04043c5e3180d0156049818101fa04440b9805507d60f741f28bf701122dec6038beb1822030c0ff405586f2024c055818102225394043857302060f5c02a41038ae6024c05581f9020a00e408594e50302021c31381631a362c9c8668167020637cc0ee80df16d208545b541738126041408581910301059e055802d03fa076433d81668207024c055810b0cf619fc0fc802d03fa041433e80390e92404c0b4818129ca182c306856d07a6183c08880af235e53fcaf091d11ced02ae04981110206021c0b986ef01b6060404980390cfe189c33d8b9f182a0fac1ee83e5180e2fdc5f5942b04de099c057810b01fa0a3c5c98b7b02ea030c0ff8c111fda02ac2b191288207021c01c867f0c4e19ec2b9819b173e0154081942a833706041eb8039178217a46034055975e3054306860b0c4e2fdc2b68054830300e433f867b28de500c0498111173e021c313942a810f024c085808702e6036c0c08191808e024c07e8111007219fc3398627187e51f419141818192160c04980390c4e04445e08c150b1a51bc2b18b9f04222eba0b9c1730302024a0b9c1110125021e0498087011304440c04087810e19f433f80db02de30c40498111010e19f433f80db02d204fc0b980350b7600e40448bc11726304460380ad02f2111486981a30e0e24945a782e922e502261df83d707be43745bd8bf7172630445f584a7277e11340d240878126021c082808907d22dcc0498105006a16ec01c867f0ce6189c07e9457187e44648b94089812604440498173006a16ec01c818117822e4c6088c07015a11148698b23146a037c4168995011245ca0c0c10516e5021e0b98035012619f4064809b02223044603808721a62fac5918a35005e558c1ce94b500322dcc3b680df0335021e60390d3078e021a0b9c0930cfa19cc0888538813702ecaaa409381262f3c04d80c902e60f1c1e28bc9120e2f2a0b9c09b0c4e59ba04dc17301362f6a0b9c039177a024c2f48bce81271834305862702e60fac1eb8bdb012605cc1f58bdb00722ef4a728217173505ce313841482e3189c644416d872e29ba0b1c67d0ce63e8a081c1df04cd025e306860b0c4e159c68d40598472001202ac55516a100e60818039185600e4306860b00aa058c949800d1d3501560b680550072182c31391110b1a2ff461880591ea61164a938f771f22025c74b416d8072189c0b6858d23320de20b6c16300721834305856924be02e4024800d24b1058e01c9472820700e4313919280b3032433e867b181a0f045f783992ac652a40179444807300e402ac00700b2004402a8d0f227500e601c81030c1a19ec0ef8ec70b49040e0818163046e00e2081c163020600e433e860d0c1619fc0b680b907ba0fac2b893190b8e19fc3398367053a183430586110c1e074c5eb94e321923ac20b6c03902c619f40b683eb263105b601c83dd02da05c40b1834f020600e407e83eb07da0414055cb7b1726301c5d78be517ee2dcc16780ab04fa110c17d416d82c60d3c0c080390c1a182c30886730c1e0f741f694cb0ae205b422f846521923ac4608416382c60a14313867f0cf600147d594e882c7465c144860b0c1a00e4313858902bf0f742b84103820606047ba410386b600e404dc3ed17a500e605c8038812715b468d40398c1a19ec9c382af0126183433d93870442069c0f0860b0c2219fc33986270c1e346c61394550ada4eeca3494e91e4a077c7b581af0b52002c00c839f013600e40af80791f3a) (q (ReplayFast.packedGroup 6 0x2764ad18df325fa2c54b01811515e6488c4139135207e13c418a81cf071e0b92090c0db22b22c9a03ec07d2725014e51c8689027227640298ad9024201bc03d8fcb1c9e021458a8a8b02961d343a987270f5a204406d87d882970a8c26f812b060e3df41a48195062200c496f4121827227640298ad916720c1c513866b024219dc35685b1169a19c43f984eb0eaa1e443d294991efa04540ca816901b6590209cc935138201ac5e88b510f9a159454541218cd6289c0298ad9142a014c56c8b3903ee2c542d98a390cd60c1c51395a10eea3ba43a68f7d0242065411084e3027213a4a4c8115265205a209cd19d0c2e1a5a090ca2716721eac5a64053951628e409086af15160cbc51c86a30b92014a09bc06b2a21029e3ba87cb2b423d34236903f279a087c945867528ce2d442bc814a810716e427081b4800f12c40038e950ff6042c0038c7707ca0912004c6250f9d001e63b863f0d62001c1ee8561259e2edc927940f02ea094a003c7fb02161fec63b807b01060fac7528105017630c40038009014e04dc0b281d5036204e20eac5272266537a09cc25701da096403d863f0d622e0c72d9157127e0ab4640413780f618fc0f294430f6a4d2409b40a7827e31740f28136810709640538083079e0322053c7fb18ee095c076917f0516512c3588f4509c614dc274807b014e4e042b9806f0cd657240828c5d022a0424a2589cb0d81020e3588f4505161a14271853700f6029c282825727021fec0ea863f020a011c62e91570272020a053c2572306095c9c082590a320f3c8c18da318ca36946d38443014d095e12b825980f618fc016825903f9095e12b80b904ae050c25880ed0565095e964826b04d218fc132826f04ae12c460d425780f6141c12b426f84d609a435884b127d509ae25886b1005609ac06487fb2026042c43c426b877e30c2134c6812c7109163588f45073104e60c9807b02720cd4808404b9eae3d6c0f5804a81eb0c14122402b805603d2131c02b07910986015886084b300ac24b425380560b0a031c02b00c5091601590a0848700ac90642358056552a118c02b1ab908960158f18844300aca51421780563b7210ac02b0ba907fe015853c83ef00ac79d41e38056557a0f0c02b2ad5077601594e683a700ac74441cd80564ef20e4c02b193d06ee0159056836b00ac47f41af805609820d3c02b06b10696015868683472adc5439577169d0686186956c833701547588955150e29e452a819d1ec9064626e806e83030d1c146417580563adc7ec83830abe0bc45704003800603240ba817f80aa554a0bac035027e060456488c714aa281c56d82b902ba3fa43f087df01ba0384393873b0f161cc40ba94c1152e4b1c3ff9173229a09fc0e684e902fe06420bac15d0fbe39bc3f08adb0cd218840ba961f0ee906462dd819122ee13dc1c68262832301bc37c92d309322b120c0c13f006a060444089eb14760c6c73491bf0ffe45cc3ef87eb02f211447378755266a02a413b82f9250228aa0c0c1810fe9061622882f8830300d42db830d030253040ae87e10fd61c9c39d87551b1a0d240f5829704ce087c7ea8a4906f62af20c0c03502ba1f843ef87eb1cde05d4537837b165105d63c580d1292201bc11785b7091e1f742f98b1714d256542fc906282bb419ca5d41539676051e85d8aae825f2a1c4c891211645000e32291930005007e0159344800719140018111025d000e32281471862506c00180fd0216007a0a3c105232604be2c8800281671d2400d401f868a32fc6868cef1afe007c0a380a302ea40840d082390e1244ac367818480df01bc0598ad080df01bc58f4077894e3852037c153025e03241c8840b00de0e6416b807702a6102c09780c9090211ac708407780de1bd403b415380de01dc4f98b0e825f02cc0a9806e816728c40978b4101664874541805f016504be54180b300de04bc03b40b381660efc5a4834500de01dc0ae8b41163e11bc152858103025354587848107320e447214181855a274c0fc81f1173207da0b9c5770191058e15c831b0e5105760ae806f82c600145418b471cd21fac3aa816315a201bca588ab280df01dc541816315a22d1c0378b4906f628c20b1c1631506274c5a38043169218ac32587e10e4e4a24518416382c62acc5418a31168e010c5a4862b0c961f8439380772476586a0b1ca31168e010c5a4816313a607c4a994163968e010c5a4857f168e01dc7b18f1726c21f8406d81eb0e760dbca81944e824f16ec2de82448207049c75740e388d6032203bc0e302c601dc541409386361c943938e6f0e9a42546a5407780ee024c518810300e1024e0ae809280ef01dc0718ad30126057403b8a53140a0ae44b081030cd23b9c5644103820616c44e9410381c6024c08186b1168d056e39393b88207024c08181712a0503ae10280ea820701dc56880e302b62ad40718a33131a040c7ad872d16621e447898b2082b7024c28c80771462262c5418ab306262cbc31e817302b62d143208c7f1692347c90b8aea82e72a0c18980e51461025e06482a52b01024e5a0807715a2024c4c58a83033a28c404b872727a22c7a04bc74d0f620d2c188831b169202cc90a846f1031024e4c5809713d2024c5424097812e01dc4c58ad314662d0c15291df164105c6015848282cf0094a30407780ee) (ReplayFast.packedGroup 6 0x1868dd893e80b30c4481e94c080a70e44064405183562a32009c05900c2138c0288ad9037e014c55d801316aa2a2c1908a3906164a34401957700a2018456c806d00263802030c99914722c9c06f806100a605a2030ca391332014c55d8013164e037c030806f091e3804521406180b216b40288ad904860c24ab64059969a2ce402c806f00c22c9c0298abb147218940098b552ada3b64140406180b201bc5a6801316aa2ce42798053157628e4312805115b22a2c37084750d2208cc08a8807036e3bd43d68b27081e2c5202ccb39169a014c55d801316aa0164020899880a72a2c02989d9147255b40098b550cd24112029ca39144e2ce40288ad900262d543348a8b0572014c0308083003e049a030c06f0b6e08bc0098b550c6a2d3403085bb0b4e0fc482485410ba5018624892572202200c08a879f11962012029c01305de0372028ca3900a20d14002405180262d540a5801316aa2ce431a80b51c023be440188090e4e1d541a4829700a242240f5924d1515014600980b5068a2d5455d8ac105762ce470086351c123be414b880310121c9c39d8d1f1eae4dac4cc81eb043e08ec93989d88027018458a8013169a014451c8ad9164e11b402980811331014e03d8053157501ee028801300c22c54b018b2714722b6402c806f0cd642bc3628a27169a01ec186846d004a451c06d8085014e045457d92fc810b1a0433b928b10b901ee030807b1332014c0b24081a2ea2ce203dca3901be018458a8013169a014456c89d90ece4a14089401380c2004c4cc8a3900f601bc59380df0cd6580c96a8a8a8027014c344801315750186030807b0d5a01bc59c866b092202040dc81d3248e032401289d900a22b645139107101a0912040c06100f601bc35680511332048455d8171000901860308b4d00b2266451c8b2701be05041778b3922b22aea030c06100a601bc0288b4d14722664b258b2701be2ce4171964080c301bc0288a39157601844cc964b02922c9a030cabb00de014451c8ad900c2040c0f58f570e4a1cb4774879106ea2c9a028c08100a2266435784e506160892030c141169901460308abb0d120144042806f0d5e0482028c08100a20502040c05102ca018602889d9147204e458a8a8b1d8601840734051810224d402840818d5e1a2455d8081169a021400f806f133204860908a38810328e455d82bb0cda020402c8263024f2664b018ee7164d020651c8abb0d5e01bc040899902432c9c012875681032aec3368a2714721abc0e98b15004a02042dd950123fd039e029899881bb01644cc8a39144e2d543348b2701be06c406e81270ecd037649a8175016a2b6435a80591332071406e89d90106039c257900d06560a9c6c540e7964e58142138a3881bb2a2c5138b550cd20794aae40b581ba2d5202cca3909be24d459c80e716aa02d455d8059033219e4ab6960306fa173c2e881210279016607380b5157602145aa8059028207ea02cc0e7016a2aec0368ad902520c5c3368085167228e4513813f164e456442887f3289e036c0f587ad0e9a040c1018b1515f601620ccc5ad034208c2094ca3901ce02d455d82bb00da2b640428b39144e137c0948199032a0d2c394874d0e761e2c59382e11d963c34120838b08ce105c4ec8d511629066626f806d15b2289c51c80e7016a2aec09482bb03320d2c394874d0e764a34170830d048227620ccc0e7016a2aec59c806d010a28e456c8121033e066409f8059164d04a615d866d28ca21440da867106fe3d34397819505c2409c11d830d13b1039e03680dd15b101b6073806d169a04a40d4814116a906a654580e700da3f2c52f8aba81cf0c2c35a821500db04a418584df126a07ec55d812b1c9e01b40db80e70062006a0b2c1fb157504a60948165036e37cc51c8abb02422ce20b2c12b036e3bd2094ca39144e2c54b01816509be19b43f886711e9a1cbc10b8b550cda06dc00f8b4d0616137c49a8081228e16ec2de80db16a24bf467b81a92b8604a43ca42178cda06dc00f8b4d06161abc0128081101a409a0b2c165157505d6ab682ef2c05049e5138b55169a16dc1179603024e1b2c59c40b580a62d52009cb55164e146404280250cda0b6c513817515b2085c2d687bb0fe61e343d2801f00de004c2748220802706fc271851911e650043ac80b5002508860df830b09c655820bacb55144e0d140ba8220848b27645138b272ada336490992ee844328e43568ad909c604fc11095a303a6488c58a422195b219b488389d883f71d9c51c942b10a107967709289147107566f0806e839f1d343a5879f1cde487c25e41b58c4a1fc20bacad906262a2a0a0c9d9147255b451381411332014c55d866d1b1105064ec8a39164e1464513813f01be05d4b258139157605043c8964082eb2c9c51c80df2ada289c0ba81b18f761e34b20417593b219b455d813915b259046178f7c82d3451c55d4165926a034609584df045e0344a4782d503f63fc209cca3915161abc181956d03ee266410a8b2700de037caf940dd81ba289c1a280050272052e18d8a8a827319a47af875526b20bbc58a40dd868a2aec52c80dd068a29647af40dd8cda1d2c3aa8e6f26b62d442a481390802580c06e4139967218d434785bb27de03760118b2680b328e48ac80e101ba123426f8ad9057619b4513893100b2))))) (q (q (q (ReplayFast.packedGroup 6 0x133403740cf825601ba065c49300dd02c626f806e814f136c03740a1a93a0e1a04dc3eb0135015e02b80ce810b01745944045860e0112036c2352c8d01a618485b7045e4224ae3961b014e3b94a42406381be3c1a030c14f146901464aa8205132d01361f783af0191012e51a8ab728ea2142022c2c12489010e18286d68027404c07740038006004a01ad3d10e4e0492010c2f52421007e0548277030900161528a5a800700d40028f1b0086011402686210afe49fc3f087eb0e4e1cec3aa80030276007c010806f0096562c3ba404b800a01340258ab92b122a5c15281348097010c26f857f008a0c340268f5701ae07ac56b9653237204d427482972625008601a804d0afe49fc3ef8e6f0fc60014310813d1fae2c5c589935b1589007e18684e500ea315c03491a703fa00ec01b808526e1000e0218045003e00d4026857f24fe1f9c3628005000600840f5805100c201b40258ab900c62ada036ca351afa28da030c045000a010c552804b1439000e0018043008a00d4026857f24fe1f9c36285b7012a0c3403a80b100d24ed403081fd072a2ed2034c5b70a9a570c116815529ed018603a81d309ca006c0fe95f1034e573c0658df2808b00d40028f1b01b1001601a804d00c20014156913b1f2a3a5c0fc8043060e00840fb918506ae0d848d98372800b0134021806d0c8a16240308003000a07e409485b503ee139404a8d8706a60d7c02287b706e601a48d891d50f92175a036c1df041655d4a2340058c8a0014030c22f0b6e010c02686451a360254068927f0fce1c4c030961b00da22740f7877080db07ac14b821c80c319140268d1b24fe1fac2c485b700860c1c12782d900da21140b58a551c625014a9e4043806a010c0268061166e29e42bd80dd2b2d0186030817f009a29ec02180a1010608040f58e5d02da15ba050c061009a29ec0218645298604bc3348e7d243616ec18888dd1a360f5415a405598623ef40a64043814227ac51d804300a9028634480e7040207ac03085b7009a28dc4f591a701420cf414b89f92b8208bc9208033152a3c9a073c061009a00d40738a3713d628ec177833d13f1039e030806f128e27ac02a80351446020c51d8113146903768718982819b49347ab8428816b0a7c15289b881670a944d540a18af608147bf890280c735f4552404d80c601340944063806a4ba40318f1b009a0332034c5b5238a4aac1b94063809a191400280a10b6a01a418180350a92122c03140a1806a0134a4880d881132a1c51a80d313a901a627081dc80c70134030c03500c2299cac1404da93a00d4034830527c608bc2dd808905de018c72090e11d62013454d958280c71524a4e803500d24f8c2e6808929f60ffc17783050006013c58391a70c3a185c15f92af27e6018c9738161033502260348549060a08bc05092e9006a52748d7967d01a202cc02a8a8d011229a2059d49d0a9246bcb3e80d1045e571c05390132b81029e18282a927763fc409882fc814300840814069806a000c03480a1010605743f487ad014e1f7c73781a30a3a119c3f386c50fc21e7c2bf80b1016601bca9183f129e2445c2dd8f21157a2cec9e9899a816752742968a72814f00d400180690142020c0ae87e70d8a52747588a730afe02c429640a1806a01a418485b70042028412180a70afe07ac02885b70612090c0f580b309e62a1ca3b8a34816707ac53c94771455029e97480a701661ffc2bf86470fd21eb405a8321037a29a205ac1bd154902ce2bf93f721a1029e58b92db169d028601a8f1b014215fcac58f4081434ba403785b70a92029c05080b309ee15fc3238f210fc216ec3cf80e681671884557898328d61bda050c06f014e01a401a801f1d62051c034801f00de029c97480350b6e152424880a10afe2adc3af8646814316dc19080a0814f4ba403485b70a9218845248a6914f216bc32584910efa1d7c4aa801f150d01a601a80a700d21d1c05994c1024e4ba403785b70a920c7c2d1821f07e214bc2b585730c8e1f8439d879f2a4602d427b811d14f102d63f58755157a2b6ca588a8c816715240ef82070b9a0c7a050c06f01423ac40a9815d09220482053c069006a000c32280b503a61adc186807500b6172ca4e85b725ce06b405380dd1be63bd415980cb016502d603794c100aa292454689551c7229e2034d49d0006152403494f91ede02d45394069806a530403481278b7645cc56d857f2b1617b208ecacd1cca2aba050cfc1151901a601a81410c2a0ceca60862100d201544e28a49151a29a42d784be80d315242db85a3080a101c18f8127045200d4a4e8003077e191409f84df04621adc28c81ad2a2a39d404f80a100d2531c62082d91c0638147068c97088e04720a0c549063e077c001815f0ad104f6310958928a504ee51d8a07295a27e209ccf8101be460a094c64522560012093c251061a0802090c7e90f5a1f7c73787e10f3e01bc75884bb07e240642dd8fe5169e06f458b405b8a92016c047809904524cb2025cf630fc21cec3939361009656b2089d0670fd21eb43f0879f0f163092081c5b704ce112c13640e7a7b24a0a06ec08d0305021604288b700e607f2043c5b9060a08bc04390b0816b04ec11693f90035029e23c84e107fe4172042c22d21bd0206268806e80f72904553406d951228dc56b837b16a5) (ReplayFast.packedGroup 6 0x1ac425885350a72119c0ca8875286a05d43a782050e6a1da45929085095a129c064405d81f616bc0aa400f80060b5c001811b00ba05440708083001e01b40348173026a2cdc4cb95fd1649020e02e823680db03840f882491f0201b48ad89ae80db04e407040698006003c0fc8d9e80bb000cab4805d02a201a4036808301da515c0958119025e3664001956901c2189435981f9061243142d68054823305040a280e081db000cab4806900da020c08c812f01da054a08cc003107a05446cc92e5036503b600180e1010601a4166872d0f22017478d956900da332424f849b00a612340a082750b5a03b490c8191161903b60fc9625025e3662041c0032ad201a4036805d02a23c6c08c808301da04bc43180031e36038413a8ab728ea468c6a281912a3903b6001883d01da041c0d9408381c218940428aa912f23e047ad872f26b22c240418b2300822c6208cc0e100d201740a8814128ae04ac08c80df16460104554411980060544070814102560174a2b806903e255a40368625132224fc09784f3273a0c2410d8e230b5a0c44a2691e70a2901a6001956900ba0544070811903e201a40a09457025605fc06f899102ce24fa0bfcb231f02059e0978f15053101a6001811900d2054c001816710c62a1a0b3c00301c255a435982b910221f446ba872d00a61e4424d848d02ce51d40bf8b1082cf000c07080a704922864586406980d21ec4393878b01c2204416491f314dd01a60019569025e07ac181883d0ae60174359851d0a4606541b68367052e0cb403483a912720aa4104406980060384312866909de427c2d694a124960644ae4854900d1046600181672ad204bc08c80e1059a1cb43c887ad0302147458c84f30109060600180e10d663c4c664849f093629e4029860101a62c344e8817f8322078a0b3c00302a203844318b23150e2ccc165899082a7218c591411982a203840a08119028b0b44591411980ba0544a2b8151023204ae06e80e08233000cab4812f02a20384279851d0f621c9c926816c80db000c076810d00d901ce0a28c2c80db000c431800300ba1accade83b11cd60c24ad4836280bb000c02e81f902ce394c07081190b1601b40bf866d173a07c44d8406d8b5a522c1d0405d8006054c036805d023604ba036c0031ca6001c07683e72a5a286421584d900e5017600180e100da03b402e80df020e338a039c0030c7e0c241b2833302ce001c359818f0eb247c44df406d82ce05444ae8003030201740a9800702a219b408c817f0b5e16c44ba893f00e601b40958996830305444c1417f8006054c7298573025e000c31f80e10c4a06020a9c00302a2054c003899082a7000c070800702ce2adc59180df276e1cb43c8849b091a000c0038b3282a306dc001811906161acc1b68fbd00060c2c359836d02a20aa408c836701da041c6188049029a05bc1db82f51175054600186b306160db47c88367050e3e5434e414d98624dba070c0030236000c4318a3505ae03841cc814d257e1204708414dabbe038600189f301c2046608d800281c3000c08c944b01c2001c036818281c30534a2589a7147603ec2d88669053e038484f414d945628ec0418a35025e061410d96730531046608c814d145628dc51d817f010628d208cc003000e0b5c0b38a35029a01cc511812f0232252459b92bd13f50466001800705ae28d403985b9061204ac127811913cd04ae09784eb0c7204ac68e93c6829b288c001819905ae054c0a689a902a2267a0a9c003000e054a0a6c6230006001c16b8e530ae628d40cd84e90b620a7c0a6419b8006394c2b981670c7e1acc35085bb0b62455433689df086a27ea0c1c003000e0b5c729857302ce28d431f89a713f216c409781828333000c0cc8863146a066c51d817f89e605fa0cdc623147a26a409785b1273906663118a2f166e07cc4d141859456251c02089f8830719b40c0d1552bfe1fba0bfc12f1eb105de06793da81ab0c1c95985b7026e08bca88961b01aa0bf20bac63705720c6c0b18213286905aea03808082d313cc59b4165966e29dc3028b3482c30e041de415f800603b419d8a451ae22cca0aec2ad1b2a06046d5415581c646b20a4c625025e07d2093c1930251044e097851c8133026478740e18282054a051d0550291019631286710e5e3d5c84c81770faa1c7c45182470496038413d80a300ca0ca43a286cc81df04742da81250242186491740a18b6a04742a494f10b5216ec10f85fa812b064c093408d823a551a039c19103fd019e85881d7267100361178e33057e0b0446e95f908be0c1417e85b7012a019c0468113001a01cc2e0400d80f20034afa408d845e38cc16088dd2bf2117c18282fd0b6e0284a0f8e97023a4942033c22f1c660b0418282fd2bf20234033941f01de4aba0a9c12f1469005600a82bf1d920764ab9941e829f3e7c928414d825e17c20a5c2a30eaa1c8c0a54149829214e20a5d0d71cc1052672d81288197032c0778120828f0a84366414190c6000a09ed33b1c96122209dc579151104d60b98a88824b064408e812482630efc23840c987960322097c46f019104ae1d280c8825312dc28b4127896e144a037c4d300dd049626a806e8243135c037411d880201ba089c13100dd040e267806e81df101c03740e787fa01ba06cc4ff00dd035e281806e81a3)) (q (ReplayFast.packedGroup 6 0x15caea8c5f004d015e00281d7030a06cc0a9827f01723ef4618828880ab015405c823480ab00140eb8563000206cc0a986790cea06146f880550422366a002c221000a389c86a8099034a066c99e822121aa0264b06909d00ae06440774005800a2cdc1108b4b09e62d4a002c221041e08ac6f88081000a385c0b09110800b05cc714820f2a520004110822b1be2113400293d7040a0a7c04d802d0166009c0fe80ad045a076c6ee819526ea09e2002c1731c52083ca948001044208ac6f8806f040a0012037c153041e08841158df1010213a403782a1024a057c05e81ba82bf08840d082571c0d04960a381e709de0c6c0b240bd8d0a2a540c880b1017a5514117845904a2057a037c61509d22f5425384a109e613dc6818a3521ba01bc09280b11646468c9138990810313a411086750d0216dc2ca815301c20a8430a84f70101083e71582532c0216f411080e10b6e0884107825b02a6184c2d2425b8cf2083c0708487225e019a129c1731c5207bc13f8455267907be1ee83ba82e707bc0b98e2b0aa2154c70b93ed000105ce2b981c50cea05cc11093fb02c24f820f7c573038a19d40b98221013a09fc1068df1000217842aa8e2b02c2385a0d8c1b70a71049e12c8126834b026485641958cf20684ab981ee812306ac034897d1d0625ea00cc09113fa0652008c0190022002c1b941598356037c0d84141825e25b2046c6230c4a023203dc07b04a629aa025d625009503a60d58053034d00de1828037235e469c12d91690cbe05640d2400f828203a2002c00f0009057600789b4829f003c0ae413d801e04f205ec00f029d001e00780bc8007001c00141438286000a059c00f0165022e007808a816b003c05a407b801e01ea02cc00f00b10aa6007893a854f1b6400141098212000a062c0c50005043e08780028543003c4d9429d9122000a0cbc00f032d0a36007828c8537516400140bf8006003c05f4291801e4cda147c485000506260c4800285173c240014289801e4242143c82300050a1600792cc84ff003c7c9427da9aa000a13dc00f2b2909de0078f7684e7003cae8426f801e2802027c00f009d09b60078c5684d7003c8fd4267801e594a131c00f2c3d09660078e4a84af003c5224253801e2902128c00f2479092e4ad800284934f240014247801e5662122c00f1dc5090e9ae80028483003ca60423b801e2a6211bc00f232d08d60078f9e8467003c8bf4231801e2ab2115c00f280908a6a288002844b502c00142218ff6000a10ec00f2675085e43c8002842b003c8594209a49e000a101d1cd00050806729800283ff31dc00141fb801e43620fad043000507be00787fc83cb2edc00141dd8cce000a0ebceab000507462598002839f12c400141c59d46000a0dfc659000506f63558002836f1ac400141b58caa000a0d9c641000506c60078964835b003c52741ab801e2b220d4c00f13fd069e0078ac48347003c4b141a1801e0cea0cfc00f15a9066e00782b28333003c5044195801e282a0c7c00f15ad06162c280028307003c52b4181801e26aa0bfc00f14a905ee00782ac82eb197400141678cc2000a0aac6650005054e331800282a3003c4d0414d801e26da099c00f15b504860078adc823f196c0014117801e28fa08ac00f152d03f60078ff281e73ea44f540f1aa7e000a074c027022233aa063c00f246d01f608b807c812b01a44bc408380d22532010c00f140e0084017c31b13d500860108003004e38d432e84b301f638da010c02701fa04840a0802f01060084007811506221a2419d80cf262e2882010c00f03161a2401081150622146410d833b1c960d0416d80cf04e20a442778095263e073c6768d0b1b9e37ac4f080f3258a074407486e881070c44090821b001e2514566808322ca4512017c311024200bc10d800f0a321a2499d8e4906760b6c1888147128a06741a58d1719e61d4c06387ad1d5100be007813f0622050409085190d120cec72582db005e13bc04a8d0b1aaa086c80d402f801e1a2419d83070a3202c409990b30c3a00ba063c17b01e2031c08f4147801e2b320a0c105004d04e618380cf05f9048651a89eb000612c4061895b011a188c3348637025604844b487db24ca0dfa095c00f140d048600186b109c23d14a168534818727ac007831b140d0246007938913e10236034894280ef16d4046403f814e14d2013c003004e12cc710402f80de048422e94fc804f00bc01380910db9009e03b8001007e00bc7108fcd235e07e470883b5047238541b880ff020e30c4086802d1a02338c64e8d6d03fa030c0138fc30396051a03bd4e5005f36640958003001e388425880ff020e30c40868d011ada0e6c0a6802f2a5e08f409c94ff1d6e01dc711413997c20f3450e402fabc645ec017956329521a0c6ec886a825736640958def186209940ef813584220002095c12b18623272095c239001e388407f8107021a465c7b88d0119c635b414395af2039015602a81f882370064957822b1c6504660078305255e585a076c00f03f20ea414682ad1731038600781f907520a341568d928193014c23695571dfa4512041c00f159a49d44f34069963201a4042800f15922c8cab38a6e80db000c00783050d5618fc11785b70aba24b2034c08514462c64537800f00062b2402f84f7014e13a415c831b0c6a) (q (ReplayFast.packedGroup 6 0x1c1228d728023024c51d809300b204cc049801101da022c336866b017a0a940428b4f157a477c182822f014a266c02281390162033c10e82591bb6032c018865e802300440424075a35e024c2dc8df300ea46cc80f837301fa1d22008c0e70126016403780bd01a62d3c09989db054a375484c91df06220904ac5899b002237cc80f826c81cf024c02c80bd03d60ea45a78133054a477c4cd826d2b16542c06ec31101aa0902068c2050af2525c3888219054a04ca02cc0bd01260a6c0d9805902f60a340fc83a91b2a0344ad58b5280b3089414d80bd012602144cd93d10e4e1d3430b813300b23d7a068c57913b902f60498a8c81734d8c50f40b7946e3a0c0954091812608c41128090816b2d7413a403581be00d2059d1830509015e06f80568127024c0ff40af88ae04a2056c4f7166d008e01185bd0d1216ec544817f13d6090452493791ebe0aeca8489ae804716f433485bb151205fc4f593e3285226bc53785b12b7e255418380230e5e0adc0a540a5ab8616dc182822f014a2372055c1f9285236a2054c4ef0239029607e90b0813b128c0a3409ba1122374824822f0522186ca5740998076449a000c0f90001025e082800081270444000408f837e0002041c1b5000102060ba800080fb047c000407b8162098203cc1b30a924022037c10b0001019e23681a880c7050c11b40618346460c11c81eb03da2554419863705720c6c02f806100a2265ca1a8a511d9a170c2e281790e661cd439d874f06920a5c05490890e2a4dac4ae4061834625548c1806112ea16e40cb928f0b764ddc9f1821f28622572030c955034616bc038403d811a25d40d1866900b9007e0b1930f0fee3bdc9378179007a007a014c0031335009e013800313d628ec92e935e804f000c013805301be073c0db866b00524b549e885b10e4e1d3403084e10092024c4ed406184f63d7a024c7270e9a000c0db84e103c609047af40298006009c02980df0c46073c0db866b01f62a3453484e1054a0a9c376807d0b5a26bc0dd8a48804f037c24781b723d612747a585af14d229242d88171135d005e0f88180800b41fc81e822f234e062c9364001800203fc0024001800a07440148001002e01240308481004e038c5884061a4160012024c17b03f251d40ae8d90808f0a7c05940298002005c0148005025e009c2408473021a30c40838e95003500fe23689e2803748848bd4001802e006c0148001007e011c04a804922b62cec0a380eb166d012651a8a3b128e04acab38a2a808f162c100403f8106011c4f5400b833a018a000c0290036005c00580010b1608040b68205166e018417f84f3007e0664ab38948807f017c0ac400b841a082c047800b009100a60e88004803700140e880170052005c00d81bd012a011c06f80dd02da0514a2b81a309e64d7a00dc1b3002e059c0c2801b007e0254023c04700af0154543915b1665015601a809702fd00d68ad8035028d011e4c1915b12a900fe0c280288037005c0d98167030a006c014ca35128e025c095401b802e006c013812f0289006e0b68005002e0374139809b015602ec79f8e8f1d4a08243f68489001604f4a2b809d040e207c09a83f8802f073c002c0bd000a077400d944b002e11e4ae4857308ce01543349155005202b400d8467002e015433485bd016a2eec84f85b113ad00a600b817a80370154002803f0052006a01fc01703f205ec11e82a11b2100a60db84e909ee00fa00dc01703f205ec02a80c71b2250a49af8232802f02b402b8221002e09dc13f822b01720a447cc801b008e00a47198617057e054ca068288808f006c00b80b9017a09fc0568fbf07ba33540e28067051100a61108e072c0208ea00dc01704fe09dc1108291046e02b4115805504ba097c9358221013204a40db8287014e475a00bc0bd00ae0884023826b00de0fac1f28005036e054c30b8613002e080c10b84e10b7206249738ea701ee04040c3843304aa3cbc22e81e9273e04a4073801a802f00140db8519017a01bc1f583e507ba011c1108029014a09a4132853f2b9614d405b88d900f2381c01380bd00ae000402a807b18ce11045f08131002e1dfa03dc221044e090203cc2592bd5005e00b831d064a06b2014c1b7015e00a4956807880df011c02b8d86808f011c037406782aa184c0e28675015a0134a06940703b216a2023c081005a02f40fe81d907d6011c00292ad00ce1a0434284e124a1019e05e83eb005a011c1ee83e5000a14640fe81d903b6072c01391af011608e411081af0a7e572c29a80a500ce01ec04f812904e203bc16d83051d8a4b04068906117c2110409887811e92088c6f185e31bad03be11081a100b2381a03dc08b0442027422e846502322f840d0807b1bd9019e2dc843c808f011c05e405780ae077c03380ef0366054c255933881df082c9fd95c280cf09dc13f8f9680af077c3e681b302a619d433c94e900cd015600280550ae6077202ac0bd044238a402b8055045605ec13b82911c0e03bc46e823a81df015c05e8055044246a4115827f03de580205ec005036e07740a981b30b15015e02b80ad8366054c040c1b70009015e110805702420a946f8406f83ba001202bc0571be201bc10582930442570c146406f841a015e1108001040a2a3202ac18503ad001600281b303ae054c33a867700aa) (ReplayFast.packedGroup 6 0x846fe8063147500760378a230002023c040853f1e8a029c4b495df24c500660d08df8802b04ac2bc8015146a000c51d916d13d5005e2c58000802b00042b980810106023c2a780f313d604ac1528885289614647d38a3b01e236cc5d8827f02f60ddc0878d6312d209f41224013830a0002008d13d066e021a005c4671da9001e335807a800b02042b9810905462f0a000c005000e024c0fc91a7000216dc11780a50456570402180331c6652043294001800a001c0fc8f150002002c00381eb0022004ca19819f0016001c0f58011002650cc92687251cde495c0a34013802205fc152802300264c4494d4013800e00141888d1303f25034016811a800b002c3128011000e07ac3348017000a19c442887550e5e49347af8116800b005c000800b0022001c0f585af1b1a004c39280050c6e0ae4a198e6f034e067c08a93a50141004e0098017002a002c0e0817f1436292200bc093048100560498241000e07e400381eb0016033400280110cd2189439786710e4e1d343928e6f0126068400a868f0b7617642ee8dfb049a4eba00ac6371ebe05fa002c7251cde004488d800b000e07ac002868f0c6e292c3ad8182800b1c947378011223619a400586250e5e19c4393874d0bba0d240c740018016004400381eb01260a6c0d986290002138c0538005048203343928e6f1df2446c05640058002004c14d8617000a001a000c013036e002c008800703d6024c00a80f5053618a40d98615039e06841208000802b06dc0d781b9061a025c0b74001836e03343928e6f1df2446c2748b3700021b6c27b816a802707e4003400b800e024c0058a3500260c4400c829b0c2e07e471981d92819004e00580171469002e008800b025600bc018400b8a32004c008800b004212040e88969000e07e4a2586690126455400e85bb0149002ea2580110cd2146400989690eea1d340338ccf0015004e00880930026068400c8031002a04bc0e88e3a802b004404980130032001c6898021002a09dc79280c100f202da00ac0110126004c00c8031034200540e8801c806304ac152944b0cd23a342ec928f13d500760498044802b03ec00e8dfa8027001c8d781f90a3200440498305002604bc010813d04e639140be903c8027001c0fc83050b7246bc8d38d1301260744009809900764b040fe865f255e087407e8259031644243a48295085a37fa009c00703f20c14689801300de01d2009c013000e07e4043800703f2024c11580a48027001c8d381d1235e344c00981b3039a0f5c72a4013853a19dc0d981f9060a46bc8d38d131f5e50340e68ec9002a040a003c031007e00440098007016e04ec31b82b900720b1c7af82132a7100c601f80110026001c334944b054a03ec74681d1053a17649478030807f00fc0d9829b04de0044009800702fe067c31b8147043613cc2f287da807f004c008817f0c0a063a009c007007e004c2bc818e8027004401f81ab00260c44334809303660a6c120817f033e034c0a6803501aa068a01fc0110636001c07d81d1007e0a7409d403f80220c6c018c1b7000e00440118a8714de29e414085e50531004e0618010800f004c0958013000e00bc00840078026001c00bc29b036602dc00840138026024c12080130622001c14d8617036e024c00b826b02e233ec7198227006200fc0e7806f202608dc13481b0807f073c0c6803f01b2115c230941f1116013201fc1cf036e024c04f81290386029cb2689110a7d00c612581f502ee048c0574017800e004c0e78011015636a418d82328027001c14d86130366073c0db80930026138400b825900de028c03b4017853606cc0db80111b4200c40b881d30122018406f809719cd004e003829b0c2606cc049801704d6004c6d0812d1b8e08446fd827f04ee08aca658283063d004e0e781b70126068410e80fd04b20c140378097002606c405195eb03aa5632009c68109c6004a00bc29b0c2606cc008809300de025c9c08031002e00fc12c8fc5202e1a0405385a5024e07ec0a7807300c100fe04981a100de0a6c30986170366073c0db853f1cb606c405d8fc5032657ac10a8f2f0b5500c60bd80c71bf5005e0bd809303420bb4175830700e608fc15480b2800f005c01882b90c4a00fc0088637000e024c334804700e22a7c3ba87f10e6a200c7a685b701ba1f6c78e82d30b76027404d86bf0bf2087ca1f8114808f00c401f8017000e004413682672346017c279946a806300fc003803104da25a2018c047289628d401f8011002e18dc00380931e3a3a842dd80b104c2026c03e8030808f00fc00380930622035400c403f8022005c0bd803f008e08cc0a8829f1b29011ea2586690636441c4d3403f802e004401f85b12c4a098c846805e807f189400b8011153e01c477082332499005e00b817b2852011c6ca40178022008c1a180070cd209b40e087cf02fd002e01f8a34800f001c0088a8713222c8c51a93d10e4e1d34667819e800f0254003808d0022002c00b895500830184a1940178022023400381a3001719a406f800b028e13cc8ad81c700822bcc08b81ad009e005a005c0df001647bc53c4007803a001a022c0190063068471d401d854a04aa003c08d002219a49a88031000e0a140598233003a269a018c093002219a40d4896901723a32003c093009e00640d08dfb04ee)))) (q (q (ReplayFast.packedGroup 5 0x2e00c94a1000201bc04089af150e016c27080271e8a14e406b847c801300640038015012a037c15280010102374c66d8d670e9a05ec3939225006e013a003c005031e001c0998003033e00040c2812f0012120407483990485002600381330006067c002818f000206140d580150012006414581d3022a0e9c0a64007803200140c7806f002a05fc15c8007000202040c2800b1e8a15242da8247028e003406381f904660922006c01902fe18dc34481710056090408a81a31c720282005c01902fe19a40d5819f01a605340e980098346037c02a40078cd206ac0d3817f05720004133818501a63b9c074839901c605340d182250902090a002c019000a00240e980070002099c2b9800d000607d4125800b0265003600285b70032001c002800903a6069c2a7817f040a067c2368001002e0744186824f07d63732004c009002a001c0d581a3001a04cc0018035033d00360038015001206ac0d180df000a18ec10287f927a20c44770854f0c4a1a2454f82410022099a004c17f000f00340028015000e1464004801b12aa018400f401b8b7a18cc2a7830d03ea06e412584e309d2119c346805f10061c9c39d807f149203142d6813b287500260038003001a006c4cd40078032003400a80050a9e001c0288955057200244cd819701ca3ff4188815712b900262de93c0800f00540028007003216f43448669000215cc8b68e83001209040f081c0800f001400a8007150e2d3c0498573054a3ff400e8ab6800f00640428015000a0004041801b04fa008453482a5000e237a010c01904fa00042b9862500f619ac00e82a526a23ff4552401d826e01ac0f595c1249a0a5c72f401b802a001454680d101ca07ac06e400d803204fc034801501be001400d801d001a008431d820527a21fe4393831106261d340ab8b57156d008603480df150e0a940ce8b5723ba1d345248727059a07ac036401d800215cc09f80050a9e005433486890b7a45b47418009297e0704052822b010d006e00c80010ae6001400a8003001a19a42de916d1d060024a5f81710381003609f8015000a2a3406880e503d60c44120800d2a21001600a801b003a56ac00a800102f61894002817e803b26bc2a7801b01e205ec000814d040a0204728401b803600544ed95ab1519006e00a801b0c4a07cc4d7401b8b7a005415c8205278256ac0a64019811e000200ac0150032004c51b4019800202042b98015025628dc1528c31003a119c4f5801b000628ec18d930d134e15242db82472b82006200dc01d1d2a119c618809702560a940378a35090211cc8b3801b128d007609582a50002020400e8a35025e) (ReplayFast.packedGroup 4 0x1bc004813f002a001c31282a500ba003c0fc817b00160ea44ed8d5f0b620194883400b800e0a9400a8625004e008c02f8071251e13a42d685bb03ea002c80c80a90095008e0008573135e008ca5c4027800e00541e6926f14d1003e00380db002a37cc58b8a69044a006402f84ef16210036010801f001200540038625054a0174376800f004e003458b4027801a089400c8b11025e3bfa007c9db1392003c4d882df1ef500860018021002e001c05f85c9045202240f284e90622044c8b28f5e8043005c0008081000e02fc152817b1785007e0048015000e18940008573010a19a400f8b2300ba0524584800d139d007e334800909c6007c2d8801b139d007e000808109c6001c00a82a50ae618941474019803201ea00ec0190539006e00c82608023006446f400f803207da006c01903a5002e00c81c8801302540048007002a002c006800f00a616bc213400f94d209ec0ad93d0801b037c0018481001e00340978b10801b0324a3f400b812a0e644ba8053007a266c0148093090205041214009802e001c15280090016001c00a8955008202fc4cd400b800205ec0fc91830491002600a8007012a005c06f806f016a5284004819d000e005406f80b50b620004040800b27a21c9c3a68f5f063600344ea800301c100369e8804900ad)) (q (ReplayFast.packedGroup 2 0x2d4c0018b4b00022a2404082a523be265c007866b178602c400d817a801f001c54480031696005400082a523be265c2b98025289600440848b1304fa275a006c0090cd22d2c544805f063613a47af82030eaa4d64589400b802a00140b4805e80130024010800b0cd219ac00c80ec801700340108017003e) (q (ReplayFast.packedGroup 1 0x14000944b002a000c0068b52800700040018b4a800300240008185000a003c005800903a2001400e8a888017001c00480130015003e0038015010a) (ReplayFast.packedGroup 0 0x380090026)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31681 : (runProg 6 (evenMask 217) (s31681,get4 s31681 0) p31681).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1_H2_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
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
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z141 := (m.sepC 3 (by decide))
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
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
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
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z307 := (m.upC 6 0 [4, 2] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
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
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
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
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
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
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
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
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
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
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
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
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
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
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1024 := (m.upC 20 0 [21, 22, 16] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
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
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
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
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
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
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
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
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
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
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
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
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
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
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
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
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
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
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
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
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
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
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2530 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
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
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2685 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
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
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2879 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2881 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2882 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2890 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2894 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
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
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3102 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3103 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3104 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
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
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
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
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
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
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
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
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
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
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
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
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4075 := (m.poolC true [13, 35] [4] 0 0 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4093 := (m.poolC true [13, 47] [2] 0 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4097 := (m.poolC true [13, 49] [2] 0 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4219 := (m.poolC true [21, 42] [4] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4229 := (m.poolC true [21, 49] [2] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4268 := (m.poolC true [25, 35] [4] 0 1 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4289 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4327 := (m.poolC true [26, 37] [4] 0 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4335 := (m.poolC true [26, 42] [4] 0 0 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4397 := (m.poolC true [28, 49] [2] 0 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4423 := (m.poolC true [31, 35] [4] 0 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4445 := (m.poolC true [31, 49] [2] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4471 := (m.poolC true [35, 37] [4] 0 0 (by decide))
  have Z4475 := (m.poolC true [35, 41] [4] 0 0 (by decide))
  have Z4483 := (m.poolC true [35, 44] [4] 0 0 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4487 := (m.poolC true [35, 47] [4] 0 0 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4491 := (m.poolC true [35, 49] [4] 0 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4519 := (m.poolC true [37, 42] [4] 0 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4529 := (m.poolC true [37, 49] [2] 0 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4591 := (m.poolC true [42, 44] [4] 0 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4599 := (m.poolC true [42, 49] [4] 0 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [4] 0 1 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4649 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [4] 0 1 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4685 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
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
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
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
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5915 := (m.poolC false [27] [57, 60] 1 0 (by decide))
  have Z5947 := (m.poolC false [51] [57, 60] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 36] [60] 0 0 (by decide))
  have Z6081 := (m.poolC false [5, 39] [57] 0 0 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6089 := (m.poolC false [5, 46] [57] 0 0 (by decide))
  have Z6097 := (m.poolC false [5, 54] [57] 0 0 (by decide))
  have Z6099 := (m.poolC false [5, 54] [60] 0 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 27] [60] 0 0 (by decide))
  have Z6149 := (m.poolC false [9, 39] [57] 0 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6195 := (m.poolC false [10, 27] [60] 0 0 (by decide))
  have Z6213 := (m.poolC false [10, 39] [57] 0 0 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6219 := (m.poolC false [10, 43] [60] 0 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6245 := (m.poolC false [12, 20] [57] 0 0 (by decide))
  have Z6247 := (m.poolC false [12, 20] [60] 0 0 (by decide))
  have Z6255 := (m.poolC false [12, 27] [60] 0 0 (by decide))
  have Z6271 := (m.poolC false [12, 36] [60] 0 0 (by decide))
  have Z6273 := (m.poolC false [12, 39] [57] 0 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [57] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6311 := (m.poolC false [15, 27] [60] 0 0 (by decide))
  have Z6329 := (m.poolC false [15, 39] [57] 0 0 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6337 := (m.poolC false [15, 46] [57] 0 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6359 := (m.poolC false [17, 23] [60] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6363 := (m.poolC false [17, 27] [60] 0 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6395 := (m.poolC false [17, 51] [60] 0 0 (by decide))
  have Z6407 := (m.poolC false [18, 23] [60] 0 0 (by decide))
  have Z6409 := (m.poolC false [18, 27] [57] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6411 := (m.poolC false [18, 27] [60] 0 0 (by decide))
  have Z6431 := (m.poolC false [18, 39] [60] 0 0 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6435 := (m.poolC false [18, 43] [60] 0 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6443 := (m.poolC false [18, 51] [60] 0 0 (by decide))
  have Z6471 := (m.poolC false [20, 36] [60] 0 0 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6493 := (m.poolC false [23, 27] [57] 0 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6495 := (m.poolC false [23, 27] [60] 0 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6519 := (m.poolC false [23, 43] [60] 0 0 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6543 := (m.poolC false [27, 34] [60] 0 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6551 := (m.poolC false [27, 39] [60] 0 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6555 := (m.poolC false [27, 43] [60] 0 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6559 := (m.poolC false [27, 46] [60] 0 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6563 := (m.poolC false [27, 51] [60] 0 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6567 := (m.poolC false [27, 54] [60] 0 0 (by decide))
  have Z6581 := (m.poolC false [30, 39] [57] 0 0 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6587 := (m.poolC false [30, 43] [60] 0 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6615 := (m.poolC false [33, 43] [60] 0 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6623 := (m.poolC false [33, 51] [60] 0 0 (by decide))
  have Z6633 := (m.poolC false [34, 39] [57] 0 0 (by decide))
  have Z6635 := (m.poolC false [34, 39] [60] 0 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6639 := (m.poolC false [34, 43] [60] 0 0 (by decide))
  have Z6641 := (m.poolC false [34, 46] [57] 0 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6647 := (m.poolC false [34, 51] [60] 0 0 (by decide))
  have Z6653 := (m.poolC false [36, 39] [57] 0 0 (by decide))
  have Z6661 := (m.poolC false [36, 46] [57] 0 0 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6675 := (m.poolC false [39, 43] [60] 0 0 (by decide))
  have Z6677 := (m.poolC false [39, 46] [57] 0 0 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6685 := (m.poolC false [39, 54] [57] 0 0 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6691 := (m.poolC false [43, 46] [60] 0 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6695 := (m.poolC false [43, 51] [60] 0 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6699 := (m.poolC false [43, 54] [60] 0 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6705 := (m.poolC false [46, 54] [57] 0 0 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 20, 46] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 20, 43] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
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
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 30, 46] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [20, 39, 46] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h20 h28 h30 h44 h46 h50 h56 h64 h68 h76 h84 h90 h91 h106 h107 h114 h117 h120
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := posOk (f:=f) (i:=68) ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mpr h68)
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := (R u68 Z141 68)
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u53 := (R u117 Z2719 117)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u67 := (R u71 (R u68 (R u65 Z115 65) 68) 71)
  have u125 := (R u126 (R u121 (R u117 Z3155 117) 121) 126)
  have good : Claims4 f s31681 := ⟨⟨⟨⟨⟨⟨(R u1 Z11 1),Z3881,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z917,(R (R Z5342 u90 90) u106 106),Z917,Z917⟩,⟨(R u117 Z1905 117),Z6653,(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u57 Z2943 57),(R Z7729 u44 44),(R u57 Z2943 57),(R u57 Z2943 57)⟩⟩,⟨⟨(R u7 Z302 7),(R (R (R Z4289 u50 50) u90 90) u114 114),(R u7 Z302 7),(R u7 Z302 7)⟩,⟨(R u7 Z1149 7),(R Z5481 u91 91),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R Z2077 u120 120),(R Z6978 u44 44),(R Z2077 u120 120),(R Z2077 u120 120)⟩,(R u126 Z3207 126)⟩,⟨⟨(R u76 (R u68 Z583 68) 76),(R (R (R Z4567 u50 50) u106 106) u114 114),(R u76 (R u68 Z583 68) 76),(R u76 (R u68 Z583 68) 76)⟩,⟨(R Z1499 u125 125),(R (R Z5693 u50 50) u114 114),(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨Z2430,(R Z7252 u28 28),Z2430,Z2430⟩,Z3455⟩,⟨⟨(R u7 Z725 7),(R Z5022 u107 107),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u65 Z1698 65),Z6245,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u56 (R u20 Z2685 20) 56),(R Z7485 u44 44),(R u56 (R u20 Z2685 20) 56),(R u56 (R u20 Z2685 20) 56)⟩,Z3690⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4079,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1024,(R (R (R Z5373 u90 90) u106 106) u107 107),Z1024,Z1024⟩,⟨Z1951,Z6710,Z1951,Z1951⟩,⟨(R u62 (R u57 Z2966 57) 62),(R (R Z7759 u28 28) u44 44),(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨Z334,(R (R (R Z4347 u50 50) u91 91) u114 114),Z334,Z334⟩,⟨Z1196,Z5525,Z1196,Z1196⟩,⟨Z2200,(R Z6999 u28 28),Z2200,Z2200⟩,(R Z3258 u125 125)⟩,⟨⟨Z626,Z4647,Z626,Z626⟩,⟨Z1566,(R Z5766 u106 106),Z1566,Z1566⟩,⟨(R (R Z2478 u46 46) u64 64),Z7314,(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩,Z3533⟩,⟨⟨(R Z779 u12 12),(R Z5195 u90 90),(R Z779 u12 12),(R Z779 u12 12)⟩,⟨(R (R Z1764 u106 106) u114 114),Z6394,(R (R Z1764 u106 106) u114 114),(R (R Z1764 u106 106) u114 114)⟩,⟨(R u117 Z2764 117),Z7537,(R u117 Z2764 117),(R u117 Z2764 117)⟩,Z3737⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4192 u90 90),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1083,(R Z5420 u91 91),Z1083,Z1083⟩,⟨(R u7 Z1981 7),Z6919,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u121 Z3046 121),(R Z7808 u44 44),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u71 Z370 71),(R Z4435 u107 107),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u121 Z1280 121),Z5586,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R Z2320 u46 46),(R Z7033 u44 44),(R Z2320 u46 46),(R Z2320 u46 46)⟩,Z3328⟩,⟨⟨Z653,(R Z4940 u90 90),Z653,Z653⟩,⟨(R Z1604 u91 91),(R (R Z5817 u50 50) u114 114),(R Z1604 u91 91),(R Z1604 u91 91)⟩,⟨Z2507,Z7350,Z2507,Z2507⟩,Z3595⟩,⟨⟨(R u76 Z801 76),Z5251,(R u76 Z801 76),(R u76 Z801 76)⟩,⟨Z1819,(R Z6518 u44 44),Z1819,Z1819⟩,⟨(R u56 Z2834 56),(R Z7594 u28 28),(R u56 Z2834 56),(R u56 Z2834 56)⟩,Z3820⟩⟩,⟨⟨⟨Z267,(R (R Z4232 u50 50) u114 114),Z267,Z267⟩,⟨Z1119,(R Z5446 u91 91),Z1119,Z1119⟩,⟨(R u71 Z2021 71),Z6945,(R u71 Z2021 71),(R u71 Z2021 71)⟩,Z3119⟩,⟨⟨Z460,(R Z4515 u106 106),Z460,Z460⟩,⟨(R Z1469 u30 30),Z5655,(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨(R u126 Z2388 126),Z7105,(R u126 Z2388 126),(R u126 Z2388 126)⟩,Z3390⟩,⟨⟨Z693,Z4983,Z693,Z693⟩,⟨Z1652,(R Z6086 u44 44),Z1652,Z1652⟩,⟨Z2645,(R Z7413 u28 28),Z2645,Z2645⟩,Z3644⟩,⟨⟨(R u65 Z851 65),(R (R Z5314 u90 90) u91 91),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1858,(R Z6567 u28 28),Z1858,Z1858⟩,⟨(R u56 Z2885 56),(R Z7650 u28 28),(R u56 Z2885 56),(R u56 Z2885 56)⟩,Z3859⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3886,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R (R Z966 u67 67) u84 84),(R Z5347 u90 90),(R (R Z966 u67 67) u84 84),(R (R Z966 u67 67) u84 84)⟩,⟨Z1919,(R Z6675 u44 44),Z1919,Z1919⟩,⟨(R u57 Z2948 57),(R Z7738 u28 28),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u7 Z317 7),(R Z4307 u90 90),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u71 Z1165 71),(R (R (R Z5494 u50 50) u91 91) u114 114),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R Z2081 u120 120),(R Z6982 u28 28),(R Z2081 u120 120),(R Z2081 u120 120)⟩,Z3211⟩,⟨⟨(R u76 Z588 76),(R Z4587 u106 106),(R u76 Z588 76),(R u76 Z588 76)⟩,⟨(R u126 Z1541 126),(R (R (R Z5711 u50 50) u106 106) u114 114),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨Z2441,(R Z7261 u44 44),Z2441,Z2441⟩,Z3470⟩,⟨⟨(R u71 Z742 71),Z5029,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u65 Z1704 65),Z6273,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R (R (R Z2714 u84 84) u114 114) u120 120),Z7501,(R (R (R Z2714 u84 84) u114 114) u120 120),(R (R (R Z2714 u84 84) u114 114) u120 120)⟩,Z3707⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),(R Z4087 u107 107),(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u117 Z1053 117),(R (R Z5382 u90 90) u107 107),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨Z1960,Z6892,Z1960,Z1960⟩,⟨Z3018,(R (R Z7764 u28 28) u44 44),Z3018,Z3018⟩⟩,⟨⟨(R u7 Z342 7),Z4371,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1222,(R (R (R Z5545 u50 50) u106 106) u114 114),Z1222,Z1222⟩,⟨(R Z2210 u44 44),Z7006,(R Z2210 u44 44),(R Z2210 u44 44)⟩,(R Z3263 u125 125)⟩,⟨⟨Z632,Z4667,Z632,Z632⟩,⟨Z1579,(R (R (R Z5778 u50 50) u106 106) u114 114),Z1579,Z1579⟩,⟨Z2484,Z7330,Z2484,Z2484⟩,Z3566⟩,⟨⟨(R u76 Z785 76),(R Z5203 u90 90),(R u76 Z785 76),(R u76 Z785 76)⟩,⟨Z1787,(R Z6410 u28 28),Z1787,Z1787⟩,⟨(R (R u117 Z2770 117) u125 125),(R Z7562 u44 44),(R (R u117 Z2770 117) u125 125),(R (R u117 Z2770 117) u125 125)⟩,Z3750⟩⟩,⟨⟨⟨(R (R u68 (R Z190 u67 67) 68) u84 84),Z4200,(R (R u68 (R Z190 u67 67) 68) u84 84),(R (R u68 (R Z190 u67 67) 68) u84 84)⟩,⟨(R Z1100 u30 30),(R (R (R Z5425 u50 50) u91 91) u114 114),(R Z1100 u30 30),(R Z1100 u30 30)⟩,⟨(R u7 Z1990 7),Z6923,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R (R Z3093 u28 28) u64 64),Z7822,(R (R Z3093 u28 28) u64 64),(R (R Z3093 u28 28) u64 64)⟩⟩,⟨⟨(R u65 Z415 65),(R (R Z4447 u50 50) u114 114),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R (R Z1311 u28 28) u30 30),(R (R (R Z5611 u50 50) u106 106) u114 114),(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨Z2332,Z7037,Z2332,Z2332⟩,Z3339⟩,⟨⟨(R (R Z675 u30 30) u46 46),(R Z4947 u90 90),(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R Z5827 u50 50) u114 114),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R u121 (R u117 Z2544 117) 121),Z7365,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,Z3613⟩,⟨⟨Z808,(R (R Z5262 u50 50) u114 114),Z808,Z808⟩,⟨(R Z1839 u44 44),(R Z6538 u28 28),(R Z1839 u44 44),(R Z1839 u44 44)⟩,⟨(R u117 Z2862 117),Z7610,(R u117 Z2862 117),(R u117 Z2862 117)⟩,Z3826⟩⟩,⟨⟨⟨Z287,(R Z4259 u90 90),Z287,Z287⟩,⟨Z1125,(R (R (R Z5458 u50 50) u91 91) u114 114),Z1125,Z1125⟩,⟨Z2041,Z6959,Z2041,Z2041⟩,(R u62 (R u57 Z3125 57) 62)⟩,⟨⟨(R u76 Z477 76),Z4524,(R u76 Z477 76),(R u76 Z477 76)⟩,⟨Z1473,Z5661,Z1473,Z1473⟩,⟨Z2401,Z7156,Z2401,Z2401⟩,Z3424⟩,⟨⟨Z701,(R Z4993 u107 107),Z701,Z701⟩,⟨Z1656,Z6118,Z1656,Z1656⟩,⟨Z2661,Z7442,Z2661,Z2661⟩,Z3654⟩,⟨⟨Z859,(R (R Z5319 u90 90) u91 91),Z859,Z859⟩,⟨(R u68 Z1862 68),Z6594,(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u56 Z2897 56),Z7673,(R u56 Z2897 56),(R u56 Z2897 56)⟩,Z3863⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z4060 u90 90),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u20 Z971 20),(R (R Z5354 u90 90) u107 107),(R u20 Z971 20),(R u20 Z971 20)⟩,⟨Z1928,(R Z6690 u44 44),Z1928,Z1928⟩,⟨(R u121 Z2953 121),(R Z7743 u28 28),(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u71 Z322 71),(R Z4316 u91 91),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u71 Z1172 71),(R Z5508 u91 91),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u57 Z2095 57),Z6989,(R u57 Z2095 57),(R u57 Z2095 57)⟩,(R Z3234 u64 64)⟩,⟨⟨(R u76 (R u68 Z592 68) 76),(R (R (R Z4600 u50 50) u107 107) u114 114),(R u76 (R u68 Z592 68) 76),(R u76 (R u68 Z592 68) 76)⟩,⟨Z1553,(R (R Z5732 u50 50) u114 114),Z1553,Z1553⟩,⟨(R Z2450 u107 107),Z7295,(R Z2450 u107 107),(R Z2450 u107 107)⟩,Z3509⟩,⟨⟨(R u71 Z749 71),(R (R Z5036 u50 50) u114 114),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1723,Z6329,Z1723,Z1723⟩,⟨(R (R (R Z2718 u84 84) u114 114) u120 120),(R Z7512 u28 28),(R (R (R Z2718 u84 84) u114 114) u120 120),(R (R (R Z2718 u84 84) u114 114) u120 120)⟩,Z3713⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4096,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u117 Z1062 117),(R (R (R Z5391 u50 50) u90 90) u114 114),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z1969,Z6902,Z1969,Z1969⟩,⟨(R u57 Z3022 57),(R Z7768 u28 28),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u71 Z362 71),Z4391,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R Z1232 u120 120),(R Z5558 u107 107),(R Z1232 u120 120),(R Z1232 u120 120)⟩,⟨(R u76 Z2287 76),Z7020,(R u76 Z2287 76),(R u76 Z2287 76)⟩,(R u126 Z3302 126)⟩,⟨⟨Z641,(R (R Z4685 u50 50) u114 114),Z641,Z641⟩,⟨Z1588,(R Z5794 u107 107),Z1588,Z1588⟩,⟨Z2491,Z7336,Z2491,Z2491⟩,Z3572⟩,⟨⟨(R u76 Z791 76),(R (R Z5229 u50 50) u114 114),(R u76 Z791 76),(R u76 Z791 76)⟩,⟨Z1794,(R Z6435 u44 44),Z1794,Z1794⟩,⟨(R u62 (R u56 Z2787 56) 62),(R Z7578 u28 28),(R u62 (R u56 Z2787 56) 62),(R u62 (R u56 Z2787 56) 62)⟩,Z3759⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4216 u106 106),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1107,(R (R Z5434 u91 91) u107 107),Z1107,Z1107⟩,⟨(R u7 Z1997 7),Z6929,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z3103,Z7830,Z3103,Z3103⟩⟩,⟨⟨(R u65 Z424 65),(R Z4475 u106 106),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R Z1363 u28 28),(R (R Z5626 u50 50) u114 114),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R Z2342 u125 125),Z7059,(R Z2342 u125 125),(R Z2342 u125 125)⟩,Z3375⟩,⟨⟨Z680,(R Z4958 u91 91),Z680,Z680⟩,⟨Z1638,(R (R Z5855 u50 50) u114 114),Z1638,Z1638⟩,⟨Z2619,Z7387,Z2619,Z2619⟩,Z3617⟩,⟨⟨(R u1 Z823 1),(R (R (R Z5279 u50 50) u107 107) u114 114),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1847,(R Z6551 u28 28),Z1847,Z1847⟩,⟨(R u117 Z2866 117),Z7626,(R u117 Z2866 117),(R u117 Z2866 117)⟩,Z3830⟩⟩,⟨⟨⟨Z291,(R Z4268 u90 90),Z291,Z291⟩,⟨Z1129,(R (R Z5468 u91 91) u106 106),Z1129,Z1129⟩,⟨Z2052,Z6968,Z2052,Z2052⟩,(R (R u62 (R (R Z3194 u30 30) u46 46) 62) u64 64)⟩,⟨⟨(R Z515 u12 12),(R (R Z4531 u50 50) u114 114),(R Z515 u12 12),(R Z515 u12 12)⟩,⟨Z1484,(R (R (R Z5674 u50 50) u107 107) u114 114),Z1484,Z1484⟩,⟨Z2406,Z7173,Z2406,Z2406⟩,Z3430⟩,⟨⟨Z705,Z5000,Z705,Z705⟩,⟨(R u1 Z1663 1),Z6149,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2665,(R Z7457 u44 44),Z2665,Z2665⟩,Z3670⟩,⟨⟨(R u20 Z875 20),(R Z5327 u90 90),(R u20 Z875 20),(R u20 Z875 20)⟩,⟨Z1871,Z6623,Z1871,Z1871⟩,⟨(R (R u56 Z2904 56) u64 64),(R (R Z7693 u28 28) u44 44),(R (R u56 Z2904 56) u64 64),(R (R u56 Z2904 56) u64 64)⟩,Z3873⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z4068,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R (R u20 Z992 20) u28 28),(R Z5358 u90 90),(R (R u20 Z992 20) u28 28),(R (R u20 Z992 20) u28 28)⟩,⟨Z1937,(R Z6698 u44 44),Z1937,Z1937⟩,⟨(R u121 Z2961 121),(R Z7752 u28 28),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u71 Z330 71),(R (R Z4335 u91 91) u107 107),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1184,Z5516,Z1184,Z1184⟩,⟨(R (R Z2157 u44 44) u46 46),(R Z6993 u28 28),(R (R Z2157 u44 44) u46 46),(R (R Z2157 u44 44) u46 46)⟩,Z3254⟩,⟨⟨Z615,Z4624,Z615,Z615⟩,⟨Z1557,(R (R (R (R Z5755 u50 50) u106 106) u107 107) u114 114),Z1557,Z1557⟩,⟨Z2454,(R Z7303 u44 44),Z2454,Z2454⟩,Z3522⟩,⟨⟨Z768,(R (R Z5045 u50 50) u114 114),Z768,Z768⟩,⟨(R (R Z1759 u106 106) u114 114),Z6359,(R (R Z1759 u106 106) u114 114),(R (R Z1759 u106 106) u114 114)⟩,⟨(R u117 Z2755 117),(R Z7526 u28 28),(R u117 Z2755 117),(R u117 Z2755 117)⟩,Z3719⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4116,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1076,(R (R (R Z5406 u50 50) u90 90) u114 114),Z1076,Z1076⟩,⟨Z1974,Z6911,Z1974,Z1974⟩,⟨(R u57 Z3032 57),(R Z7791 u44 44),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u71 (R u68 Z366 68) 71),Z4419,(R u71 (R u68 Z366 68) 71),(R u71 (R u68 Z366 68) 71)⟩,⟨(R u57 Z1239 57),(R (R Z5572 u50 50) u114 114),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2310,Z7026,Z2310,Z2310⟩,Z3317⟩,⟨⟨Z649,(R (R Z4692 u50 50) u114 114),Z649,Z649⟩,⟨(R Z1600 u91 91),(R (R (R Z5805 u50 50) u107 107) u114 114),(R Z1600 u91 91),(R Z1600 u91 91)⟩,⟨Z2503,Z7340,Z2503,Z2503⟩,Z3589⟩,⟨⟨(R u76 Z797 76),Z5242,(R u76 Z797 76),(R u76 Z797 76)⟩,⟨(R (R Z1815 u67 67) u107 107),Z6486,(R (R Z1815 u67 67) u107 107),(R (R Z1815 u67 67) u107 107)⟩,⟨(R u126 Z2818 126),(R Z7590 u28 28),(R u126 Z2818 126),(R u126 Z2818 126)⟩,Z3764⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),Z4227,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1114,(R Z5441 u91 91),Z1114,Z1114⟩,⟨(R u71 Z2013 71),Z6935,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨Z3115,Z7848,Z3115,Z3115⟩⟩,⟨⟨Z436,Z4488,Z436,Z436⟩,⟨(R (R (R Z1442 u84 84) u90 90) u91 91),(R (R Z5641 u50 50) u114 114),(R (R (R Z1442 u84 84) u90 90) u91 91),(R (R (R Z1442 u84 84) u90 90) u91 91)⟩,⟨(R Z2347 u125 125),Z7073,(R Z2347 u125 125),(R Z2347 u125 125)⟩,Z3384⟩,⟨⟨Z685,(R Z4965 u91 91),Z685,Z685⟩,⟨Z1646,Z5947,Z1646,Z1646⟩,⟨Z2629,Z7391,Z2629,Z2629⟩,Z3632⟩,⟨⟨(R u65 Z843 65),(R (R Z5301 u50 50) u114 114),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1852,(R Z6559 u28 28),Z1852,Z1852⟩,⟨(R u56 Z2879 56),(R Z7639 u44 44),(R u56 Z2879 56),(R u56 Z2879 56)⟩,Z3837⟩⟩,⟨⟨⟨Z295,(R (R Z4276 u90 90) u106 106),Z295,Z295⟩,⟨(R u7 Z1141 7),(R (R (R (R Z5475 u50 50) u91 91) u107 107) u114 114),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2067,Z6973,Z2067,Z2067⟩,(R u126 Z3203 126)⟩,⟨⟨(R u76 Z578 76),(R (R Z4555 u106 106) u107 107),(R u76 Z578 76),(R u76 Z578 76)⟩,⟨(R Z1495 u125 125),Z5682,(R Z1495 u125 125),(R Z1495 u125 125)⟩,⟨Z2415,(R Z7217 u28 28),Z2415,Z2415⟩,Z3446⟩,⟨⟨(R u7 Z714 7),(R (R (R Z5015 u50 50) u106 106) u114 114),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u65 Z1689 65),Z6213,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u56 (R u20 Z2673 20) 56),(R Z7479 u44 44),(R u56 (R u20 Z2673 20) 56),(R u56 (R u20 Z2673 20) 56)⟩,Z3675⟩,⟨⟨(R (R (R Z912 u84 84) u90 90) u114 114),(R (R (R Z5334 u50 50) u90 90) u114 114),(R (R (R Z912 u84 84) u90 90) u114 114),(R (R (R Z912 u84 84) u90 90) u114 114)⟩,⟨Z1899,(R Z6639 u44 44),Z1899,Z1899⟩,⟨(R u57 Z2939 57),(R Z7701 u44 44),(R u57 Z2939 57),(R u57 Z2939 57)⟩,Z3877⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3882,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u20 Z922 20),(R (R Z5343 u90 90) u107 107),(R u20 Z922 20),(R u20 Z922 20)⟩,⟨(R u117 Z1909 117),Z6661,(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u57 Z2944 57),(R Z7733 u28 28),(R u57 Z2944 57),(R u57 Z2944 57)⟩⟩,⟨⟨(R u7 Z307 7),(R (R (R Z4291 u50 50) u90 90) u114 114),(R u7 Z307 7),(R u7 Z307 7)⟩,⟨(R u71 Z1158 71),(R (R (R Z5482 u50 50) u91 91) u114 114),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2078,Z6979,Z2078,Z2078⟩,(R u126 Z3208 126)⟩,⟨⟨(R u76 Z585 76),(R (R (R Z4568 u50 50) u106 106) u114 114),(R u76 Z585 76),(R u76 Z585 76)⟩,⟨(R u126 Z1530 126),(R (R Z5696 u50 50) u114 114),(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨Z2431,(R (R Z7253 u28 28) u44 44),Z2431,Z2431⟩,Z3456⟩,⟨⟨(R u71 Z733 71),(R (R (R Z5023 u50 50) u107 107) u114 114),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u65 Z1700 65),Z6247,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u20 Z2686 20),Z7488,(R u20 Z2686 20),(R u20 Z2686 20)⟩,Z3691⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4080,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1044,(R (R (R (R Z5376 u50 50) u90 90) u106 106) u114 114),Z1044,Z1044⟩,⟨Z1954,Z6884,Z1954,Z1954⟩,⟨(R u62 (R u57 Z2971 57) 62),(R Z7760 u28 28),(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨(R u7 Z336 7),(R (R (R Z4348 u50 50) u91 91) u114 114),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u56 Z1197 56),(R (R Z5526 u50 50) u114 114),(R u56 Z1197 56),(R u56 Z1197 56)⟩,⟨Z2202,Z7002,Z2202,Z2202⟩,(R Z3259 u125 125)⟩,⟨⟨Z628,Z4648,Z628,Z628⟩,⟨Z1569,(R (R (R Z5768 u50 50) u106 106) u114 114),Z1569,Z1569⟩,⟨(R (R (R Z2480 u44 44) u46 46) u64 64),Z7320,(R (R (R Z2480 u44 44) u46 46) u64 64),(R (R (R Z2480 u44 44) u46 46) u64 64)⟩,Z3534⟩,⟨⟨(R Z780 u12 12),(R (R Z5199 u90 90) u107 107),(R Z780 u12 12),(R Z780 u12 12)⟩,⟨Z1765,Z6395,Z1765,Z1765⟩,⟨(R (R u117 Z2766 117) u125 125),(R Z7542 u44 44),(R (R u117 Z2766 117) u125 125),(R (R u117 Z2766 117) u125 125)⟩,Z3738⟩⟩,⟨⟨⟨(R u76 (R u68 Z178 68) 76),(R Z4195 u91 91),(R u76 (R u68 Z178 68) 76),(R u76 (R u68 Z178 68) 76)⟩,⟨Z1088,(R (R Z5421 u91 91) u106 106),Z1088,Z1088⟩,⟨(R u7 Z1984 7),Z6920,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u121 Z3055 121),Z7810,(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨(R u1 Z389 1),Z4439,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R (R Z1282 u90 90) u91 91),(R (R Z5592 u50 50) u114 114),(R (R Z1282 u90 90) u91 91),(R (R Z1282 u90 90) u91 91)⟩,⟨Z2321,Z7034,Z2321,Z2321⟩,Z3333⟩,⟨⟨Z654,(R (R Z4942 u90 90) u106 106),Z654,Z654⟩,⟨(R Z1605 u91 91),Z5821,(R Z1605 u91 91),(R Z1605 u91 91)⟩,⟨(R u57 Z2521 57),(R Z7357 u28 28),(R u57 Z2521 57),(R u57 Z2521 57)⟩,Z3596⟩,⟨⟨(R u76 Z802 76),(R (R Z5252 u50 50) u114 114),(R u76 Z802 76),(R u76 Z802 76)⟩,⟨Z1821,(R Z6519 u44 44),Z1821,Z1821⟩,⟨Z2842,(R Z7595 u28 28),Z2842,Z2842⟩,Z3821⟩⟩,⟨⟨⟨Z268,Z4247,Z268,Z268⟩,⟨Z1121,(R Z5447 u91 91),Z1121,Z1121⟩,⟨(R u71 Z2022 71),Z6947,(R u71 Z2022 71),(R u71 Z2022 71)⟩,Z3120⟩,⟨⟨(R Z461 u12 12),(R Z4516 u106 106),(R Z461 u12 12),(R Z461 u12 12)⟩,⟨(R Z1470 u30 30),Z5656,(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R u126 Z2390 126),(R Z7132 u28 28),(R u126 Z2390 126),(R u126 Z2390 126)⟩,Z3413⟩,⟨⟨Z696,(R (R Z4985 u50 50) u114 114),Z696,Z696⟩,⟨Z1653,Z6089,Z1653,Z1653⟩,⟨Z2646,(R Z7419 u44 44),Z2646,Z2646⟩,Z3645⟩,⟨⟨(R u65 Z853 65),(R (R Z5316 u90 90) u91 91),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u68 Z1859 68),Z6581,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u56 Z2888 56),(R Z7651 u28 28),(R u56 Z2888 56),(R u56 Z2888 56)⟩,Z3860⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4055,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R (R (R Z967 u67 67) u84 84) u91 91),(R Z5351 u90 90),(R (R (R Z967 u67 67) u84 84) u91 91),(R (R (R Z967 u67 67) u84 84) u91 91)⟩,⟨Z1924,Z6677,Z1924,Z1924⟩,⟨(R u121 Z2949 121),(R Z7739 u28 28),(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u71 Z318 71),(R Z4308 u90 90),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u71 Z1167 71),(R (R (R Z5497 u50 50) u91 91) u114 114),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R Z2082 u120 120),Z6986,(R Z2082 u120 120),(R Z2082 u120 120)⟩,Z3231⟩,⟨⟨(R u76 (R u68 Z589 68) 76),(R Z4591 u107 107),(R u76 (R u68 Z589 68) 76),(R u76 (R u68 Z589 68) 76)⟩,⟨(R u126 Z1542 126),(R Z5712 u106 106),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨Z2443,Z7284,Z2443,Z2443⟩,Z3471⟩,⟨⟨(R u71 Z745 71),(R (R Z5030 u50 50) u114 114),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1712,Z6286,Z1712,Z1712⟩,⟨(R (R (R Z2715 u84 84) u114 114) u120 120),Z7503,(R (R (R Z2715 u84 84) u114 114) u120 120),(R (R (R Z2715 u84 84) u114 114) u120 120)⟩,Z3708⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z4091,(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨Z1054,(R (R (R (R Z5384 u50 50) u90 90) u107 107) u114 114),Z1054,Z1054⟩,⟨Z1961,(R Z6897 u44 44),Z1961,Z1961⟩,⟨(R u57 Z3019 57),(R (R Z7765 u28 28) u44 44),(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u7 Z343 7),Z4379,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R Z1229 u84 84),(R Z5546 u106 106),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨(R Z2212 u44 44),Z7013,(R Z2212 u44 44),(R Z2212 u44 44)⟩,(R u126 Z3291 126)⟩,⟨⟨Z635,Z4671,Z635,Z635⟩,⟨Z1581,(R Z5782 u106 106),Z1581,Z1581⟩,⟨Z2485,Z7332,Z2485,Z2485⟩,Z3568⟩,⟨⟨Z787,(R Z5209 u91 91),Z787,Z787⟩,⟨Z1788,(R Z6411 u28 28),Z1788,Z1788⟩,⟨(R (R u117 Z2771 117) u125 125),Z7564,(R (R u117 Z2771 117) u125 125),(R (R u117 Z2771 117) u125 125)⟩,Z3756⟩⟩,⟨⟨⟨Z194,Z4203,Z194,Z194⟩,⟨(R Z1102 u30 30),(R Z5426 u91 91),(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨(R u7 Z1992 7),Z6926,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R (R (R Z3094 u28 28) u44 44) u64 64),(R Z7823 u44 44),(R (R (R Z3094 u28 28) u44 44) u64 64),(R (R (R Z3094 u28 28) u44 44) u64 64)⟩⟩,⟨⟨(R u65 Z418 65),(R (R Z4448 u50 50) u114 114),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R Z1312 u28 28),(R Z5616 u106 106),(R Z1312 u28 28),(R Z1312 u28 28)⟩,⟨Z2334,Z7038,Z2334,Z2334⟩,Z3341⟩,⟨⟨(R (R Z676 u30 30) u46 46),(R Z4952 u91 91),(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R Z5838 u50 50) u114 114),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R u121 (R u117 Z2550 117) 121),Z7377,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,Z3614⟩,⟨⟨Z811,(R (R Z5268 u106 106) u107 107),Z811,Z811⟩,⟨(R (R Z1843 u4 4) u44 44),(R Z6542 u28 28),(R (R Z1843 u4 4) u44 44),(R (R Z1843 u4 4) u44 44)⟩,⟨(R u117 Z2863 117),Z7615,(R u117 Z2863 117),(R u117 Z2863 117)⟩,Z3827⟩⟩,⟨⟨⟨Z288,(R Z4260 u90 90),Z288,Z288⟩,⟨Z1126,(R Z5463 u91 91),Z1126,Z1126⟩,⟨(R u56 Z2042 56),(R Z6961 u28 28),(R u56 Z2042 56),(R u56 Z2042 56)⟩,(R u62 (R u57 Z3130 57) 62)⟩,⟨⟨(R (R Z491 u90 90) u106 106),Z4527,(R (R Z491 u90 90) u106 106),(R (R Z491 u90 90) u106 106)⟩,⟨Z1475,(R (R Z5663 u106 106) u107 107),Z1475,Z1475⟩,⟨Z2402,(R Z7163 u44 44),Z2402,Z2402⟩,Z3425⟩,⟨⟨Z702,Z4994,Z702,Z702⟩,⟨Z1657,Z6126,Z1657,Z1657⟩,⟨Z2662,Z7443,Z2662,Z2662⟩,Z3661⟩,⟨⟨Z864,(R (R (R (R Z5321 u50 50) u90 90) u91 91) u114 114),Z864,Z864⟩,⟨(R u68 Z1863 68),(R Z6614 u44 44),(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R (R u56 Z2899 56) u64 64),Z7679,(R (R u56 Z2899 56) u64 64),(R (R u56 Z2899 56) u64 64)⟩,Z3864⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z4063 u91 91),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u20 Z974 20),(R Z5355 u90 90),(R u20 Z974 20),(R u20 Z974 20)⟩,⟨Z1931,(R Z6691 u44 44),Z1931,Z1931⟩,⟨(R u121 Z2955 121),(R Z7746 u28 28),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u71 Z324 71),(R Z4319 u91 91),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u71 Z1174 71),Z5510,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u121 Z2126 121),Z6990,(R u121 Z2126 121),(R u121 Z2126 121)⟩,Z3245⟩,⟨⟨(R u76 Z595 76),(R Z4615 u107 107),(R u76 Z595 76),(R u76 Z595 76)⟩,⟨Z1554,(R (R Z5738 u50 50) u114 114),Z1554,Z1554⟩,⟨Z2451,Z7298,Z2451,Z2451⟩,Z3512⟩,⟨⟨(R u71 Z751 71),Z5037,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R Z1735 u50 50),(R Z6334 u44 44),(R Z1735 u50 50),(R Z1735 u50 50)⟩,⟨(R u117 Z2746 117),(R Z7518 u44 44),(R u117 Z2746 117),(R u117 Z2746 117)⟩,Z3715⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4097 u50 50) u114 114),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u117 Z1064 117),(R Z5395 u90 90),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z1971,Z6905,Z1971,Z1971⟩,⟨(R u57 Z3029 57),(R Z7778 u44 44),(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u71 Z363 71),(R (R Z4397 u50 50) u114 114),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R (R Z1233 u84 84) u120 120),(R (R Z5560 u50 50) u114 114),(R (R Z1233 u84 84) u120 120),(R (R Z1233 u84 84) u120 120)⟩,⟨(R u76 Z2288 76),Z7021,(R u76 Z2288 76),(R u76 Z2288 76)⟩,(R u126 Z3303 126)⟩,⟨⟨Z644,(R (R Z4687 u50 50) u114 114),Z644,Z644⟩,⟨Z1589,(R (R (R Z5796 u50 50) u107 107) u114 114),Z1589,Z1589⟩,⟨Z2497,Z7337,Z2497,Z2497⟩,Z3574⟩,⟨⟨Z794,(R Z5238 u107 107),Z794,Z794⟩,⟨Z1797,Z6442,Z1797,Z1797⟩,⟨(R u62 Z2792 62),(R Z7584 u44 44),(R u62 Z2792 62),(R u62 Z2792 62)⟩,Z3760⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4219 u107 107),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1108,(R Z5435 u91 91),Z1108,Z1108⟩,⟨(R u71 Z2007 71),Z6930,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨Z3104,Z7831,Z3104,Z3104⟩⟩,⟨⟨(R u65 Z427 65),Z4483,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R Z1364 u28 28),Z5630,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R Z2344 u125 125),(R Z7064 u44 44),(R Z2344 u125 125),(R Z2344 u125 125)⟩,Z3376⟩,⟨⟨Z681,(R Z4959 u91 91),Z681,Z681⟩,⟨Z1639,(R (R Z5856 u50 50) u114 114),Z1639,Z1639⟩,⟨Z2620,(R Z7388 u44 44),Z2620,Z2620⟩,Z3618⟩,⟨⟨(R u1 Z825 1),(R (R Z5286 u50 50) u114 114),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R u68 Z1848 68),(R (R Z6554 u28 28) u44 44),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨Z2868,Z7630,Z2868,Z2868⟩,Z3831⟩⟩,⟨⟨⟨Z292,(R Z4271 u90 90),Z292,Z292⟩,⟨(R u7 Z1132 7),(R (R Z5472 u91 91) u106 106),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2057,Z6969,Z2057,Z2057⟩,(R u126 Z3200 126)⟩,⟨⟨(R Z517 u12 12),(R (R Z4532 u50 50) u114 114),(R Z517 u12 12),(R Z517 u12 12)⟩,⟨Z1485,(R Z5678 u107 107),Z1485,Z1485⟩,⟨Z2407,Z7197,Z2407,Z2407⟩,Z3441⟩,⟨⟨(R u7 Z707 7),Z5005,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u1 Z1666 1),(R Z6154 u44 44),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2666,Z7459,Z2666,Z2666⟩,Z3671⟩,⟨⟨(R u20 Z876 20),(R Z5328 u90 90),(R u20 Z876 20),(R u20 Z876 20)⟩,⟨Z1893,Z6633,Z1893,Z1893⟩,⟨(R u57 Z2935 57),(R Z7694 u28 28),(R u57 Z2935 57),(R u57 Z2935 57)⟩,Z3874⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u67 67),Z4071,(R (R u65 Z34 65) u67 67),(R (R u65 Z34 65) u67 67)⟩,⟨(R (R u20 (R Z995 u4 4) 20) u28 28),(R Z5361 u90 90),(R (R u20 (R Z995 u4 4) 20) u28 28),(R (R u20 (R Z995 u4 4) 20) u28 28)⟩,⟨(R Z1945 u46 46),(R Z6699 u44 44),(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨(R u121 Z2962 121),(R Z7753 u28 28),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u71 Z331 71),(R Z4339 u91 91),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u56 (R u20 Z1189 20) 56),Z5519,(R u56 (R u20 Z1189 20) 56),(R u56 (R u20 Z1189 20) 56)⟩,⟨(R (R Z2159 u44 44) u46 46),(R Z6995 u28 28),(R (R Z2159 u44 44) u46 46),(R (R Z2159 u44 44) u46 46)⟩,Z3255⟩,⟨⟨Z620,(R (R Z4627 u50 50) u114 114),Z620,Z620⟩,⟨Z1560,(R (R Z5756 u106 106) u107 107),Z1560,Z1560⟩,⟨Z2463,Z7305,Z2463,Z2463⟩,Z3527⟩,⟨⟨Z773,(R (R Z5046 u50 50) u114 114),Z773,Z773⟩,⟨(R Z1760 u106 106),(R Z6362 u28 28),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R u117 Z2757 117),(R (R Z7527 u28 28) u44 44),(R u117 Z2757 117),(R u117 Z2757 117)⟩,Z3722⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4119,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1077,(R (R (R Z5407 u50 50) u90 90) u114 114),Z1077,Z1077⟩,⟨Z1975,Z6914,Z1975,Z1975⟩,⟨(R u57 Z3033 57),(R Z7792 u44 44),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u71 (R u68 Z367 68) 71),Z4423,(R u71 (R u68 Z367 68) 71),(R u71 (R u68 Z367 68) 71)⟩,⟨(R u57 Z1242 57),(R (R Z5575 u50 50) u114 114),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R Z2316 u46 46),Z7028,(R Z2316 u46 46),(R Z2316 u46 46)⟩,Z3319⟩,⟨⟨Z650,Z4924,Z650,Z650⟩,⟨(R Z1601 u91 91),(R (R (R Z5806 u50 50) u107 107) u114 114),(R Z1601 u91 91),(R Z1601 u91 91)⟩,⟨Z2504,Z7342,Z2504,Z2504⟩,Z3591⟩,⟨⟨Z798,Z5245,Z798,Z798⟩,⟨(R (R Z1816 u67 67) u107 107),(R Z6493 u28 28),(R (R Z1816 u67 67) u107 107),(R (R Z1816 u67 67) u107 107)⟩,⟨Z2825,(R Z7591 u28 28),Z2825,Z2825⟩,Z3773⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),Z4228,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1115,(R Z5442 u91 91),Z1115,Z1115⟩,⟨(R u71 Z2016 71),Z6937,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨Z3116,(R Z7851 u44 44),Z3116,Z3116⟩⟩,⟨⟨Z440,(R (R Z4491 u50 50) u114 114),Z440,Z440⟩,⟨Z1447,(R (R Z5642 u50 50) u114 114),Z1447,Z1447⟩,⟨(R u126 Z2377 126),(R Z7078 u44 44),(R u126 Z2377 126),(R u126 Z2377 126)⟩,Z3385⟩,⟨⟨Z686,Z4967,Z686,Z686⟩,⟨Z1649,(R Z6062 u28 28),Z1649,Z1649⟩,⟨Z2632,Z7396,Z2632,Z2632⟩,Z3633⟩,⟨⟨(R u65 Z845 65),(R (R Z5302 u50 50) u114 114),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u68 Z1853 68),(R Z6562 u28 28),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u56 Z2881 56),Z7641,(R u56 Z2881 56),(R u56 Z2881 56)⟩,Z3840⟩⟩,⟨⟨⟨Z296,(R (R Z4279 u90 90) u107 107),Z296,Z296⟩,⟨(R u7 Z1143 7),(R (R Z5476 u91 91) u107 107),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2069,Z6975,Z2069,Z2069⟩,(R u126 Z3204 126)⟩,⟨⟨(R u76 Z579 76),(R Z4559 u106 106),(R u76 Z579 76),(R u76 Z579 76)⟩,⟨(R Z1496 u125 125),Z5685,(R Z1496 u125 125),(R Z1496 u125 125)⟩,⟨Z2423,Z7235,Z2423,Z2423⟩,Z3451⟩,⟨⟨(R u7 Z716 7),(R Z5016 u106 106),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u65 Z1692 65),(R Z6218 u44 44),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u20 Z2675 20),Z7481,(R u20 Z2675 20),(R u20 Z2675 20)⟩,Z3677⟩,⟨⟨(R (R Z913 u84 84) u114 114),(R Z5335 u90 90),(R (R Z913 u84 84) u114 114),(R (R Z913 u84 84) u114 114)⟩,⟨(R u117 Z1900 117),Z6641,(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u57 Z2940 57),Z7703,(R u57 Z2940 57),(R u57 Z2940 57)⟩,Z3878⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3883,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u20 Z926 20),(R Z5344 u90 90),(R u20 Z926 20),(R u20 Z926 20)⟩,⟨(R u117 Z1911 117),Z6666,(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨(R u57 Z2946 57),(R Z7736 u28 28),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u7 Z308 7),(R (R (R Z4292 u50 50) u90 90) u114 114),(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R u71 Z1161 71),(R Z5486 u91 91),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R Z2079 u120 120),Z6980,(R Z2079 u120 120),(R Z2079 u120 120)⟩,(R u126 Z3209 126)⟩,⟨⟨(R u76 (R u68 Z586 68) 76),(R Z4583 u106 106),(R u76 (R u68 Z586 68) 76),(R u76 (R u68 Z586 68) 76)⟩,⟨(R u126 Z1535 126),(R (R Z5697 u50 50) u114 114),(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨Z2435,(R Z7255 u28 28),Z2435,Z2435⟩,Z3458⟩,⟨⟨(R u71 Z739 71),(R Z5024 u107 107),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u65 Z1701 65),(R Z6255 u28 28),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2700,Z7489,Z2700,Z2700⟩,Z3692⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4083 u106 106),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R Z1046 u53 53),(R (R Z5377 u90 90) u106 106),(R Z1046 u53 53),(R Z1046 u53 53)⟩,⟨Z1957,Z6889,Z1957,Z1957⟩,⟨(R u62 (R u57 Z2972 57) 62),(R Z7761 u28 28),(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩⟩,⟨⟨(R u7 Z337 7),(R Z4363 u91 91),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u56 (R u20 Z1200 20) 56),(R (R Z5536 u50 50) u114 114),(R u56 (R u20 Z1200 20) 56),(R u56 (R u20 Z1200 20) 56)⟩,⟨Z2204,Z7003,Z2204,Z2204⟩,(R Z3260 u125 125)⟩,⟨⟨Z629,(R (R Z4649 u50 50) u114 114),Z629,Z629⟩,⟨Z1572,(R (R (R Z5774 u50 50) u106 106) u114 114),Z1572,Z1572⟩,⟨Z2481,(R Z7322 u28 28),Z2481,Z2481⟩,Z3563⟩,⟨⟨(R Z783 u12 12),(R Z5200 u90 90),(R Z783 u12 12),(R Z783 u12 12)⟩,⟨Z1773,Z6407,Z1773,Z1773⟩,⟨(R (R u117 Z2767 117) u125 125),(R Z7548 u44 44),(R (R u117 Z2767 117) u125 125),(R (R u117 Z2767 117) u125 125)⟩,Z3739⟩⟩,⟨⟨⟨(R u76 (R u68 Z182 68) 76),(R Z4196 u91 91),(R u76 (R u68 Z182 68) 76),(R u76 (R u68 Z182 68) 76)⟩,⟨(R Z1097 u30 30),(R (R Z5422 u91 91) u107 107),(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨(R u7 Z1986 7),Z6921,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨Z3071,(R Z7813 u44 44),Z3071,Z3071⟩⟩,⟨⟨(R u1 Z392 1),Z4443,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1296,(R (R Z5602 u50 50) u114 114),Z1296,Z1296⟩,⟨Z2323,Z7035,Z2323,Z2323⟩,Z3335⟩,⟨⟨Z657,(R (R Z4943 u90 90) u107 107),Z657,Z657⟩,⟨Z1606,(R (R Z5823 u50 50) u114 114),Z1606,Z1606⟩,⟨(R u57 Z2522 57),(R Z7359 u28 28),(R u57 Z2522 57),(R u57 Z2522 57)⟩,Z3606⟩,⟨⟨(R u76 Z803 76),Z5256,(R u76 Z803 76),(R u76 Z803 76)⟩,⟨Z1824,Z6526,Z1824,Z1824⟩,⟨Z2843,(R Z7596 u28 28),Z2843,Z2843⟩,Z3823⟩⟩,⟨⟨⟨Z269,Z4251,Z269,Z269⟩,⟨Z1123,(R (R (R Z5448 u50 50) u91 91) u114 114),Z1123,Z1123⟩,⟨(R u71 Z2023 71),(R Z6955 u44 44),(R u71 Z2023 71),(R u71 Z2023 71)⟩,Z3121⟩,⟨⟨(R Z462 u12 12),(R Z4519 u107 107),(R Z462 u12 12),(R Z462 u12 12)⟩,⟨(R Z1471 u30 30),(R (R Z5657 u50 50) u114 114),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨(R u126 Z2394 126),(R Z7135 u28 28),(R u126 Z2394 126),(R u126 Z2394 126)⟩,Z3415⟩,⟨⟨Z699,Z4986,Z699,Z699⟩,⟨Z1654,Z6097,Z1654,Z1654⟩,⟨Z2647,Z7439,Z2647,Z2647⟩,Z3651⟩,⟨⟨(R u65 Z854 65),(R (R (R Z5317 u90 90) u91 91) u106 106),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u68 Z1860 68),(R Z6586 u44 44),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u56 Z2890 56),Z7654,(R u56 Z2890 56),(R u56 Z2890 56)⟩,Z3861⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4056,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R (R (R Z968 u67 67) u84 84) u91 91),(R Z5352 u90 90),(R (R (R Z968 u67 67) u84 84) u91 91),(R (R (R Z968 u67 67) u84 84) u91 91)⟩,⟨Z1925,Z6682,Z1925,Z1925⟩,⟨(R u121 Z2951 121),(R Z7740 u28 28),(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u71 Z320 71),(R Z4311 u90 90),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u71 Z1169 71),(R (R (R Z5498 u50 50) u91 91) u114 114),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u57 Z2086 57),Z6987,(R u57 Z2086 57),(R u57 Z2086 57)⟩,(R Z3232 u64 64)⟩,⟨⟨(R u76 (R u68 Z590 68) 76),(R Z4595 u107 107),(R u76 (R u68 Z590 68) 76),(R u76 (R u68 Z590 68) 76)⟩,⟨(R u126 Z1546 126),(R (R (R Z5719 u50 50) u107 107) u114 114),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R Z2448 u107 107),(R Z7288 u44 44),(R Z2448 u107 107),(R Z2448 u107 107)⟩,Z3472⟩,⟨⟨(R u71 Z746 71),Z5034,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1714,(R Z6310 u28 28),Z1714,Z1714⟩,⟨(R (R Z2716 u84 84) u114 114),(R Z7508 u44 44),(R (R Z2716 u84 84) u114 114),(R (R Z2716 u84 84) u114 114)⟩,Z3710⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z4093,(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u117 Z1056 117),(R (R Z5385 u90 90) u107 107),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z1963,Z6899,Z1963,Z1963⟩,⟨(R u57 Z3020 57),(R Z7766 u28 28),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u7 Z344 7),(R Z4383 u106 106),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R (R Z1230 u84 84) u120 120),(R Z5550 u106 106),(R (R Z1230 u84 84) u120 120),(R (R Z1230 u84 84) u120 120)⟩,⟨Z2285,Z7016,Z2285,Z2285⟩,(R u126 Z3293 126)⟩,⟨⟨Z637,Z4672,Z637,Z637⟩,⟨Z1582,(R Z5789 u107 107),Z1582,Z1582⟩,⟨Z2486,(R Z7333 u28 28),Z2486,Z2486⟩,Z3569⟩,⟨⟨Z788,(R Z5211 u91 91),Z788,Z788⟩,⟨Z1790,Z6431,Z1790,Z1790⟩,⟨Z2772,(R Z7568 u28 28),Z2772,Z2772⟩,Z3757⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4211,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1103,(R Z5429 u91 91),Z1103,Z1103⟩,⟨(R u7 Z1995 7),Z6927,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R (R (R Z3097 u28 28) u44 44) u64 64),Z7826,(R (R (R Z3097 u28 28) u44 44) u64 64),(R (R (R Z3097 u28 28) u44 44) u64 64)⟩⟩,⟨⟨(R u65 Z421 65),Z4467,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R (R Z1314 u28 28) u30 30),(R (R (R Z5619 u50 50) u107 107) u114 114),(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,⟨Z2336,Z7055,Z2336,Z2336⟩,Z3372⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R (R Z4956 u91 91) u106 106),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R Z5841 u50 50) u114 114),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R u121 (R u117 Z2551 117) 121),Z7381,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,Z3615⟩,⟨⟨(R u1 Z814 1),(R Z5269 u106 106),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1845,(R Z6543 u28 28),Z1845,Z1845⟩,⟨(R u117 Z2864 117),(R Z7623 u44 44),(R u117 Z2864 117),(R u117 Z2864 117)⟩,Z3828⟩⟩,⟨⟨⟨Z289,(R Z4263 u90 90),Z289,Z289⟩,⟨Z1127,(R (R Z5465 u91 91) u106 106),Z1127,Z1127⟩,⟨(R u56 Z2044 56),Z6964,(R u56 Z2044 56),(R u56 Z2044 56)⟩,(R u62 (R u57 Z3131 57) 62)⟩,⟨⟨Z493,Z4528,Z493,Z493⟩,⟨Z1476,(R Z5664 u106 106),Z1476,Z1476⟩,⟨Z2403,Z7164,Z2403,Z2403⟩,Z3427⟩,⟨⟨Z703,Z4995,Z703,Z703⟩,⟨Z1658,(R Z6130 u28 28),Z1658,Z1658⟩,⟨Z2663,(R Z7448 u28 28),Z2663,Z2663⟩,Z3663⟩,⟨⟨(R u20 Z866 20),(R (R Z5322 u90 90) u91 91),(R u20 Z866 20),(R u20 Z866 20)⟩,⟨(R u68 Z1864 68),(R Z6615 u44 44),(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R (R u56 Z2900 56) u64 64),(R Z7688 u28 28),(R (R u56 Z2900 56) u64 64),(R (R u56 Z2900 56) u64 64)⟩,Z3866⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z4064 u91 91),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u20 Z977 20),(R Z5356 u90 90),(R u20 Z977 20),(R u20 Z977 20)⟩,⟨Z1934,(R Z6694 u44 44),Z1934,Z1934⟩,⟨(R u121 Z2956 121),(R Z7749 u28 28),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u71 Z325 71),(R Z4327 u91 91),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u71 Z1175 71),(R Z5512 u107 107),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u121 Z2128 121),Z6991,(R u121 Z2128 121),(R u121 Z2128 121)⟩,Z3246⟩,⟨⟨Z599,(R Z4619 u107 107),Z599,Z599⟩,⟨Z1555,(R (R Z5741 u50 50) u114 114),Z1555,Z1555⟩,⟨(R Z2452 u107 107),Z7301,(R Z2452 u107 107),(R Z2452 u107 107)⟩,Z3519⟩,⟨⟨Z758,Z5041,Z758,Z758⟩,⟨Z1739,Z6337,Z1739,Z1739⟩,⟨(R u117 Z2748 117),Z7520,(R u117 Z2748 117),(R u117 Z2748 117)⟩,Z3716⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4099 u50 50) u114 114),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u117 Z1067 117),(R (R (R Z5397 u50 50) u90 90) u114 114),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z1972,(R Z6907 u28 28),Z1972,Z1972⟩,⟨(R u57 Z3030 57),(R Z7787 u44 44),(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨(R u71 Z364 71),(R (R Z4399 u50 50) u114 114),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R (R Z1234 u84 84) u120 120),Z5564,(R (R Z1234 u84 84) u120 120),(R (R Z1234 u84 84) u120 120)⟩,⟨(R (R Z2289 u106 106) u107 107),Z7024,(R (R Z2289 u106 106) u107 107),(R (R Z2289 u106 106) u107 107)⟩,(R u126 Z3306 126)⟩,⟨⟨Z646,(R (R Z4688 u50 50) u114 114),Z646,Z646⟩,⟨Z1594,(R Z5801 u107 107),Z1594,Z1594⟩,⟨Z2501,Z7338,Z2501,Z2501⟩,Z3575⟩,⟨⟨(R u76 Z795 76),Z5240,(R u76 Z795 76),(R u76 Z795 76)⟩,⟨(R (R Z1813 u67 67) u107 107),Z6443,(R (R Z1813 u67 67) u107 107),(R (R Z1813 u67 67) u107 107)⟩,⟨(R u126 (R u117 Z2806 117) 126),(R Z7588 u28 28),(R u126 (R u117 Z2806 117) 126),(R u126 (R u117 Z2806 117) 126)⟩,Z3762⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z4223,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1110,(R (R (R Z5437 u50 50) u91 91) u114 114),Z1110,Z1110⟩,⟨(R u71 Z2010 71),Z6931,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨Z3106,(R Z7844 u44 44),Z3106,Z3106⟩⟩,⟨⟨(R u65 Z430 65),Z4484,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R Z1365 u28 28),(R (R Z5632 u50 50) u114 114),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R Z2345 u125 125),Z7066,(R Z2345 u125 125),(R Z2345 u125 125)⟩,Z3380⟩,⟨⟨Z682,(R (R (R Z4960 u50 50) u91 91) u114 114),Z682,Z682⟩,⟨Z1640,(R (R Z5862 u50 50) u114 114),Z1640,Z1640⟩,⟨Z2623,Z7389,Z2623,Z2623⟩,Z3619⟩,⟨⟨(R u1 Z828 1),(R (R Z5292 u50 50) u114 114),(R u1 Z828 1),(R u1 Z828 1)⟩,⟨Z1850,(R (R Z6555 u28 28) u44 44),Z1850,Z1850⟩,⟨Z2869,Z7631,Z2869,Z2869⟩,Z3833⟩⟩,⟨⟨⟨Z293,(R Z4272 u90 90),Z293,Z293⟩,⟨(R u7 Z1137 7),(R (R Z5473 u91 91) u107 107),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2058,Z6970,Z2058,Z2058⟩,(R u126 Z3201 126)⟩,⟨⟨(R (R (R Z545 u67 67) u91 91) u107 107),Z4547,(R (R (R Z545 u67 67) u91 91) u107 107),(R (R (R Z545 u67 67) u91 91) u107 107)⟩,⟨Z1487,Z5680,Z1487,Z1487⟩,⟨Z2409,Z7200,Z2409,Z2409⟩,Z3443⟩,⟨⟨(R u7 Z710 7),(R (R Z5006 u50 50) u114 114),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u1 Z1669 1),(R Z6194 u28 28),(R u1 Z1669 1),(R u1 Z1669 1)⟩,⟨(R u56 Z2671 56),Z7460,(R u56 Z2671 56),(R u56 Z2671 56)⟩,Z3672⟩,⟨⟨(R u20 Z878 20),(R (R Z5331 u90 90) u107 107),(R u20 Z878 20),(R u20 Z878 20)⟩,⟨(R Z1894 u53 53),Z6635,(R Z1894 u53 53),(R Z1894 u53 53)⟩,⟨(R u57 Z2936 57),(R Z7695 u28 28),(R u57 Z2936 57),(R u57 Z2936 57)⟩,Z3875⟩⟩⟩,⟨⟨⟨⟨Z35,Z4075,Z35,Z35⟩,⟨(R (R u20 (R Z996 u4 4) 20) u28 28),(R (R (R Z5367 u50 50) u90 90) u114 114),(R (R u20 (R Z996 u4 4) 20) u28 28),(R (R u20 (R Z996 u4 4) 20) u28 28)⟩,⟨(R Z1946 u46 46),Z6702,(R Z1946 u46 46),(R Z1946 u46 46)⟩,⟨(R u121 Z2963 121),(R Z7754 u28 28),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u71 Z332 71),(R Z4340 u91 91),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u20 Z1193 20),(R Z5523 u107 107),(R u20 Z1193 20),(R u20 Z1193 20)⟩,⟨(R Z2161 u46 46),(R Z6996 u28 28),(R Z2161 u46 46),(R Z2161 u46 46)⟩,Z3256⟩,⟨⟨Z621,(R (R Z4628 u50 50) u114 114),Z621,Z621⟩,⟨Z1563,(R (R Z5759 u106 106) u107 107),Z1563,Z1563⟩,⟨(R (R (R Z2475 u44 44) u46 46) u64 64),Z7308,(R (R (R Z2475 u44 44) u46 46) u64 64),(R (R (R Z2475 u44 44) u46 46) u64 64)⟩,Z3528⟩,⟨⟨Z774,Z5050,Z774,Z774⟩,⟨(R (R Z1762 u106 106) u114 114),(R Z6363 u28 28),(R (R Z1762 u106 106) u114 114),(R (R Z1762 u106 106) u114 114)⟩,⟨(R u117 Z2758 117),(R Z7528 u28 28),(R u117 Z2758 117),(R u117 Z2758 117)⟩,Z3733⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4120,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1079,(R Z5411 u90 90),Z1079,Z1079⟩,⟨Z1976,Z6916,Z1976,Z1976⟩,⟨(R u57 Z3034 57),(R Z7799 u44 44),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u71 Z368 71),Z4427,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u57 Z1248 57),(R (R Z5576 u50 50) u114 114),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R Z2318 u46 46),Z7030,(R Z2318 u46 46),(R Z2318 u46 46)⟩,Z3323⟩,⟨⟨Z651,Z4929,Z651,Z651⟩,⟨(R Z1602 u91 91),(R Z5810 u107 107),(R Z1602 u91 91),(R Z1602 u91 91)⟩,⟨Z2505,Z7347,Z2505,Z2505⟩,Z3593⟩,⟨⟨Z799,Z5246,Z799,Z799⟩,⟨(R (R Z1817 u67 67) u107 107),(R Z6494 u28 28),(R (R Z1817 u67 67) u107 107),(R (R Z1817 u67 67) u107 107)⟩,⟨(R u56 Z2830 56),(R Z7592 u28 28),(R u56 Z2830 56),(R u56 Z2830 56)⟩,Z3784⟩⟩,⟨⟨⟨Z247,(R (R Z4229 u50 50) u114 114),Z247,Z247⟩,⟨Z1116,(R Z5443 u91 91),Z1116,Z1116⟩,⟨(R u71 Z2018 71),(R Z6942 u44 44),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z3117,Z7852,Z3117,Z3117⟩⟩,⟨⟨Z450,(R (R Z4492 u50 50) u114 114),Z450,Z450⟩,⟨Z1461,Z5646,Z1461,Z1461⟩,⟨(R u126 Z2382 126),Z7080,(R u126 Z2382 126),(R u126 Z2382 126)⟩,Z3386⟩,⟨⟨Z687,(R (R Z4973 u50 50) u114 114),Z687,Z687⟩,⟨Z1650,Z6079,Z1650,Z1650⟩,⟨Z2635,Z7399,Z2635,Z2635⟩,Z3635⟩,⟨⟨(R u65 Z847 65),Z5306,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u68 Z1854 68),(R Z6563 u28 28),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u56 Z2882 56),(R (R Z7648 u28 28) u44 44),(R u56 Z2882 56),(R u56 Z2882 56)⟩,Z3854⟩⟩,⟨⟨⟨Z297,(R Z4283 u90 90),Z297,Z297⟩,⟨(R u7 Z1146 7),(R (R Z5479 u91 91) u107 107),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2071,Z6976,Z2071,Z2071⟩,(R u126 Z3205 126)⟩,⟨⟨(R u76 (R u68 Z580 68) 76),(R Z4560 u106 106),(R u76 (R u68 Z580 68) 76),(R u76 (R u68 Z580 68) 76)⟩,⟨(R Z1497 u125 125),(R (R Z5687 u50 50) u114 114),(R Z1497 u125 125),(R Z1497 u125 125)⟩,⟨Z2425,(R Z7238 u28 28),Z2425,Z2425⟩,Z3452⟩,⟨⟨(R u7 Z719 7),(R Z5020 u106 106),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u65 Z1694 65),(R Z6219 u44 44),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u56 Z2683 56),Z7482,(R u56 Z2683 56),(R u56 Z2683 56)⟩,Z3679⟩,⟨⟨(R (R (R Z914 u84 84) u90 90) u114 114),(R Z5339 u90 90),(R (R (R Z914 u84 84) u90 90) u114 114),(R (R (R Z914 u84 84) u90 90) u114 114)⟩,⟨Z1902,Z6646,Z1902,Z1902⟩,⟨(R u57 Z2941 57),(R Z7723 u44 44),(R u57 Z2941 57),(R u57 Z2941 57)⟩,Z3879⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z3885,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R (R (R Z964 u67 67) u84 84) u91 91),(R (R (R Z5346 u50 50) u90 90) u114 114),(R (R (R Z964 u67 67) u84 84) u91 91),(R (R (R Z964 u67 67) u84 84) u91 91)⟩,⟨(R u117 Z1914 117),(R Z6674 u44 44),(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u57 Z2947 57),(R (R Z7737 u28 28) u44 44),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u7 Z309 7),(R Z4296 u90 90),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R u71 Z1163 71),(R (R (R Z5488 u50 50) u91 91) u114 114),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R Z2080 u120 120),Z6981,(R Z2080 u120 120),(R Z2080 u120 120)⟩,(R u126 (R Z3210 u125 125) 126)⟩,⟨⟨(R u76 (R u68 Z587 68) 76),(R Z4584 u106 106),(R u76 (R u68 Z587 68) 76),(R u76 (R u68 Z587 68) 76)⟩,⟨(R u126 Z1536 126),Z5700,(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨Z2437,(R Z7256 u28 28),Z2437,Z2437⟩,Z3469⟩,⟨⟨(R u71 Z740 71),(R Z5028 u107 107),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R u65 Z1703 65),Z6271,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R (R Z2713 u114 114) u120 120),(R Z7491 u28 28),(R (R Z2713 u114 114) u120 120),(R (R Z2713 u114 114) u120 120)⟩,Z3696⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4084 u106 106),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1051,(R (R Z5380 u90 90) u106 106),Z1051,Z1051⟩,⟨Z1959,(R Z6891 u28 28),Z1959,Z1959⟩,⟨(R u126 (R u121 Z2992 121) 126),(R (R Z7763 u28 28) u44 44),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u7 Z338 7),(R Z4367 u91 91),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1210,Z5541,Z1210,Z1210⟩,⟨Z2207,Z7004,Z2207,Z2207⟩,(R Z3261 u125 125)⟩,⟨⟨Z631,(R (R Z4651 u50 50) u114 114),Z631,Z631⟩,⟨Z1578,(R (R (R Z5777 u50 50) u106 106) u114 114),Z1578,Z1578⟩,⟨Z2482,Z7326,Z2482,Z2482⟩,Z3564⟩,⟨⟨(R Z784 u12 12),(R (R (R Z5202 u50 50) u90 90) u114 114),(R Z784 u12 12),(R Z784 u12 12)⟩,⟨Z1779,(R Z6409 u28 28),Z1779,Z1779⟩,⟨(R (R u117 Z2769 117) u125 125),(R Z7557 u44 44),(R (R u117 Z2769 117) u125 125),(R (R u117 Z2769 117) u125 125)⟩,Z3741⟩⟩,⟨⟨⟨(R u76 (R u68 Z185 68) 76),Z4199,(R u76 (R u68 Z185 68) 76),(R u76 (R u68 Z185 68) 76)⟩,⟨(R Z1098 u30 30),(R Z5424 u91 91),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨(R u7 Z1987 7),(R Z6922 u28 28),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R (R Z3092 u44 44) u64 64),Z7817,(R (R Z3092 u44 44) u64 64),(R (R Z3092 u44 44) u64 64)⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z4445 u50 50) u114 114),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R (R Z1310 u28 28) u30 30),Z5607,(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨Z2325,Z7036,Z2325,Z2325⟩,Z3337⟩,⟨⟨Z663,(R (R (R Z4946 u50 50) u90 90) u114 114),Z663,Z663⟩,⟨Z1614,(R (R Z5826 u50 50) u114 114),Z1614,Z1614⟩,⟨(R (R Z2530 u50 50) u53 53),(R Z7360 u28 28),(R (R Z2530 u50 50) u53 53),(R (R Z2530 u50 50) u53 53)⟩,Z3611⟩,⟨⟨Z804,Z5261,Z804,Z804⟩,⟨Z1830,(R Z6534 u28 28),Z1830,Z1830⟩,⟨(R Z2851 u53 53),Z7603,(R Z2851 u53 53),(R Z2851 u53 53)⟩,Z3824⟩⟩,⟨⟨⟨Z285,(R (R Z4255 u90 90) u91 91),Z285,Z285⟩,⟨Z1124,(R Z5453 u91 91),Z1124,Z1124⟩,⟨Z2030,Z6957,Z2030,Z2030⟩,Z3123⟩,⟨⟨(R u76 Z467 76),Z4523,(R u76 Z467 76),(R u76 Z467 76)⟩,⟨(R Z1472 u30 30),Z5658,(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨(R Z2396 u106 106),Z7143,(R Z2396 u106 106),(R Z2396 u106 106)⟩,Z3422⟩,⟨⟨Z700,Z4991,Z700,Z700⟩,⟨Z1655,Z6099,Z1655,Z1655⟩,⟨Z2660,(R Z7440 u44 44),Z2660,Z2660⟩,Z3653⟩,⟨⟨(R u65 Z856 65),(R (R (R Z5318 u90 90) u91 91) u107 107),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1861,(R Z6587 u44 44),Z1861,Z1861⟩,⟨(R u56 Z2894 56),Z7657,(R u56 Z2894 56),(R u56 Z2894 56)⟩,Z3862⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4059 u90 90),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R (R Z969 u67 67) u91 91),(R (R Z5353 u90 90) u106 106),(R (R Z969 u67 67) u91 91),(R (R Z969 u67 67) u91 91)⟩,⟨Z1927,Z6685,Z1927,Z1927⟩,⟨(R u121 Z2952 121),(R Z7742 u28 28),(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u71 Z321 71),(R Z4315 u91 91),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u71 Z1171 71),(R Z5502 u91 91),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u57 Z2089 57),(R Z6988 u44 44),(R u57 Z2089 57),(R u57 Z2089 57)⟩,(R Z3233 u64 64)⟩,⟨⟨(R u76 Z591 76),(R (R (R Z4599 u50 50) u107 107) u114 114),(R u76 Z591 76),(R u76 Z591 76)⟩,⟨(R Z1547 u90 90),(R (R Z5726 u50 50) u114 114),(R Z1547 u90 90),(R Z1547 u90 90)⟩,⟨(R Z2449 u107 107),Z7294,(R Z2449 u107 107),(R Z2449 u107 107)⟩,Z3475⟩,⟨⟨(R u71 Z748 71),Z5035,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1717,(R Z6311 u28 28),Z1717,Z1717⟩,⟨(R (R Z2717 u84 84) u120 120),Z7510,(R (R Z2717 u84 84) u120 120),(R (R Z2717 u84 84) u120 120)⟩,Z3712⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z4095,(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u117 Z1058 117),(R (R Z5389 u90 90) u107 107),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z1966,Z6901,Z1966,Z1966⟩,⟨(R u57 Z3021 57),(R Z7767 u28 28),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u71 (R u68 Z361 68) 71),(R Z4387 u107 107),(R u71 (R u68 Z361 68) 71),(R u71 (R u68 Z361 68) 71)⟩,⟨(R (R Z1231 u84 84) u120 120),(R (R (R Z5553 u50 50) u107 107) u114 114),(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,⟨(R u76 Z2286 76),Z7019,(R u76 Z2286 76),(R u76 Z2286 76)⟩,(R u126 Z3294 126)⟩,⟨⟨Z638,(R (R Z4675 u50 50) u114 114),Z638,Z638⟩,⟨Z1583,(R (R (R Z5790 u50 50) u107 107) u114 114),Z1583,Z1583⟩,⟨Z2488,Z7334,Z2488,Z2488⟩,Z3570⟩,⟨⟨(R u76 Z790 76),(R (R (R Z5216 u50 50) u91 91) u114 114),(R u76 Z790 76),(R u76 Z790 76)⟩,⟨Z1792,(R Z6434 u44 44),Z1792,Z1792⟩,⟨(R u62 (R u56 Z2786 56) 62),(R Z7574 u44 44),(R u62 (R u56 Z2786 56) 62),(R u62 (R u56 Z2786 56) 62)⟩,Z3758⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4215 u106 106),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1105,(R Z5432 u91 91),Z1105,Z1105⟩,⟨(R u7 Z1996 7),(R Z6928 u44 44),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z3102,(R Z7828 u44 44),Z3102,Z3102⟩⟩,⟨⟨(R u65 Z422 65),Z4471,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1358,(R Z5624 u107 107),Z1358,Z1358⟩,⟨Z2339,Z7056,Z2339,Z2339⟩,Z3373⟩,⟨⟨(R (R Z678 u30 30) u46 46),(R (R Z4957 u91 91) u107 107),(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨Z1637,(R (R Z5842 u50 50) u114 114),Z1637,Z1637⟩,⟨Z2613,Z7383,Z2613,Z2613⟩,Z3616⟩,⟨⟨(R u1 Z817 1),(R (R (R Z5271 u50 50) u106 106) u114 114),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1846,(R Z6550 u28 28),Z1846,Z1846⟩,⟨(R u117 Z2865 117),Z7624,(R u117 Z2865 117),(R u117 Z2865 117)⟩,Z3829⟩⟩,⟨⟨⟨Z290,(R Z4267 u90 90),Z290,Z290⟩,⟨Z1128,(R (R (R (R Z5467 u50 50) u91 91) u106 106) u114 114),Z1128,Z1128⟩,⟨(R u56 Z2047 56),Z6965,(R u56 Z2047 56),(R u56 Z2047 56)⟩,(R u62 Z3181 62)⟩,⟨⟨(R Z514 u12 12),(R (R Z4529 u50 50) u114 114),(R Z514 u12 12),(R Z514 u12 12)⟩,⟨Z1479,(R (R (R Z5666 u50 50) u106 106) u114 114),Z1479,Z1479⟩,⟨Z2404,(R Z7168 u44 44),Z2404,Z2404⟩,Z3428⟩,⟨⟨Z704,(R (R Z4996 u50 50) u114 114),Z704,Z704⟩,⟨Z1659,(R Z6131 u28 28),Z1659,Z1659⟩,⟨Z2664,(R Z7451 u28 28),Z2664,Z2664⟩,Z3665⟩,⟨⟨Z869,(R (R Z5326 u90 90) u91 91),Z869,Z869⟩,⟨Z1865,Z6622,Z1865,Z1865⟩,⟨(R (R u56 Z2902 56) u64 64),(R Z7692 u28 28),(R (R u56 Z2902 56) u64 64),(R (R u56 Z2902 56) u64 64)⟩,Z3868⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4067,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u20 Z983 20),(R (R (R Z5357 u50 50) u90 90) u114 114),(R u20 Z983 20),(R u20 Z983 20)⟩,⟨Z1936,(R Z6695 u44 44),Z1936,Z1936⟩,⟨(R u121 Z2957 121),(R (R Z7750 u28 28) u44 44),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u71 Z326 71),(R (R Z4331 u91 91) u106 106),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1182,(R (R Z5515 u50 50) u114 114),Z1182,Z1182⟩,⟨(R (R Z2131 u106 106) u107 107),(R Z6992 u28 28),(R (R Z2131 u106 106) u107 107),(R (R Z2131 u106 106) u107 107)⟩,Z3247⟩,⟨⟨Z609,Z4623,Z609,Z609⟩,⟨Z1556,(R (R Z5742 u50 50) u114 114),Z1556,Z1556⟩,⟨(R Z2453 u107 107),Z7302,(R Z2453 u107 107),(R Z2453 u107 107)⟩,Z3521⟩,⟨⟨Z762,(R (R Z5042 u50 50) u114 114),Z762,Z762⟩,⟨Z1751,Z6342,Z1751,Z1751⟩,⟨(R u117 Z2749 117),(R Z7522 u28 28),(R u117 Z2749 117),(R u117 Z2749 117)⟩,Z3718⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4115,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1070,(R (R (R Z5403 u50 50) u90 90) u114 114),Z1070,Z1070⟩,⟨Z1973,Z6908,Z1973,Z1973⟩,⟨(R u57 Z3031 57),Z7789,(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R u71 (R u68 Z365 68) 71),(R (R Z4400 u50 50) u114 114),(R u71 (R u68 Z365 68) 71),(R u71 (R u68 Z365 68) 71)⟩,⟨Z1235,(R (R Z5566 u50 50) u114 114),Z1235,Z1235⟩,⟨Z2295,Z7025,Z2295,Z2295⟩,(R Z3315 u120 120)⟩,⟨⟨Z647,(R (R Z4691 u50 50) u114 114),Z647,Z647⟩,⟨Z1595,(R (R (R Z5802 u50 50) u107 107) u114 114),Z1595,Z1595⟩,⟨Z2502,(R Z7339 u44 44),Z2502,Z2502⟩,Z3579⟩,⟨⟨(R u76 Z796 76),(R (R Z5241 u50 50) u114 114),(R u76 Z796 76),(R u76 Z796 76)⟩,⟨(R Z1814 u67 67),Z6471,(R Z1814 u67 67),(R Z1814 u67 67)⟩,⟨(R u126 (R u117 Z2807 117) 126),(R Z7589 u28 28),(R u126 (R u117 Z2807 117) 126),(R u126 (R u117 Z2807 117) 126)⟩,Z3763⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),Z4224,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1112,(R Z5438 u91 91),Z1112,Z1112⟩,⟨(R u71 Z2012 71),Z6934,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨Z3114,(R Z7845 u44 44),Z3114,Z3114⟩⟩,⟨⟨(R u65 Z431 65),Z4487,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u76 Z1439 76),(R (R Z5638 u50 50) u114 114),(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨(R Z2346 u125 125),Z7070,(R Z2346 u125 125),(R Z2346 u125 125)⟩,Z3382⟩,⟨⟨Z683,(R Z4961 u91 91),Z683,Z683⟩,⟨Z1641,(R Z5915 u28 28),Z1641,Z1641⟩,⟨Z2626,Z7390,Z2626,Z2626⟩,Z3620⟩,⟨⟨(R u65 Z840 65),(R (R Z5298 u50 50) u114 114),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u68 Z1851 68),(R Z6558 u28 28),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R Z2876 u120 120),(R Z7633 u28 28),(R Z2876 u120 120),(R Z2876 u120 120)⟩,Z3835⟩⟩,⟨⟨⟨Z294,(R (R Z4275 u90 90) u106 106),Z294,Z294⟩,⟨(R u7 Z1139 7),(R (R Z5474 u91 91) u107 107),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2061,Z6971,Z2061,Z2061⟩,(R u126 Z3202 126)⟩,⟨⟨(R u76 (R u68 Z577 68) 76),Z4551,(R u76 (R u68 Z577 68) 76),(R u76 (R u68 Z577 68) 76)⟩,⟨Z1490,(R (R Z5681 u50 50) u114 114),Z1490,Z1490⟩,⟨Z2413,Z7203,Z2413,Z2413⟩,Z3445⟩,⟨⟨(R u7 Z713 7),Z5007,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u1 Z1672 1),(R Z6195 u28 28),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u56 Z2672 56),Z7472,(R u56 Z2672 56),(R u56 Z2672 56)⟩,Z3674⟩,⟨⟨(R (R Z911 u84 84) u90 90),(R Z5332 u90 90),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R Z1897 u53 53),(R Z6638 u44 44),(R Z1897 u53 53),(R Z1897 u53 53)⟩,⟨(R u57 Z2938 57),Z7699,(R u57 Z2938 57),(R u57 Z2938 57)⟩,Z3876⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),Z4076,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1023,(R Z5372 u90 90),Z1023,Z1023⟩,⟨(R Z1948 u46 46),Z6705,(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨(R (R u121 Z2964 121) u125 125),(R Z7757 u28 28),(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩⟩,⟨⟨(R u71 (R Z333 u67 67) 71),(R Z4343 u91 91),(R u71 (R Z333 u67 67) 71),(R u71 (R Z333 u67 67) 71)⟩,⟨(R u56 (R u20 Z1195 20) 56),Z5524,(R u56 (R u20 Z1195 20) 56),(R u56 (R u20 Z1195 20) 56)⟩,⟨(R (R Z2162 u44 44) u46 46),(R Z6998 u28 28),(R (R Z2162 u44 44) u46 46),(R (R Z2162 u44 44) u46 46)⟩,Z3257⟩,⟨⟨Z625,Z4643,Z625,Z625⟩,⟨Z1564,(R (R (R Z5762 u50 50) u106 106) u114 114),Z1564,Z1564⟩,⟨(R (R (R Z2477 u44 44) u46 46) u64 64),Z7309,(R (R (R Z2477 u44 44) u46 46) u64 64),(R (R (R Z2477 u44 44) u46 46) u64 64)⟩,Z3531⟩,⟨⟨Z778,(R (R Z5193 u90 90) u91 91),Z778,Z778⟩,⟨(R (R Z1763 u106 106) u114 114),(R Z6386 u44 44),(R (R Z1763 u106 106) u114 114),(R (R Z1763 u106 106) u114 114)⟩,⟨(R u117 Z2761 117),(R Z7529 u28 28),(R u117 Z2761 117),(R u117 Z2761 117)⟩,Z3735⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4191 u90 90),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1082,(R Z5418 u91 91),Z1082,Z1082⟩,⟨Z1977,Z6918,Z1977,Z1977⟩,⟨(R u121 Z3045 121),Z7801,(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨(R u71 Z369 71),(R Z4431 u106 106),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R u121 Z1279 121),Z5580,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R Z2319 u46 46),(R Z7032 u44 44),(R Z2319 u46 46),(R Z2319 u46 46)⟩,Z3325⟩,⟨⟨Z652,(R (R Z4931 u50 50) u114 114),Z652,Z652⟩,⟨Z1603,(R Z5816 u107 107),Z1603,Z1603⟩,⟨Z2506,Z7348,Z2506,Z2506⟩,Z3594⟩,⟨⟨Z800,Z5247,Z800,Z800⟩,⟨Z1818,(R Z6495 u28 28),Z1818,Z1818⟩,⟨(R u56 Z2833 56),(R (R Z7593 u28 28) u44 44),(R u56 Z2833 56),(R u56 Z2833 56)⟩,Z3787⟩⟩,⟨⟨⟨Z262,(R (R Z4231 u50 50) u114 114),Z262,Z262⟩,⟨Z1118,(R (R Z5445 u91 91) u107 107),Z1118,Z1118⟩,⟨(R u71 Z2019 71),Z6944,(R u71 Z2019 71),(R u71 Z2019 71)⟩,Z3118⟩,⟨⟨Z459,Z4508,Z459,Z459⟩,⟨Z1464,Z5652,Z1464,Z1464⟩,⟨(R u126 Z2384 126),(R Z7097 u28 28),(R u126 Z2384 126),(R u126 Z2384 126)⟩,Z3388⟩,⟨⟨Z692,Z4979,Z692,Z692⟩,⟨Z1651,Z6081,Z1651,Z1651⟩,⟨Z2642,Z7400,Z2642,Z2642⟩,Z3642⟩,⟨⟨(R u65 Z849 65),(R (R Z5313 u90 90) u91 91),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u68 Z1857 68),(R Z6566 u28 28),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u56 Z2884 56),(R Z7649 u28 28),(R u56 Z2884 56),(R u56 Z2884 56)⟩,Z3858⟩⟩,⟨⟨⟨Z298,(R Z4284 u90 90),Z298,Z298⟩,⟨(R u7 Z1148 7),(R (R Z5480 u91 91) u107 107),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2074,Z6977,Z2074,Z2074⟩,(R u126 Z3206 126)⟩,⟨⟨(R u76 (R u68 Z581 68) 76),(R Z4564 u106 106),(R u76 (R u68 Z581 68) 76),(R u76 (R u68 Z581 68) 76)⟩,⟨(R Z1498 u125 125),Z5691,(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨Z2429,Z7245,Z2429,Z2429⟩,Z3454⟩,⟨⟨(R u7 Z723 7),(R Z5021 u107 107),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u65 Z1695 65),Z6226,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u56 (R u20 Z2684 20) 56),(R Z7484 u44 44),(R u56 (R u20 Z2684 20) 56),(R u56 (R u20 Z2684 20) 56)⟩,Z3689⟩,⟨⟨(R (R (R Z916 u84 84) u90 90) u114 114),(R Z5341 u90 90),(R (R (R Z916 u84 84) u90 90) u114 114),(R (R (R Z916 u84 84) u90 90) u114 114)⟩,⟨(R u117 Z1903 117),Z6647,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u57 Z2942 57),(R Z7728 u44 44),(R u57 Z2942 57),(R u57 Z2942 57)⟩,Z3880⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31681 ok31681)
