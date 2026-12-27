import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1_H2_R1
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
private def s22195 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 125351439925259) (lf 57349) (lf 57349)) (node (lf 1417261) (lf 1117015860944044084) (lf 1417261) (lf 1417261)) (node (lf 1008921229322190992) (lf 8781587009179482718228) (lf 1008921229322190992) (lf 1008921229322190992)) (lf 3227927)) (node (node (lf 81605370723245044590002182) (lf 85769021210652) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 34638576050203) (lf 105560230510656) (lf 34638576050203) (lf 34638576050203)) (node (lf 193520556818512) (lf 8781587015776552484896) (lf 193520556818512) (lf 193520556818512)) (lf 3473749)) (node (node (lf 1515681) (lf 112157300195368) (lf 1515681) (lf 1515681)) (node (lf 55530505150531) (lf 1035947767908483158) (lf 55530505150531) (lf 55530505150531)) (node (lf 8121032807) (lf 1044953874362597450) (lf 8121032807) (lf 8121032807)) (lf 774704900767711243)) (node (node (lf 53330676293661) (lf 981879282807242796) (lf 53330676293661) (lf 53330676293661)) (node (lf 120410416455883) (lf 1103509466014089296) (lf 120410416455883) (lf 120410416455883)) (lf 958517) (lf 864793392365174842))) (node (node (node (lf 4630618117) (lf 85769020833820) (lf 4630618117) (lf 4630618117)) (node (lf 516143) (lf 900822187169611834) (lf 516143) (lf 516143)) (node (lf 1531287650685190164) (lf 8781532967083465801750) (lf 1531287650685190164) (lf 1531287650685190164)) (lf 3457321)) (node (node (lf 270353) (lf 900814488306286632) (lf 270353) (lf 270353)) (node (lf 12685107373) (lf 109956934828104) (lf 12685107373) (lf 12685107373)) (node (lf 7181475939) (lf 1071957877524906022) (lf 7181475939) (lf 7181475939)) (lf 3408225)) (node (node (lf 120409073885339) (lf 1117012562409111592) (lf 120409073885339) (lf 120409073885339)) (node (lf 1026932878649893058) (lf 1117015860944126048) (lf 1026932878649893058) (lf 1026932878649893058)) (lf 128108541542600) (lf 9328558120)) (node (node (lf 123708011454621) (lf 9150611975841031946284) (lf 123708011454621) (lf 123708011454621)) (node (lf 114912724082885) (lf 828750301761896460) (lf 114912724082885) (lf 114912724082885)) (lf 1007723) (lf 105558888153099))) (node (node (node (lf 1646725) (lf 8412553052910864777244) (lf 1646725) (lf 1646725)) (node (lf 532521) (lf 981886980462428218) (lf 532521) (lf 532521)) (node (lf 122610379350219) (lf 7674566195271317061658) (lf 122610379350219) (lf 122610379350219)) (lf 3522875)) (node (node (lf 10403111059) (lf 123151745187880) (lf 10403111059) (lf 10403111059)) (node (lf 12819325103) (lf 8486529204579442917448) (lf 12819325103) (lf 12819325103)) (node (lf 128108474425509) (lf 1044942878038360132) (lf 128108474425509) (lf 128108474425509)) (lf 3359083)) (node (node (lf 1279039888305586188) (lf 981879282806980652) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 113263121064130) (lf 909811794976522266) (lf 113263121064130) (lf 113263121064130)) (lf 16040911023) (lf 9329000488)) (node (node (lf 15235113123) (lf 1026926274868150324) (lf 15235113123) (lf 15235113123)) (node (lf 5302214727) (lf 8781532961585907662860) (lf 5302214727) (lf 5302214727)) (lf 17181819102) (lf 981896874993221643))) (node (node (node (lf 81000833945388945089052676) (lf 8265042150715703230492) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 12819308711) (lf 8486403099391829803072) (lf 12819308711) (lf 12819308711)) (node (lf 14832738461) (lf 936849888300892192) (lf 14832738461) (lf 14832738461)) (lf 3490121)) (node (node (lf 1237139) (lf 1026926274868150312) (lf 1237139) (lf 1237139)) (node (lf 4765294659) (lf 1117004865827848268) (lf 4765294659) (lf 4765294659)) (node (lf 108203214782563847118798886) (lf 972888582937722942) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3449251)) (node (node (lf 4228128799) (lf 8043645201829859950636) (lf 4228128799) (lf 4228128799)) (node (lf 128107668906183) (lf 134703463465030) (lf 128107668906183) (lf 128107668906183)) (lf 1007667) (lf 109955995041803)) (node (node (lf 15503515811) (lf 5772050484) (lf 15503515811) (lf 15503515811)) (node (lf 6510223439) (lf 7674566191972782178324) (lf 6510223439) (lf 6510223439)) (lf 3449251) (lf 123151745466379)))) (node (node (node (node (lf 1204357) (lf 126450951569419) (lf 1204357) (lf 1204357)) (node (lf 1351104630041640972) (lf 7379562422871689527354) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 5839167571) (lf 7010456384819777716246) (lf 5839167571) (lf 5839167571)) (lf 3195163)) (node (node (lf 1695889) (lf 8486484144393913319452) (lf 1695889) (lf 1695889)) (node (lf 11585104749883086422042) (lf 981890278997311552) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 123710025212121) (lf 828755800930730020) (lf 123710025212121) (lf 123710025212121)) (lf 3424599)) (node (node (lf 972878685320429716) (lf 123151745450024) (lf 972878685320429716) (lf 972878685320429716)) (node (lf 55531042086981) (lf 1035953265466703958) (lf 55531042086981) (lf 55531042086981)) (lf 7047258185) (lf 864776894657298443)) (node (node (lf 10625756967207516225552) (lf 981879282807259180) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 981897982156300426) (lf 127557845344360) (lf 981897982156300426) (lf 981897982156300426)) (lf 8121147479) (lf 102260353220619))) (node (node (node (lf 1220741) (lf 774704903586414620) (lf 1220741) (lf 1220741)) (node (lf 11745452199) (lf 9150503897146556252218) (lf 11745452199) (lf 11745452199)) (node (lf 15101272265) (lf 8560199059796312801302) (lf 15101272265) (lf 15101272265)) (lf 3178801)) (node (node (lf 10805715085) (lf 981879282806915112) (lf 10805715085) (lf 10805715085)) (node (lf 12684992669) (lf 1117002666804412488) (lf 12684992669) (lf 12684992669)) (node (lf 15504023779) (lf 7674737340853250474026) (lf 15504023779) (lf 15504023779)) (lf 3514795)) (node (node (lf 6862900449933387776138) (lf 1117015860944044072) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 1026932878448541828) (lf 1103466580496564236) (lf 1026932878448541828) (lf 1026932878448541828)) (lf 13355992209000575549514) (lf 112159514787880)) (node (node (lf 8265006124671624773776) (lf 102260219002932) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 121509793849485) (lf 828753600296828940) (lf 121509793849485) (lf 121509793849485)) (lf 2105589) (lf 1116998268757737483))) (node (node (node (lf 106507) (lf 7527136358968959959068) (lf 106507) (lf 106507)) (node (lf 3959857203) (lf 1008908578226700346) (lf 3959857203) (lf 3959857203)) (node (lf 122610245001371) (lf 7453250302382673575962) (lf 122610245001371) (lf 122610245001371)) (lf 3506497)) (node (node (lf 1220629) (lf 136347495333928) (lf 1220629) (lf 1220629)) (node (lf 12819325087) (lf 9150620998433449492552) (lf 12819325087) (lf 12819325087)) (node (lf 128108474179749) (lf 936859785516154954) (lf 128108474179749) (lf 128108474179749)) (lf 3506539)) (node (node (lf 121506572230797) (lf 1116987273641361452) (lf 121506572230797) (lf 121506572230797)) (node (lf 126457663250626) (lf 134702523744288) (lf 126457663250626) (lf 126457663250626)) (lf 909393) (lf 94563637493771)) (node (node (lf 29140078370853) (lf 109956800512052) (lf 29140078370853) (lf 29140078370853)) (node (lf 7449862223) (lf 8560181039900245147660) (lf 7449862223) (lf 7449862223)) (lf 2105593) (lf 112157300195339))) (node (node (node (lf 112710479126669) (lf 918820091662532636) (lf 112710479126669) (lf 112710479126669)) (node (lf 12013854871) (lf 9150503900445091135552) (lf 12013854871) (lf 12013854871)) (node (lf 53332690001999) (lf 7305766425083811184672) (lf 53332690001999) (lf 53332690001999)) (lf 3440973)) (node (node (lf 14563860629) (lf 918844280247222312) (lf 14563860629) (lf 14563860629)) (node (lf 13356277955) (lf 136347495612500) (lf 13356277955) (lf 13356277955)) (node (lf 131407277777063) (lf 972886384317087812) (lf 131407277777063) (lf 131407277777063)) (lf 3187075)) (node (node (lf 6375596059) (lf 900814489111822380) (lf 6375596059) (lf 6375596059)) (node (lf 14027399365) (lf 16443441336) (lf 14027399365) (lf 14027399365)) (lf 111830139851395718072385586) (lf 5771788299)) (node (node (lf 7046766629) (lf 7114227764) (lf 7046766629) (lf 7046766629)) (node (lf 6510223377) (lf 882806691967041556) (lf 6510223377) (lf 6510223377)) (lf 3195149) (lf 136347495612427)))) (node (node (node (node (lf 1335435) (lf 774704900767809564) (lf 1335435) (lf 1335435)) (node (lf 1062952877763674276) (lf 8265006138411358617658) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 6107586579) (lf 828753600967917590) (lf 6107586579) (lf 6107586579)) (lf 3440925)) (node (node (lf 1433759) (lf 9150593952646429409308) (lf 1433759) (lf 1433759)) (node (lf 105015911211163) (lf 9150620994035402981440) (lf 105015911211163) (lf 105015911211163)) (node (lf 9445746397716005191888) (lf 855785095410728998) (lf 9445746397716005191888) (lf 9445746397716005191888)) (lf 3440987)) (node (node (lf 50031738707987) (lf 136347495596072) (lf 50031738707987) (lf 50031738707987)) (node (lf 97926681079912863791333380) (lf 136347495776342) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 8121032777) (lf 1008892084880637963)) (node (node (lf 12953329823) (lf 1116987273641639980) (lf 12953329823) (lf 12953329823)) (node (lf 44535388921925) (lf 972858892767887372) (lf 44535388921925) (lf 44535388921925)) (lf 1693419988264583272) (lf 102261695397899))) (node (node (node (lf 11074117765) (lf 774704904928591900) (lf 11074117765) (lf 11074117765)) (node (lf 16040452263) (lf 1035930175722389562) (lf 16040452263) (lf 16040452263)) (node (lf 1794139) (lf 1044953870872936470) (lf 1794139) (lf 1794139)) (lf 3473717)) (node (node (lf 14027071633) (lf 94565113888808) (lf 14027071633) (lf 14027071633)) (node (lf 35738356244511) (lf 109958277021768) (lf 35738356244511) (lf 35738356244511)) (node (lf 15504007331) (lf 8560199070791429079082) (lf 15504007331) (lf 15504007331)) (lf 3391845)) (node (node (lf 1286173) (lf 1117019159478976552) (lf 1286173) (lf 1286173)) (node (lf 47833655337027) (lf 134702523645972) (lf 47833655337027) (lf 47833655337027)) (lf 15906676941) (lf 119856096297000)) (node (node (lf 11208532131) (lf 1026922976333217844) (lf 11208532131) (lf 11208532131)) (node (lf 8707800064226900869260) (lf 882806691430170636) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 2007277) (lf 981894675969933323))) (node (node (node (lf 1155211) (lf 8265006121918684200988) (lf 1155211) (lf 1155211)) (node (lf 12550824099) (lf 9150620990736868098106) (lf 12550824099) (lf 12550824099)) (node (lf 999920078253801626) (lf 972881983451938842) (lf 999920078253801626) (lf 999920078253801626)) (lf 3195205)) (node (node (lf 10182836931262867980292) (lf 1008908577555300392) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 4362592289) (lf 1117004865827668044) (lf 4362592289) (lf 4362592289)) (node (lf 9003056068993060733092) (lf 1044949475108126800) (lf 9003056068993060733092) (lf 9003056068993060733092)) (lf 3457393)) (node (node (lf 6936696433977169445004) (lf 8043618180232095678508) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 57729796874311) (lf 134704671260708) (lf 57729796874311) (lf 57729796874311)) (lf 958547) (lf 1035922479140667403)) (node (node (lf 125905692565667) (lf 1026930672914726964) (lf 125905692565667) (lf 125905692565667)) (node (lf 16040730831) (lf 8781587004781436207116) (lf 16040730831) (lf 16040730831)) (lf 17249018049) (lf 123154631229524))) (node (node (node (lf 112711552835717) (lf 9150503880653881835548) (lf 112711552835717) (lf 112711552835717)) (node (lf 101167016493206) (lf 1026926274868314176) (lf 101167016493206) (lf 101167016493206)) (node (lf 123710025195679) (lf 8191237162221244547104) (lf 123710025195679) (lf 123710025195679)) (lf 3178833)) (node (node (lf 1515671) (lf 1008916274136809512) (lf 1515671) (lf 1515671)) (node (lf 13624729795) (lf 123152416637012) (lf 13624729795) (lf 13624729795)) (node (lf 1071984270166999238) (lf 1071975471724216388) (lf 1071984270166999238) (lf 1071984270166999238)) (lf 3416479)) (node (node (lf 12819112095) (lf 900814490588217388) (lf 12819112095) (lf 12819112095)) (node (lf 14564335817) (lf 134704671473726) (lf 14564335817) (lf 14564335817)) (lf 1859795) (lf 125351036878859)) (node (node (lf 58827831894059) (lf 126450683002932) (lf 58827831894059) (lf 58827831894059)) (node (lf 123709085573321) (lf 972881983049285652) (lf 123709085573321) (lf 123709085573321)) (lf 3162383) (lf 119853881704459)))) (node (node (node (node (lf 1597603) (lf 981870486713860124) (lf 1597603) (lf 1597603)) (node (lf 1062952877763625100) (lf 8043681238323460374586) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 46734814781461) (lf 936849887629803542) (lf 46734814781461) (lf 46734814781461)) (lf 3178785)) (node (node (lf 1187857) (lf 9150620974244193681436) (lf 1187857) (lf 1187857)) (node (lf 855787295844155546) (lf 8265060189303468556360) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 9445746397715736690848) (lf 936849888703545382) (lf 9445746397715736690848) (lf 9445746397715736690848)) (lf 3162463)) (node (node (lf 102815008792731) (lf 7114244136) (lf 102815008792731) (lf 102815008792731)) (node (lf 125907840344261) (lf 1026940568922259546) (lf 125907840344261) (lf 125907840344261)) (lf 128108608659657) (lf 1116978478823964700)) (node (node (lf 12953329821) (lf 8412724198492798189612) (lf 12953329821) (lf 12953329821)) (node (lf 1495239061920104516) (lf 828747003226963980) (lf 1495239061920104516) (lf 1495239061920104516)) (lf 1153058410180968664) (lf 900825483422728199))) (node (node (node (lf 13221798021) (lf 1116978477548339228) (lf 13221798021) (lf 13221798021)) (node (lf 4362444841) (lf 1035930175722405946) (lf 4362444841) (lf 4362444841)) (node (lf 12765696389844702937114) (lf 828750302701420570) (lf 12765696389844702937114) (lf 12765696389844702937114)) (lf 3391803)) (node (node (lf 1812127763) (lf 109955995041832) (lf 1812127763) (lf 1812127763)) (node (lf 12953575611) (lf 9150566955237920948296) (lf 12953575611) (lf 12953575611)) (node (lf 107598678058756990325784612) (lf 118760007991358) (lf 107598678058756990325784612) (lf 107598678058756990325784612)) (lf 3539301)) (node (node (lf 18143888187405) (lf 900814488306352172) (lf 18143888187405) (lf 18143888187405)) (node (lf 98531217785703672605851654) (lf 134704671146006) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 1957999) (lf 125353654517800)) (node (node (lf 11476983971) (lf 105558753935412) (lf 11476983971) (lf 11476983971)) (node (lf 5436465227) (lf 118759604977676) (lf 5436465227) (lf 5436465227)) (lf 1941693) (lf 1035937872303685643))) (node (node (node (lf 1155085) (lf 9150449837458353291292) (lf 1155085) (lf 1155085)) (node (lf 11363716796102272647188) (lf 900825484362317888) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 14832853197) (lf 1044953871141371930) (lf 14832853197) (lf 14832853197)) (lf 3260743)) (node (node (lf 1237015) (lf 900825483422728232) (lf 1237015) (lf 1237015)) (node (lf 9445602264933595545760) (lf 981896876067078220) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 61029942616135) (lf 7674737351848366751806) (lf 61029942616135) (lf 61029942616135)) (lf 3252619)) (node (node (lf 8117414155484147122316) (lf 9150422824656682041388) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 119310502125765) (lf 101166210834470) (lf 119310502125765) (lf 119310502125765)) (lf 974931) (lf 1116987274916986924)) (node (node (lf 1026915284114751620) (lf 112155958018100) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 14966972615) (lf 972862191839690772) (lf 14966972615) (lf 14966972615)) (lf 3260675) (lf 9329000532))) (node (node (node (lf 7527046280383705464964) (lf 981870486714236956) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 16711688377) (lf 981890277923536960) (lf 16711688377) (lf 16711688377)) (node (lf 14967070879) (lf 8191246169420499304480) (lf 14967070879) (lf 14967070879)) (lf 3342673)) (node (node (lf 14563942549) (lf 112155823800360) (lf 14563942549) (lf 14563942549)) (node (lf 15235375299) (lf 1117019159478976596) (lf 15235375299) (lf 15235375299)) (node (lf 1071983720075411622) (lf 1044953874094161990) (lf 1071983720075411622) (lf 1071983720075411622)) (lf 3539325)) (node (node (lf 14966579355) (lf 8412634126500250615852) (lf 14966579355) (lf 14966579355)) (node (lf 58829174317131) (lf 118760544362566) (lf 58829174317131) (lf 58829174317131)) (lf 2007157) (lf 9329000500)) (node (node (lf 6862972516324592599178) (lf 119853881704500) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 123709085524113) (lf 7674737328758622568468) (lf 123709085524113) (lf 123709085524113)) (lf 3326223) (lf 123154631311456))))) (node (node (node (node (node (lf 548883) (lf 1117018059967332359) (lf 548883) (lf 548883)) (node (lf 3020251173) (lf 1117018059967332404) (lf 3020251173) (lf 3020251173)) (node (lf 1008921229322158224) (lf 1044953870738718740) (lf 1008921229322158224) (lf 1008921229322158224)) (lf 3277079)) (node (node (lf 1187979) (lf 1116978477548617756) (lf 1187979) (lf 1187979)) (node (lf 11585104751532957909034) (lf 1116998268757917760) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 193520556818464) (lf 1044953871544025120) (lf 193520556818464) (lf 193520556818464)) (lf 3490133)) (node (node (lf 1777825) (lf 1117004865827602472) (lf 1777825) (lf 1777825)) (node (lf 46734412161093) (lf 1117012562409111638) (lf 46734412161093) (lf 46734412161093)) (node (lf 7047274569) (lf 1044953874765250640) (lf 7047274569) (lf 7047274569)) (lf 774704907143184412)) (node (node (lf 53330676293649) (lf 1008900880974118956) (lf 53330676293649) (lf 53330676293649)) (node (lf 120410282221763) (lf 134705074339934) (lf 120410282221763) (lf 120410282221763)) (lf 2040053) (lf 900822184887795723))) (node (node (node (lf 2483200005) (lf 1116978477548240924) (lf 2483200005) (lf 2483200005)) (node (lf 909359) (lf 9150485882748046737466) (lf 909359) (lf 909359)) (node (lf 52232641372183) (lf 972886381230080022) (lf 52232641372183) (lf 52232641372183)) (lf 3440941)) (node (node (lf 5436088337) (lf 918828887084204072) (lf 5436088337) (lf 5436088337)) (node (lf 12685107357) (lf 981894675970031688) (lf 12685107357) (lf 12685107357)) (node (lf 7181492323) (lf 118759605223466) (lf 7181492323) (lf 7181492323)) (lf 3440993)) (node (node (lf 102815008776339) (lf 1026943867054456872) (lf 102815008776339) (lf 102815008776339)) (node (lf 918844288368394372) (lf 9150621013826612281444) (lf 918844288368394372) (lf 918844288368394372)) (lf 136355080093896) (lf 102263909990440)) (node (node (lf 15100813457) (lf 1035922479409578028) (lf 15100813457) (lf 15100813457)) (node (lf 130306155323595) (lf 972865489837752332) (lf 130306155323595) (lf 130306155323595)) (lf 1007707) (lf 1026926274868150283))) (node (node (node (lf 1646737) (lf 837755299711893532) (lf 1646737) (lf 1646737)) (node (lf 532497) (lf 9150566947541339553850) (lf 532497) (lf 532497)) (node (lf 122610379350171) (lf 972865490777276442) (lf 122610379350171) (lf 122610379350171)) (lf 3309887)) (node (node (lf 14161207443) (lf 125351036878888) (lf 14161207443) (lf 14161207443)) (node (lf 12819325087) (lf 1026930673317609544) (lf 12819325087) (lf 12819325087)) (node (lf 125909316706469) (lf 936857586492899398) (lf 125909316706469) (lf 125909316706469)) (lf 3391851)) (node (node (lf 88521223397517) (lf 1008900880973856812) (lf 88521223397517) (lf 88521223397517)) (node (lf 1035941177416278210) (lf 909811795379175450) (lf 1035941177416278210) (lf 1035941177416278210)) (lf 131407076245678) (lf 136348770959400)) (node (node (lf 8338730055520019054755) (lf 105560230330420) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 6375989323) (lf 7453376395475658784780) (lf 6375989323) (lf 6375989323)) (lf 17181819070) (lf 1008918476045942860))) (node (node (node (lf 81000834017446539126980612) (lf 8412616103305648078876) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 12416508055) (lf 900825485704495168) (lf 12416508055) (lf 12416508055)) (node (lf 1826911) (lf 118759605141536) (lf 1826911) (lf 1826911)) (lf 3195211)) (node (node (lf 10805764245) (lf 1035933474257109032) (lf 10805764245) (lf 10805764245)) (node (lf 5033730115) (lf 123151745466452) (lf 5033730115) (lf 5033730115)) (node (lf 128108608643271) (lf 972891881472655422) (lf 128108608643271) (lf 128108608643271)) (lf 3473785)) (node (node (lf 6375612447) (lf 8412580083304722071596) (lf 6375612447) (lf 6375612447)) (node (lf 14564270279) (lf 114361558278224) (lf 14564270279) (lf 14564270279)) (lf 811091) (lf 112155286732811)) (node (node (lf 15503581351) (lf 119852807913524) (lf 15503581351) (lf 15503581351)) (node (lf 5436448841) (lf 972865490374623252) (lf 5436448841) (lf 5436448841)) (lf 3482023) (lf 126450683002891)))) (node (node (node (node (lf 1335429) (lf 1117019159478976523) (lf 1335429) (lf 1335429)) (node (lf 95119232770189) (lf 864793388674187322) (lf 95119232770189) (lf 95119232770189)) (node (lf 6107603027) (lf 8559982887014198624278) (lf 6107603027) (lf 6107603027)) (lf 3277083)) (node (node (lf 1302667) (lf 981870487788011548) (lf 1302667) (lf 1302667)) (node (lf 105016045559963) (lf 9150566950839874437184) (lf 105016045559963) (lf 105016045559963)) (node (lf 123710025212065) (lf 891813892295540772) (lf 123710025212065) (lf 123710025212065)) (lf 3490135)) (node (node (lf 1269787) (lf 125351037141032) (lf 1269787) (lf 1269787)) (node (lf 46734412128261) (lf 125351439925334) (lf 46734412128261) (lf 46734412128261)) (lf 7047258153) (lf 85767544340491)) (node (node (lf 10805829789) (lf 1008900880974135340) (lf 10805829789) (lf 10805829789)) (node (lf 981896882577490058) (lf 134706148081774) (lf 981896882577490058) (lf 981896882577490058)) (lf 7986798679) (lf 981886979388424203))) (node (node (node (lf 1351813) (lf 8264916049926136627228) (lf 1351813) (lf 1351813)) (node (lf 12819226795) (lf 102260353433658) (lf 12819226795) (lf 12819226795)) (node (lf 16711950553) (lf 972891878788300822) (lf 16711950553) (lf 16711950553)) (lf 3375413)) (node (node (lf 14026940557) (lf 1008900880973791272) (lf 14026940557) (lf 14026940557)) (node (lf 864795044787617948) (lf 981894675970048072) (lf 864795044787617948) (lf 864795044787617948)) (node (lf 15369789635) (lf 8560181056392919564330) (lf 15369789635) (lf 15369789635)) (lf 3539297)) (node (node (lf 8043492070650799079562) (lf 1035953265466703912) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 1026932878649892996) (lf 693631316683603980) (lf 1026932878649892996) (lf 1026932878649892996)) (lf 13355992209000575549482) (lf 5637472267)) (node (node (lf 1335331) (lf 102260353220660) (lf 1335331) (lf 1335331)) (node (lf 130305886871693) (lf 7453232280287582666764) (lf 130305886871693) (lf 130305886871693)) (lf 2105581) (lf 109956800512007))) (node (node (node (lf 221195) (lf 864776895999770652) (lf 221195) (lf 221195)) (node (lf 1532083) (lf 9150593969139103825978) (lf 1532083) (lf 1532083)) (node (lf 120410684874907) (lf 972870988335497242) (lf 120410684874907) (lf 120410684874907)) (lf 3522881)) (node (node (lf 46732801122323) (lf 900822184887795752) (lf 46732801122323) (lf 46732801122323)) (node (lf 1564847) (lf 1117002666804592712) (lf 1564847) (lf 1564847)) (node (lf 130307497435301) (lf 118760813297738) (lf 130307497435301) (lf 130307497435301)) (lf 3285391)) (node (node (lf 121506840682645) (lf 7379535393577343860780) (lf 121506840682645) (lf 121506840682645)) (node (lf 1646665) (lf 134704671227936) (lf 1646665) (lf 1646665)) (lf 860241) (lf 94567328825388)) (node (node (lf 55528357437477) (lf 109956934729780) (lf 55528357437477) (lf 55528357437477)) (node (lf 14027448523) (lf 8781541968785162420236) (lf 14027448523) (lf 14027448523)) (lf 2105569) (lf 5772050443))) (node (node (node (lf 112711552868493) (lf 8265060165114212745244) (lf 112711552868493) (lf 112711552868493)) (node (lf 12819161239) (lf 105558888316992) (lf 12819161239) (lf 12819161239)) (node (lf 12913153249393756454942) (lf 7674701306558673305632) (lf 12913153249393756454942) (lf 12913153249393756454942)) (lf 3457357)) (node (node (lf 1319063) (lf 109956800512040) (lf 1319063) (lf 1319063)) (node (lf 13624713411) (lf 1026940568519524436) (lf 13624713411) (lf 13624713411)) (node (lf 128108608413863) (lf 8781541999571487998020) (lf 128108608413863) (lf 128108608413863)) (lf 3219847)) (node (node (lf 4228112407) (lf 900814489246040108) (lf 4228112407) (lf 4228112407)) (node (lf 128107668906181) (lf 134705074077790) (lf 128107668906181) (lf 128107668906181)) (lf 2007267) (lf 119852807651339)) (node (node (lf 1333122667058085924) (lf 136347495596084) (lf 1333122667058085924) (lf 1333122667058085924)) (node (lf 101553310987325458780586000) (lf 891813891221798932) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (lf 3244301) (lf 1008926169741606923)))) (node (node (node (node (lf 1597579) (lf 85765396955164) (lf 1597579) (lf 1597579)) (node (lf 1062944631225090188) (lf 864793390150582330) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 14698569923) (lf 8560054944608236683286) (lf 14698569923) (lf 14698569923)) (lf 3473693)) (node (node (lf 1695903) (lf 8486529180390187106332) (lf 1695903) (lf 1695903)) (node (lf 102816351084699) (lf 1116998268758081600) (lf 102816351084699) (lf 102816351084699)) (node (lf 8302034753247350751392) (lf 882806693175001126) (lf 8302034753247350751392) (lf 8302034753247350751392)) (lf 3473755)) (node (node (lf 85231410240267290920763402) (lf 119852807929896) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 112713432342723) (lf 8486511200076538052698) (lf 112713432342723) (lf 112713432342723)) (lf 8121032745) (lf 1035913683047514123)) (node (node (lf 15100813471) (lf 8265123224305089069100) (lf 15100813471) (lf 15100813471)) (node (lf 44535388921869) (lf 8559964867118130970636) (lf 44535388921869) (lf 44535388921869)) (lf 206716307161204) (lf 102263910383674))) (node (node (node (lf 13221601413) (lf 9150359765465805717532) (lf 13221601413) (lf 13221601413)) (node (lf 16040583343) (lf 102261695610938) (lf 16040583343) (lf 16040583343)) (node (lf 52232909840411) (lf 1071975468637208598) (lf 52232909840411) (lf 52232909840411)) (lf 3506485)) (node (node (lf 1204243) (lf 1116987273641295912) (lf 1204243) (lf 1204243)) (node (lf 1432179870104141854) (lf 1117002666804428872) (lf 1432179870104141854) (lf 1432179870104141854)) (node (lf 1876069) (lf 972891880130478122) (lf 1876069) (lf 1876069)) (lf 3424613)) (node (node (lf 18143888236565) (lf 136347495776296) (lf 18143888236565) (lf 18143888236565)) (node (lf 47834058006599) (lf 134704671129620) (lf 47834058006599) (lf 47834058006599)) (lf 15906676909) (lf 123151745089547)) (node (node (lf 11476967587) (lf 102261695397940) (lf 11476967587) (lf 11476967587)) (node (lf 8707854109071898132620) (lf 891813890684928012) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 2007261) (lf 1026930672914726919))) (node (node (node (lf 1269899) (lf 8412580074508629049372) (lf 1269899) (lf 1269899)) (node (lf 12550824083) (lf 1116994970223198266) (lf 12550824083) (lf 12550824083)) (node (lf 990912328639266970) (lf 8560181047596826542106) (lf 990912328639266970) (lf 990912328639266970)) (lf 3162439)) (node (node (lf 10537312403) (lf 1026922976333217832) (lf 10537312403) (lf 10537312403)) (node (lf 175926223028256) (lf 1117004865827684428) (lf 175926223028256) (lf 175926223028256)) (node (lf 9003074083391570215076) (lf 127557845844072) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3482023)) (node (node (lf 8117288054694580748428) (lf 8264979109117012951084) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 57729796874309) (lf 118758262661156) (lf 57729796874309) (lf 57729796874309)) (lf 958515) (lf 94565113888779)) (node (node (lf 125905692565637) (lf 1035937872303685684) (lf 125905692565637) (lf 125905692565637)) (node (lf 13893198023) (lf 1044953870201847820) (lf 13893198023) (lf 13893198023)) (lf 17248821441) (lf 125351037141003))) (node (node (node (lf 112711552966797) (lf 85767679016988) (lf 112711552966797) (lf 112711552966797)) (node (lf 104465954029718) (lf 1035933474257272896) (lf 104465954029718) (lf 104465954029718)) (node (lf 15101321423) (lf 8781532972581023940640) (lf 15101321423) (lf 15101321423)) (lf 3211601)) (node (node (lf 1777815) (lf 1026930672914726952) (lf 1777815) (lf 1777815)) (node (lf 14161600707) (lf 1117015860944044116) (lf 14161600707) (lf 14161600707)) (node (lf 1071984270166999206) (lf 8560199086184591867974) (lf 1071984270166999206) (lf 1071984270166999206)) (lf 3441021)) (node (node (lf 14966595743) (lf 9150485875051465343020) (lf 14966595743) (lf 14966595743)) (node (lf 15638077641) (lf 936856482887630916) (lf 15638077641) (lf 15638077641)) (lf 1859763) (lf 125353654517812)) (node (node (lf 58827831861283) (lf 7114244148) (lf 58827831861283) (lf 58827831861283)) (node (lf 123709085556937) (lf 7305793440084505690132) (lf 123709085556937) (lf 123709085556937)) (lf 3211535) (lf 1117012562409111563)))) (node (node (node (node (lf 873787397950750852) (lf 1008892084880736284) (lf 873787397950750852) (lf 873787397950750852)) (node (lf 1433647) (lf 8265042167208377647162) (lf 1433647) (lf 1433647)) (node (lf 1531287650685304900) (lf 1044936278686892054) (lf 1531287650685304900) (lf 1531287650685304900)) (lf 3211553)) (node (node (lf 2214731789) (lf 1116978477548781596) (lf 2214731789) (lf 2214731789)) (node (lf 846779546229620890) (lf 8412634141893413404744) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 9445746396616225063072) (lf 118759605190694) (lf 9445746396616225063072) (lf 9445746396616225063072)) (lf 3211615)) (node (node (lf 120407194837147) (lf 136347495612456) (lf 120407194837147) (lf 120407194837147)) (node (lf 112713432342661) (lf 9150612001129799385178) (lf 112713432342661) (lf 112713432342661)) (lf 136904835915977) (lf 94560953106443)) (node (node (lf 15100813469) (lf 8486511174787770613804) (lf 15100813469) (lf 15100813469)) (node (lf 1495239061920104460) (lf 7453178237092054122508) (lf 1495239061920104460) (lf 1495239061920104460)) (lf 1153058410180968632) (lf 900825483422728203))) (node (node (node (lf 188423) (lf 837755298235498524) (lf 188423) (lf 188423)) (node (lf 368681) (lf 1116994970223034426) (lf 368681) (lf 368681)) (node (lf 12765696388194831515674) (lf 7010483408616565243930) (lf 12765696388194831515674) (lf 12765696388194831515674)) (lf 3440955)) (node (node (lf 10403094675) (lf 112155286732840) (lf 10403094675) (lf 10403094675)) (node (lf 12953575583) (lf 8412724213885960978504) (lf 12953575583) (lf 12953575583)) (node (lf 13134604253569890156580) (lf 909834889216999492) (lf 13134604253569890156580) (lf 13134604253569890156580)) (lf 3359079)) (node (node (lf 1279039888305635348) (lf 918828887084269612) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 98531217821735768226848774) (lf 1103475377529241626) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (lf 7449960551) (lf 126450682626059)) (node (node (lf 12013854883) (lf 105558888153140) (lf 12013854883) (lf 12013854883)) (node (lf 5436465223) (lf 1044936278015803404) (lf 5436465223) (lf 5436465223)) (lf 1810621) (lf 1035937874786959432))) (node (node (node (lf 42333143965709) (lf 7527172387765978988572) (lf 42333143965709) (lf 42333143965709)) (node (lf 1387172460461588500) (lf 8043681241621995257920) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 14832853149) (lf 828753601639006240) (lf 14832853149) (lf 14832853149)) (lf 3342663)) (node (node (lf 1252017190627065862) (lf 105558753935400) (lf 1252017190627065862) (lf 1252017190627065862)) (node (lf 1153027620231151776) (lf 9150566957436944203852) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 57731273252903) (lf 972886383914434622) (lf 57731273252903) (lf 57731273252903)) (lf 3375481)) (node (node (lf 8117414157133615890572) (lf 7379562415175108132908) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 128106595147973) (lf 134704671277094) (lf 128106595147973) (lf 128106595147973)) (lf 974899) (lf 102258474123275)) (node (node (lf 125355399856260) (lf 1026932871938015284) (lf 125355399856260) (lf 125355399856260)) (node (lf 16040714439) (lf 828750302298767380) (lf 16040714439) (lf 16040714439)) (lf 3285391) (lf 136347495596043))) (node (node (node (lf 385041) (lf 1008892084881113116) (lf 385041) (lf 385041)) (node (lf 2039993) (lf 1008911876090413120) (lf 2039993) (lf 2039993)) (node (lf 1008928926708908190) (lf 8781541979780278698016) (lf 1008928926708908190) (lf 1008928926708908190)) (lf 3375445)) (node (node (lf 1515669) (lf 981896874993221672) (lf 1515669) (lf 1515669)) (node (lf 8338874188302428700867) (lf 136347495776340) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 1908841) (lf 1071975471858434118) (lf 1908841) (lf 1908841)) (lf 3383707)) (node (node (lf 14966579351) (lf 918828889097732140) (lf 14966579351) (lf 14966579351)) (node (lf 58829979623499) (lf 1103509465343000646) (lf 58829979623499) (lf 58829979623499)) (lf 991349) (lf 136347495333899)) (node (node (lf 783720904639398026) (lf 1117012562409111604) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 1008921229322191048) (lf 972886381095862292) (lf 1008921229322191048) (lf 1008921229322191048)) (lf 3178773) (lf 1117015860944044039))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 1117018059967332363) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 3020251149) (lf 1117019159478976564) (lf 3020251149) (lf 3020251149)) (node (lf 1008921229187940496) (lf 1071975468502990868) (lf 1008921229187940496) (lf 1008921229187940496)) (lf 3293463)) (node (node (lf 1302673) (lf 8265123215508996046876) (lf 1302673) (lf 1302673)) (node (lf 11585104751532957909018) (lf 8265123235300205346880) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 1585320401457250336) (lf 1071975469308297248) (lf 1585320401457250336) (lf 1585320401457250336)) (lf 3539285)) (node (node (lf 14564139169) (lf 5772050472) (lf 14564139169) (lf 14564139169)) (node (lf 55530505183301) (lf 1035951066443415638) (lf 55530505183301) (lf 55530505183301)) (node (lf 7047274537) (lf 1071975472529522768) (lf 7047274537) (lf 7047274537)) (lf 85765396856843)) (node (node (lf 10625612834976808796176) (lf 94565114216492) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 8043708269824413548682) (lf 122060287205470) (lf 8043708269824413548682) (lf 8043708269824413548682)) (lf 2007269) (lf 918836583665713163))) (node (node (node (lf 4630683653) (lf 774704901304713244) (lf 4630683653) (lf 4630683653)) (node (lf 4228243499) (lf 8265060181606887161914) (lf 4228243499) (lf 4228243499)) (node (lf 12618104422856248672326) (lf 8560181045397803286550) (lf 12618104422856248672326) (lf 12618104422856248672326)) (lf 3457325)) (node (node (lf 663569) (lf 94563637493800) (lf 663569) (lf 663569)) (node (lf 12953559213) (lf 1026930672914825288) (lf 12953559213) (lf 12953559213)) (node (lf 7181459523) (lf 1044936280029069354) (lf 7181459523) (lf 7181459523)) (lf 3473761)) (node (node (lf 120409073901723) (lf 1035951066443415592) (lf 120409073901723) (lf 120409073901723)) (node (lf 8412634141899923931268) (lf 1117018059967381604) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 136355080077512) (lf 109960491499560)) (node (node (lf 15101075617) (lf 1116987273641803820) (lf 15101075617) (lf 15101075617)) (node (lf 114912724082829) (lf 8781370831999322030092) (lf 114912724082829) (lf 114912724082829)) (lf 1007675) (lf 1035933474257109003))) (node (node (node (lf 13422952580) (lf 9150422815860589019164) (lf 13422952580) (lf 13422952580)) (node (lf 11215908652483279650832) (lf 8412724206189379584058) (lf 11215908652483279650832) (lf 11215908652483279650832)) (node (lf 122610245066955) (lf 828753601236353050) (lf 122610245066955) (lf 122610245066955)) (lf 3350935)) (node (node (lf 12013756563) (lf 126450682724392) (lf 12013756563) (lf 12013756563)) (node (lf 1564859) (lf 9150611991234194735176) (lf 1564859) (lf 1564859)) (node (lf 130307766132933) (lf 118760544862278) (lf 130307766132933) (lf 130307766132933)) (lf 3441003)) (node (node (lf 103914386186389) (lf 1026915279751774252) (lf 103914386186389) (lf 103914386186389)) (node (lf 126457260597442) (lf 936833393143447578) (lf 126457260597442) (lf 126457260597442)) (lf 7449944145) (lf 94561490010123)) (node (node (lf 1351717) (lf 1116998268757737524) (lf 1351717) (lf 1351717)) (node (lf 6375989319) (lf 7674737324360576057356) (lf 6375989319) (lf 6375989319)) (lf 17181687998) (lf 1026932871938015243))) (node (node (node (lf 81000834017453136398098442) (lf 900805694495195164) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 12819259559) (lf 9150485886046581620800) (lf 12819259559) (lf 12819259559)) (node (lf 53332690034775) (lf 1044936279357980704) (lf 53332690034775) (lf 53332690034775)) (lf 3375437)) (node (node (lf 1237141) (lf 105560230330408) (lf 1237141) (lf 1237141)) (node (lf 6644342851) (lf 125351037157460) (lf 6644342851) (lf 6644342851)) (node (lf 128108608643239) (lf 1044953873557291070) (lf 128108608643239) (lf 128108608643239)) (lf 3506553)) (node (node (lf 2080595991) (lf 8486367059599694495788) (lf 2080595991) (lf 2080595991)) (node (lf 15638012103) (lf 134704134553680) (lf 15638012103) (lf 15638012103)) (lf 811059) (lf 5637570571)) (node (node (lf 126455515504802) (lf 125351037141044) (lf 126455515504802) (lf 126455515504802)) (node (lf 6510223437) (lf 8781370836397368541204) (lf 6510223437) (lf 6510223437)) (lf 3514795) (lf 126453166162006)))) (node (node (node (node (lf 1597573) (lf 136347495776267) (lf 1597573) (lf 1597573)) (node (lf 130303739125901) (lf 864793388808405050) (lf 130303739125901) (lf 130303739125901)) (node (lf 6107619411) (lf 7010483406417541988374) (lf 6107619411) (lf 6107619411)) (lf 3375389)) (node (node (lf 1433739) (lf 9150566931048665137180) (lf 1433739) (lf 1433739)) (node (lf 105015911276715) (lf 9150593972437638709312) (lf 105015911276715) (lf 105015911276715)) (node (lf 123710025179345) (lf 936849888569327652) (lf 123710025179345) (lf 123710025179345)) (lf 3359067)) (node (node (lf 50031738724379) (lf 126450682986536) (lf 50031738724379) (lf 50031738724379)) (node (lf 55530505150469) (lf 1117018059967332438) (lf 55530505150469) (lf 55530505150469)) (lf 66527500738633) (lf 85771235803164)) (node (node (lf 106113677910173) (lf 1035922479141011500) (lf 106113677910173) (lf 106113677910173)) (node (lf 981897982089117834) (lf 1103512766159634536) (lf 981897982089117834) (lf 981897982089117834)) (lf 2039929) (lf 1026922976333217803))) (node (node (node (lf 1613957) (lf 8412490002516081475612) (lf 1613957) (lf 1613957)) (node (lf 16040452267) (lf 981886979388637242) (lf 16040452267) (lf 16040452267)) (node (lf 16711885001) (lf 8560226081394077073430) (lf 16711885001) (lf 16711885001)) (lf 3391797)) (node (node (lf 1319057) (lf 1026915279751708712) (lf 1319057) (lf 1319057)) (node (lf 1564735) (lf 1008916274136924232) (lf 1564735) (lf 1564735)) (node (lf 15369789603) (lf 7674755355251759988778) (lf 15369789603) (lf 15369789603)) (lf 3309923)) (node (node (lf 8043618172539944263818) (lf 1117018059967332392) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 1630279) (lf 134702523580428) (lf 1630279) (lf 1630279)) (lf 13355992209000575352874) (lf 9328820264)) (node (node (lf 2885984291) (lf 981886979388424244) (lf 2885984291) (lf 2885984291)) (node (lf 8707854109071898132676) (lf 828755799320117260) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 2105565) (lf 109956800512011))) (node (node (node (lf 352267) (lf 864776896133988380) (lf 352267) (lf 352267)) (node (lf 1466531) (lf 1026922976736215098) (lf 1466531) (lf 1466531)) (node (lf 999920078253867210) (lf 8560054946807259938842) (lf 999920078253867210) (lf 999920078253867210)) (lf 3547567)) (node (node (lf 46732801187861) (lf 102260219002920) (lf 46732801187861) (lf 46732801187861)) (node (lf 1564831) (lf 1026932871938080844) (lf 1564831) (lf 1564831)) (node (lf 9003074085041039229124) (lf 1044946176573243466) (lf 9003074085041039229124) (lf 9003074085041039229124)) (lf 3375473)) (node (node (lf 103914654638221) (lf 837764094328520748) (lf 103914654638221) (lf 103914654638221)) (node (lf 44535120453701) (lf 134702523777060) (lf 44535120453701) (lf 44535120453701)) (lf 202317522337872) (lf 1008900880973791243)) (node (node (lf 55528894308389) (lf 981894675969933364) (lf 55528894308389) (lf 55528894308389)) (node (lf 14027448519) (lf 8781559983183671934988) (lf 14027448519) (lf 14027448519)) (lf 2105537) (lf 119852807913483))) (node (node (node (lf 95118293049477) (lf 8412634117704157593628) (lf 95118293049477) (lf 95118293049477)) (node (lf 104465954128038) (lf 981890277923520576) (lf 104465954128038) (lf 104465954128038)) (node (lf 12913148743045081579550) (lf 972881983854592032) (lf 12913148743045081579550) (lf 12913148743045081579550)) (lf 3490125)) (node (node (lf 12416458903) (lf 109956934729768) (lf 12416458903) (lf 12416458903)) (node (lf 14161584323) (lf 119853881704532) (lf 14161584323) (lf 14161584323)) (node (lf 131407143526567) (lf 972891881875308612) (lf 131407143526567) (lf 131407143526567)) (lf 3375485)) (node (node (lf 6375596055) (lf 8412616112101741101100) (lf 6375596055) (lf 6375596055)) (node (lf 14564270277) (lf 134705745166440) (lf 14564270277) (lf 14564270277)) (lf 2007251) (lf 119856096297012)) (node (node (lf 1400875) (lf 123151745466420) (lf 1400875) (lf 1400875)) (node (lf 114912858317001) (lf 936849887495585812) (lf 114912858317001) (lf 114912858317001)) (lf 3260685) (lf 1026940568519524363)))) (node (node (node (node (lf 1335443) (lf 864776894657396764) (lf 1335443) (lf 1335443)) (node (lf 1062952877763674252) (lf 9150449853951027707962) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 14698569875) (lf 882806692101259286) (lf 14698569875) (lf 14698569875)) (lf 3490077)) (node (node (lf 1695919) (lf 1026906484061798428) (lf 1695919) (lf 1695919)) (node (lf 855787295844221098) (lf 918844280918343752) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 9445746397716005191840) (lf 891813892429758502) (lf 9445746397716005191840) (lf 9445746397716005191840)) (lf 3490139)) (node (node (lf 85232590831888008332066826) (lf 125351037157416) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 125907571876035) (lf 1008926170412744794) (lf 125907571876035) (lf 125907571876035)) (lf 7047028777) (lf 85769020735499)) (node (node (lf 123708011454623) (lf 8412697176895033917484) (lf 123708011454623) (lf 123708011454623)) (node (lf 42336231399437) (lf 8781325796003048243212) (lf 42336231399437) (lf 42336231399437)) (lf 206716307144808) (lf 1116994970222805003))) (node (node (node (lf 11074183301) (lf 900805692213329948) (lf 11074183301) (lf 11074183301)) (node (lf 4362461229) (lf 1116994970223018042) (lf 4362461229) (lf 4362461229)) (node (lf 12765696389844703002698) (lf 8560289131788860375062) (lf 12765696389844703002698) (lf 12765696389844703002698)) (lf 3522869)) (node (node (lf 1543675923) (lf 102258474123304) (lf 1543675923) (lf 1543675923)) (node (lf 12953575611) (lf 8412697192288196706376) (lf 12953575611) (lf 12953575611)) (node (lf 13134604255219359170628) (lf 1044953872215113770) (lf 13134604255219359170628) (lf 13134604255219359170628)) (lf 3457381)) (node (node (lf 18143888236557) (lf 837764092583641132) (lf 18143888236557) (lf 18143888236557)) (node (lf 56630687899719) (lf 118757188919316) (lf 56630687899719) (lf 56630687899719)) (lf 15906480301) (lf 125351036780551)) (node (node (lf 12013838499) (lf 1116994970222805044) (lf 12013838499) (lf 12013838499)) (node (lf 8707854107422429315212) (lf 909828289194442764) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 2007229) (lf 1026930672914726923))) (node (node (node (lf 1400971) (lf 8486367050803601473564) (lf 1400971) (lf 1400971)) (node (lf 1387172460461703204) (lf 7527172407557188288576) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 999919527894007962) (lf 7674755346455666966554) (lf 999919527894007962) (lf 999919527894007962)) (lf 3211591)) (node (node (lf 10537312389) (lf 102261695397928) (lf 10537312389) (lf 10537312389)) (node (lf 869299194305118368) (lf 8265123241897275113548) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 9003074085041038983332) (lf 130856380727406) (lf 9003074085041038983332) (lf 9003074085041038983332)) (lf 3359091)) (node (node (lf 8117414157133615939732) (lf 8412553061706957799468) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 12101532530700077023300) (lf 101166210785318) (lf 12101532530700077023300) (lf 12101532530700077023300)) (lf 1007735) (lf 1116987273641295879)) (node (node (lf 94569074278532) (lf 109958276907060) (lf 94569074278532) (lf 94569074278532)) (node (lf 14966972619) (lf 8559964871516177481748) (lf 14966972619) (lf 14966972619)) (lf 3162371) (lf 126450682986507))) (node (node (node (lf 6346382602072256233604) (lf 85769021194268) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 104465551376534) (lf 105560230494272) (lf 104465551376534) (lf 104465551376534)) (node (lf 15101321375) (lf 7674737335355692335136) (lf 15101321375) (lf 15101321375)) (lf 3244369)) (node (node (lf 1319061) (lf 109958276907048) (lf 1319061) (lf 1319061)) (node (lf 15235342531) (lf 125351439925332) (lf 15235342531) (lf 15235342531)) (node (lf 1044962122311188646) (lf 972891882009526342) (lf 1044962122311188646) (lf 1044962122311188646)) (lf 3473789)) (node (node (lf 10671579287) (lf 8043699245025388494892) (lf 10671579287) (lf 10671579287)) (node (lf 15638143177) (lf 134704671522884) (lf 15638143177) (lf 15638143177)) (lf 1728691) (lf 126450682724363)) (node (node (lf 102816082665643) (lf 136347495612468) (lf 102816082665643) (lf 102816082665643)) (node (lf 114912724066449) (lf 972885281584218132) (lf 114912724066449) (lf 114912724066449)) (lf 3244303) (lf 1035951066443415563)))) (node (node (node (node (lf 1409392645) (lf 1026906483658653724) (lf 1409392645) (lf 1409392645)) (node (lf 385067) (lf 8412616119798322495546) (lf 385067) (lf 385067)) (node (lf 1531287650685304852) (lf 1071957876451164182) (lf 1531287650685304852) (lf 1531287650685304852)) (lf 3244321)) (node (node (lf 139277) (lf 837764092583575592) (lf 139277) (lf 139277)) (node (lf 855786745484361882) (lf 918844282260521032) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 1859683) (lf 999900283486847014) (lf 1859683) (lf 1859683)) (lf 3318163)) (node (node (lf 102814874558611) (lf 1008926169741606952) (lf 102814874558611) (lf 102814874558611)) (node (lf 125907571875973) (lf 1117012562409242714) (lf 125907571875973) (lf 125907571875973)) (lf 136904835899593) (lf 94567328481320)) (node (node (lf 106113677893777) (lf 1008900881645305900) (lf 106113677893777) (lf 106113677893777)) (node (lf 1495237412451287052) (lf 972862191302819852) (lf 1495237412451287052) (lf 1495237412451287052)) (lf 1153058410180837560) (lf 918839882200645643))) (node (node (node (lf 319495) (lf 837755298369716252) (lf 319495) (lf 319495)) (node (lf 4362444817) (lf 8265123232001670463546) (lf 4362444817) (lf 4362444817)) (node (lf 104576584825607806998102042) (lf 7231844337501482516506) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (lf 3473723)) (node (node (lf 12013707411) (lf 5771788328) (lf 12013707411) (lf 12013707411)) (node (lf 1581247) (lf 1008916274808094792) (lf 1581247) (lf 1581247)) (node (lf 13134604255219358924836) (lf 936856486981271620) (lf 13134604255219358924836) (lf 13134604255219358924836)) (lf 3457383)) (node (node (lf 1279039888305635340) (lf 94563637559340) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 127007486189767) (lf 765696607303057434) (lf 127007486189767) (lf 127007486189767)) (lf 7449960527) (lf 126453166161960)) (node (node (lf 15235080355) (lf 981890277923356724) (lf 15235080355) (lf 15235080355)) (node (lf 6376005711) (lf 8560145011103226118156) (lf 6376005711) (lf 6376005711)) (lf 1153055660864929980) (lf 109958276907019))) (node (node (node (lf 42333143932933) (lf 900805693153017884) (lf 42333143932933) (lf 42333143932933)) (node (lf 12819308723) (lf 8265042170506912530496) (lf 12819308723) (lf 12819308723)) (node (lf 15101305037) (lf 882806692772347936) (lf 15101305037) (lf 15101305037)) (lf 3408201)) (node (node (lf 10256777031044682629126) (lf 105558888153128) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 1153027620231119008) (lf 9150593979034708475980) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 61029808136231) (lf 8560181067388035842110) (lf 61029808136231) (lf 61029808136231)) (lf 3408249)) (node (node (lf 2214846491) (lf 864785692092792876) (lf 2214846491) (lf 2214846491)) (node (lf 13490512069) (lf 134703329247300) (lf 13490512069) (lf 13490512069)) (lf 1007715) (lf 105557411659787)) (node (node (lf 125355869642884) (lf 112157300195380) (lf 125355869642884) (lf 125355869642884)) (node (lf 16040845519) (lf 7231844334202947633172) (lf 16040845519) (lf 16040845519)) (lf 3293443) (lf 136348770959444))) (node (node (node (lf 385055) (lf 1026906483659030556) (lf 385055) (lf 385055)) (node (lf 16711688377) (lf 1026926274868330560) (lf 16711688377) (lf 16711688377)) (node (lf 1843297) (lf 972891879459389472) (lf 1843297) (lf 1843297)) (lf 3391829)) (node (node (lf 1777813) (lf 1026932871938015272) (lf 1777813) (lf 1777813)) (node (lf 1613893) (lf 1008926169741606998) (lf 1613893) (lf 1613893)) (node (lf 7047274597) (lf 8781695123058330501190) (lf 7047274597) (lf 7047274597)) (lf 85764591550475)) (node (node (lf 14966841503) (lf 9150503889449974857772) (lf 14966841503) (lf 14966841503)) (node (lf 99739700883462732043010058) (lf 118760812798026) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (lf 958565) (lf 136348770959412)) (node (node (lf 837765199746654346) (lf 1026943867054456884) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 8265082710607389065360) (lf 8781541973183208931348) (lf 8265082710607389065360) (lf 8265082710607389065360)) (lf 3162391) (lf 1117015860944044043))))) (node (node (node (node (node (lf 1138821) (lf 1117018061242564708) (lf 1138821) (lf 1138821)) (node (lf 3020201997) (lf 136347495776308) (lf 3020201997) (lf 3020201997)) (node (lf 1728595) (lf 5903651740395191353366) (lf 1728595) (lf 1728595)) (lf 3326231)) (node (node (lf 1433745) (lf 8412697168098940895260) (lf 1433745) (lf 1433745)) (node (lf 11585104751532957843482) (lf 8412697187890150195264) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 193520556703776) (lf 828753601907441700) (lf 193520556703776) (lf 193520556703776)) (lf 3359063)) (node (node (lf 1777849) (lf 119852807913512) (lf 1777849) (lf 1777849)) (node (lf 55531042054213) (lf 123152416637014) (lf 55531042054213) (lf 55531042054213)) (node (lf 8121032805) (lf 1044957173837004894) (lf 8121032805) (lf 8121032805)) (lf 837755296490422283)) (node (node (lf 10625756950164884652048) (lf 1116987273641623596) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 927853687049044106) (lf 134705745428584) (lf 927853687049044106) (lf 927853687049044106)) (lf 8121147495) (lf 102260219002891))) (node (node (node (lf 1155205) (lf 7379472334386467536924) (lf 1155205) (lf 1155205)) (node (lf 4228243495) (lf 918836585679126586) (lf 4228243495) (lf 4228243495)) (node (lf 136904298930377) (lf 8781541974282720559126) (lf 136904298930377) (lf 136904298930377)) (lf 3522861)) (node (node (lf 1187981) (lf 94563771711528) (lf 1187981) (lf 1187981)) (node (lf 12953559197) (lf 109958277005384) (lf 12953559197) (lf 12953559197)) (node (lf 106993846205060452603936802) (lf 972881984525680682) (lf 106993846205060452603936802) (lf 106993846205060452603936802)) (lf 3490145)) (node (node (lf 120409073868947) (lf 123152416636968) (lf 120409073868947) (lf 120409073868947)) (node (lf 1026930679425286276) (lf 134703731400778) (lf 1026930679425286276) (lf 1026930679425286276)) (lf 61030076604459) (lf 112155286634507)) (node (node (lf 123708011454609) (lf 900822184887795764) (lf 123708011454609) (lf 123708011454609)) (node (lf 112713566560397) (lf 828752500785184780) (lf 112713566560397) (lf 112713566560397)) (lf 25502367860) (lf 105560230330379))) (node (node (node (lf 1138699) (lf 7379562406379015110684) (lf 1138699) (lf 1138699)) (node (lf 1466419) (lf 8486511182484352008250) (lf 1466419) (lf 1466419)) (node (lf 122610245066907) (lf 828755800259641370) (lf 122610245066907) (lf 122610245066907)) (lf 3408193)) (node (node (lf 14161240211) (lf 7113965608) (lf 14161240211) (lf 14161240211)) (node (lf 12819325103) (lf 1035937872572366920) (lf 12819325103) (lf 12819325103)) (node (lf 130307766132901) (lf 1044943977549987910) (lf 130307766132901) (lf 130307766132901)) (lf 3457387)) (node (node (lf 103914386186381) (lf 94565113954348) (lf 103914386186381) (lf 103914386186381)) (node (lf 126457663258823) (lf 134704671178778) (lf 126457663258823) (lf 126457663258823)) (lf 909417) (lf 918828887084204043)) (node (node (lf 55528894275619) (lf 918844280247222324) (lf 55528894275619) (lf 55528894275619)) (node (lf 7449731143) (lf 972886380558991372) (lf 7449731143) (lf 7449731143)) (lf 15973728446) (lf 1035940071326973963))) (node (node (node (lf 95118293082253) (lf 9150485866255372320796) (lf 95118293082253) (lf 95118293082253)) (node (lf 12819259543) (lf 918839882871832640) (lf 12819259543) (lf 12819259543)) (node (lf 53332690034767) (lf 7231979448788838760480) (lf 53332690034767) (lf 53332690034767)) (lf 3391821)) (node (node (lf 12416376981) (lf 1116998268757737512) (lf 12416376981) (lf 12416376981)) (node (lf 5033746499) (lf 126450683002964) (lf 5033746499) (lf 5033746499)) (node (lf 131407277777095) (lf 1071975471321563198) (lf 131407277777095) (lf 131407277777095)) (lf 3539321)) (node (node (lf 4228112411) (lf 9150449846254446313516) (lf 4228112411) (lf 4228112411)) (node (lf 119311039013061) (lf 114361558327376) (lf 119311039013061) (lf 119311039013061)) (lf 679987) (lf 9328820276)) (node (node (lf 2751782949) (lf 126450682986548) (lf 2751782949) (lf 2751782949)) (node (lf 6510223433) (lf 828753600833699860) (lf 6510223433) (lf 6510223433)) (lf 3178765) (lf 7114244107)))) (node (node (node (node (lf 1204363) (lf 136348770959466) (lf 1204363) (lf 1204363)) (node (lf 846771849111306380) (lf 8043645209526441345082) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 6107586627) (lf 8560009908611962896406) (lf 6107586627) (lf 6107586627)) (lf 3391773)) (node (node (lf 1695883) (lf 1008892085552283676) (lf 1695883) (lf 1695883)) (node (lf 105015911276699) (lf 9150611986836148224064) (lf 105015911276699) (lf 105015911276699)) (node (lf 141302345490649) (lf 828755801064947750) (lf 141302345490649) (lf 141302345490649)) (lf 3391835)) (node (node (lf 50031738740763) (lf 7114227752) (lf 50031738740763) (lf 50031738740763)) (node (lf 55531042021381) (lf 126450951569494) (lf 55531042021381) (lf 55531042021381)) (lf 66527500738601) (lf 981870486713761803)) (node (node (lf 123705863954589) (lf 94565114232876) (lf 123705863954589) (lf 123705863954589)) (node (lf 1679437) (lf 828743704692031500) (lf 1679437) (lf 1679437)) (lf 1693419988264583272) (lf 1035930175722176523))) (node (node (node (lf 10000375941) (lf 8486276978811053899804) (lf 10000375941) (lf 10000375941)) (node (lf 12819226791) (lf 1026922976333430842) (lf 12819226791) (lf 12819226791)) (node (lf 136354476007624) (lf 8781587010278994346006) (lf 136354476007624) (lf 136354476007624)) (lf 3424565)) (node (node (lf 1712273) (lf 1035922479140667432) (lf 1712273) (lf 1712273)) (node (lf 35738356244527) (lf 1026930672914841672) (lf 35738356244527) (lf 35738356244527)) (node (lf 15504007363) (lf 972888581595545642) (lf 15504007363) (lf 15504007363)) (lf 3375461)) (node (node (lf 8043618172539877081226) (lf 126450951569448) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 43435608825923) (lf 134704671064076) (lf 43435608825923) (lf 43435608825923)) (lf 13355992207350703931434) (lf 9328836648)) (node (node (lf 6644080675) (lf 1008908577555300404) (lf 6644080675) (lf 6644080675)) (node (lf 8117504253868195217548) (lf 7453250294686092181516) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 2105533) (lf 109956934729735))) (node (node (node (lf 614411) (lf 8043645193033766928412) (lf 614411) (lf 614411)) (node (lf 1466515) (lf 9150611983537613340730) (lf 1466515) (lf 1466515)) (node (lf 999920078253867162) (lf 118759605092378) (lf 999920078253867162) (lf 999920078253867162)) (lf 3178821)) (node (node (lf 46732801122309) (lf 981886979388424232) (lf 46732801122309) (lf 46732801122309)) (node (lf 1581121) (lf 112157300260940) (lf 1581121) (lf 1581121)) (node (lf 9003074085041039229092) (lf 118761215950928) (lf 9003074085041039229092) (lf 9003074085041039229092)) (lf 3408241)) (node (node (lf 121506840682637) (lf 837764094462738476) (lf 121506840682637) (lf 121506840682637)) (node (lf 57729259987013) (lf 101166076616740) (lf 57729259987013) (lf 57729259987013)) (lf 958563) (lf 1026915279751708683)) (node (node (lf 55528894341157) (lf 1008916274136809524) (lf 55528894341157) (lf 55528894341157)) (node (lf 14966989007) (lf 972891878117212172) (lf 14966989007) (lf 14966989007)) (lf 17249018081) (lf 119856096297044))) (node (node (node (lf 112710479093893) (lf 918820093004709916) (lf 112710479093893) (lf 112710479093893)) (node (lf 104465954128022) (lf 1008911876090396736) (lf 104465954128022) (lf 104465954128022)) (node (lf 15101321435) (lf 972885282389524512) (lf 15101321435) (lf 15101321435)) (lf 3539277)) (node (node (lf 14563942551) (lf 981894675969933352) (lf 14563942551) (lf 14563942551)) (node (lf 15235326147) (lf 1117012562409111636) (lf 15235326147) (lf 15235326147)) (node (lf 131407143297191) (lf 1044953873959944260) (lf 131407143297191) (lf 131407143297191)) (lf 3391869)) (node (node (lf 10805829787) (lf 8486403088396713525292) (lf 10805829787) (lf 10805829787)) (node (lf 15638012101) (lf 134706147819630) (lf 15638012101) (lf 15638012101)) (lf 2007219) (lf 123154631229492)) (node (node (lf 58827831877675) (lf 125351037157428) (lf 58827831877675) (lf 58827831877675)) (node (lf 123709085573325) (lf 1044936278552674324) (lf 123709085573325) (lf 123709085573325)) (lf 3326221) (lf 1035947767908483083)))) (node (node (node (node (lf 1597587) (lf 900805692213231644) (lf 1597587) (lf 1597587)) (node (lf 8707709974640019669132) (lf 900822185693216826) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 119860928987282) (lf 891813891356016662) (lf 119860928987282) (lf 119860928987282)) (lf 3522845)) (node (node (lf 927837191354318986) (lf 9150611967044938924060) (lf 927837191354318986) (lf 927837191354318986)) (node (lf 855787295844221082) (lf 8043699260418551283784) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 9445746397716005126304) (lf 909828290939273254) (lf 9445746397716005126304) (lf 9445746397716005126304)) (lf 3539291)) (node (node (lf 85232590957989897410068490) (lf 126450683002920) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 125907840311491) (lf 9150593986731289870426) (lf 125907840311491) (lf 125907840311491)) (lf 136904835916005) (lf 1116978477548142603)) (node (node (lf 10805813393) (lf 9150566939844758159404) (lf 10805813393) (lf 10805813393)) (node (lf 44535388872717) (lf 6272586616372495335436) (lf 44535388872717) (lf 44535388872717)) (lf 136904835801273) (lf 1116994971498381370))) (node (node (node (lf 13221666949) (lf 1026906483658752028) (lf 13221666949) (lf 13221666949)) (node (lf 532527) (lf 1008908577555529786) (lf 532527) (lf 532527)) (node (lf 12765696389844703002650) (lf 8781695096670051434518) (lf 12765696389844703002650) (lf 12765696389844703002650)) (lf 3359035)) (node (node (lf 1812111379) (lf 105557411659816) (lf 1812111379) (lf 1812111379)) (node (lf 106115691405487) (lf 981894677043822664) (lf 106115691405487) (lf 106115691405487)) (node (lf 13134604255219359170596) (lf 1071975469979385898) (lf 13134604255219359170596) (lf 13134604255219359170596)) (lf 3506533)) (node (node (lf 15944730714125) (lf 864785690750517292) (lf 15944730714125) (lf 15944730714125)) (node (lf 98530627489893313900199942) (lf 134702523662358) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (lf 130307430383788) (lf 125351036780555)) (node (node (lf 15235063971) (lf 900825483422728244) (lf 15235063971) (lf 15235063971)) (node (lf 8707854109071898083468) (lf 936849886958714892) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 1941725) (lf 1026930675532202056))) (node (node (node (lf 1663115) (lf 864776897476165660) (lf 1663115) (lf 1663115)) (node (lf 1387172460461703188) (lf 900825484228100160) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 15101305051) (lf 972891879056736282) (lf 15101305051) (lf 15101305051)) (lf 3227975)) (node (node (lf 85771907383428) (lf 1116994970222805032) (lf 85771907383428) (lf 85771907383428)) (node (lf 1153027620231151800) (lf 8412697194487219961932) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 1892455) (lf 972885284402790462) (lf 1892455) (lf 1892455)) (lf 3391859)) (node (node (lf 8117414157133615939724) (lf 837764095804915756) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 1477237857751474246) (lf 134702523793446) (lf 1477237857751474246) (lf 1477237857751474246)) (lf 974947) (lf 1116987273641295883)) (node (node (lf 125355869642914) (lf 1117002666804314164) (lf 125355869642914) (lf 125355869642914)) (node (lf 16040714443) (lf 828747003763834900) (lf 16040714443) (lf 16040714443)) (lf 3195139) (lf 7114227723))) (node (node (node (lf 7526974222789667537028) (lf 1116978477548601372) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 1581241) (lf 1116998268757901376) (lf 1581241) (lf 1581241)) (node (lf 14967070927) (lf 972886381901168672) (lf 14967070927) (lf 14967070927)) (lf 3260753)) (node (node (lf 12416458901) (lf 1117002666804314152) (lf 12416458901) (lf 12416458901)) (node (lf 14161633475) (lf 1117018059967332436) (lf 14161633475) (lf 14161633475)) (node (lf 1071984270166769830) (lf 8560226107782356140102) (lf 1071984270166769830) (lf 1071984270166769830)) (lf 3506557)) (node (node (lf 12819095707) (lf 8265060173910305767468) (lf 12819095707) (lf 12819095707)) (node (lf 1663051) (lf 134704671539270) (lf 1663051) (lf 1663051)) (lf 134155586912434) (lf 7113965579)) (node (node (lf 102815948431523) (lf 1026940568519524404) (lf 102815948431523) (lf 102815948431523)) (node (lf 123709085556881) (lf 8781532965983954173972) (lf 123709085556881) (lf 123709085556881)) (lf 3260687) (lf 123152416636939)))) (node (node (node (node (lf 2483134469) (lf 1035913683047612444) (lf 2483134469) (lf 2483134469)) (node (lf 385063) (lf 8486403096093294919738) (lf 385063) (lf 385063)) (node (lf 12544308434414017740820) (lf 8560145016600784257046) (lf 12544308434414017740820) (lf 12544308434414017740820)) (lf 3277089)) (node (node (lf 5435957261) (lf 864785690750451752) (lf 5435957261) (lf 5435957261)) (node (lf 12953559227) (lf 9150503904843137646664) (lf 12953559227) (lf 12953559227)) (node (lf 6913040483) (lf 1044936279760633894) (lf 6913040483) (lf 6913040483)) (lf 3375457)) (node (node (lf 120407060603027) (lf 1026940568519524392) (lf 120407060603027) (lf 120407060603027)) (node (lf 125907840311429) (lf 9150612004428334268512) (lf 125907840311429) (lf 125907840311429)) (lf 136355080093924) (lf 3489988619)) (node (node (lf 123705863938193) (lf 9150593961442522431532) (lf 123705863938193) (lf 123705863938193)) (node (lf 1495239061920055308) (lf 8559982881516640485388) (lf 1495239061920055308) (lf 1495239061920055308)) (lf 1121530463204868280) (lf 105558753935371))) (node (node (node (lf 581639) (lf 8264979100320919928860) (lf 581639) (lf 581639)) (node (lf 532525) (lf 8412697184591615311930) (lf 532525) (lf 532525)) (node (lf 122610379350227) (lf 7305631313796454940698) (lf 122610379350227) (lf 122610379350227)) (lf 3506491)) (node (node (lf 14161191059) (lf 119852807651368) (lf 14161191059) (lf 14161191059)) (node (lf 12953575599) (lf 9150593976835685220424) (lf 12953575599) (lf 12953575599)) (node (lf 128108474425541) (lf 118760410644548) (lf 128108474425541) (lf 128108474425541)) (lf 3506535)) (node (node (lf 1279038238836817932) (lf 94563771777068) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 127007486173379) (lf 134702523695130) (lf 127007486173379) (lf 127007486173379)) (lf 16040911055) (lf 7113867275)) (node (node (lf 12013887651) (lf 1008911876090232884) (lf 12013887651) (lf 12013887651)) (node (lf 7449747535) (lf 972885281047347212) (lf 7449747535) (lf 7449747535)) (lf 16040845503) (lf 1117002668079775816))) (node (node (node (lf 80999653353768227677749252) (lf 8043681221830785957916) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 12416606375) (lf 8412616123096857378880) (lf 12416606375) (lf 12416606375)) (node (lf 15101304989) (lf 891813892027105312) (lf 15101304989) (lf 15101304989)) (lf 3457353)) (node (node (lf 10256777031044682629126) (lf 981890277923356712) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 1153027620096901280) (lf 9150611993433217990732) (lf 1153027620096901280) (lf 1153027620096901280)) (node (lf 108203214782563847118798918) (lf 7674755366246876266558) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3424633)) (node (node (lf 2214846487) (lf 864785692227010604) (lf 2214846487) (lf 2214846487)) (node (lf 14027399367) (lf 108864000139334) (lf 14027399367) (lf 14027399367)) (lf 1007699) (lf 109955995041799)) (node (node (lf 1368103) (lf 1117004865827602484) (lf 1368103) (lf 1368103)) (node (lf 1712209) (lf 7305631310497920057364) (lf 1712209) (lf 1712209)) (lf 3350935) (lf 119852807929867))) (node (node (node (lf 647215) (lf 1035913683047989276) (lf 647215) (lf 647215)) (node (lf 1531963) (lf 1035933474257289280) (lf 1531963) (lf 1531963)) (node (lf 53332689952801) (lf 8191291205416773091360) (lf 53332689952801) (lf 53332689952801)) (lf 3424597)) (node (node (lf 14564139157) (lf 1035940071326973992) (lf 14564139157) (lf 14564139157)) (node (lf 46734412128323) (lf 1026940568519524438) (lf 46734412128323) (lf 46734412128323)) (node (lf 57731273498665) (lf 8560226109981379395658) (lf 57731273498665) (lf 57731273498665)) (lf 85771235426332)) (node (node (lf 1318945) (lf 94563772039212) (lf 1318945) (lf 1318945)) (node (lf 99740291233317385788735498) (lf 134704671621200) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (lf 958549) (lf 864793387331960843)) (node (node (lf 837765199679471754) (lf 123152416636980) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 941365585509941392) (lf 972891878654083092) (lf 941365585509941392) (lf 941365585509941392)) (lf 3211543) (lf 1035953265466703883))))))
set_option maxRecDepth 524288 in
private def p22195 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xdd40224dad886211ea17ac2f505e615da6d5c2ef064536a61e783710805369e1de85f08d8717f436141138502059c0894d3982fa34e26d2c2e1066d186e2f4861a9b470bbc1934da184ce15da69cc2331a71367e1ec83469b3b0f641a044c1898215da6cdc249050536661cb80609afb00640ed43cd879a0d022ecc0dd1a8a1762699c6370dd91bee21180dc84270b8419c420f842616e410746f98ce20faa37bcd5d08691bd605c815d0de717ac300860a8de30ba419346eb8b4e192c16942ef85de0bb42bb46e98b9234ba370c6ef0d4e120236ac3650bed1b4e33686ee8d97003469945f9809217e2293c04f0a4d036e0af80da8d8f16946be452d8b4214b2297c5a10a5d14ae2d0852a8a531684294443d8b4610f221cc5a3087110d62d18434897315f425c44bb8afa12ea089c04b0225018e0248062822b012c08a41178096045a19cc03f0671017e024805e866f00fc19b433b807e0cea06ec03b01b90df6027837c80c30124030406580920192359c3e5073109662c0825884af160412b425b8b02096a210c57f0841107e2bf841e883b15fc20e42558b0209521bfc04f06fd0a0e2d282828877168c21d44378b4610da144c5a505110a1e2d28286850b169414245958af6165220dc57f083512f62be84bc896b15f425a44b78afa12da344c6e10d111aa637086b28ccf1bc436a464d8de2199a307c6f10c1d17c637485f08bab1ba42ea464b8c9a192a320c64d0c8118d632686348c4f193431346178c9a185a353c6a90d4d1a5635486948d171aa434546838d521a0a336c6a90cd9198635486608c2b1aa430a46c18da61b1a35ec6d30d7919ae369866a8cbf1b4c32f46b58da61ad22b4c6fb0ad11aee37d86c08d3b1bec35d44a78d3a129a30fc6cb0c3d194637586508b4f1be42d346ef8dee169a36ac6ef0b4d1ab637a85a68bbb1bcc2d345698daa15a2253c6ad094d00162ee80048bb3176400245d58baa00126bcc0b9007635e26c0c5811b0119e62d186789aaf01546ab4d558b063552692c0af1a490e1602b838480f3014403c44cf8b0a133a1c3c057070d0e2e02b838a83ff01540ff41f980aa07e20fdc05503f516662c1859880ef014403b407580a201d2266c585099913562c284d489a3161426844d38b0a134a2cdc5830b35167e2c1859e9a1f014c687412b80a604aa094c053025134f61788d3c9a6302bc69846438b9616f2312c5310b79054e369862482a3054c2dd815085bb1a7432142d585ba16bc16a40db816a036a6cbc1b103b507660d881d89a2f015468b45f780560112040c5f70101365607882749b2710a424d45f98bf2018a6c8c19905bd363e16881848a4f0b9c2934d8d8caa198e37586628713015c1c4438d80ae0e3269dc2d1108d149e293837e8be317c404046d78de21b5c2b445d7800a020469d85d68cb706cc10a46458c8a196a2fcc5f9010117ce2f980808cf3103423284368c43188437146398de218e22f7c6790c8a17ba6c5c2e9068116462c88d898b4e1b7437886ee8c431b4c31045e58bca1a0a202c4050905361e42180cd14651a3e378868e8dbf1b8436f467d8de219f26c2c5810492095a6c1c1a105b5360612482549aff06c40ea4d7d8b0209246be460b8076036a06fc03b0102182c06f4d7d84aa06f414246378df618da68cc58104aa18b42c845e98dd617a236cc5690b4e346436a45f98be21ba42f345df8cb602042ef85f88beb17d404046578db2195a698c02b1a6135ee02b83cb012d176e2ed80808c031b64300460b8c021b642fa45db8bb617da2fec6e90bf9180e365860a8bb7176c30180da9af3059406d4d778a32076a304c6eb0c11194e37486529a771bac2f946c38c32061a096c0530259077602a81dc8c53015c69d41fd8de21b0a0eec22b03f9075e0eb800b03b904be02980c1025d091612280810c521ba42f84d75845e1b460d881e48bc7178c3684d73801a00640ea4d29805a34a2376c6ed0b4d358e029812e837b358c31b41bb837606f42bb45e58bca1b926b8c10d027518b636e85e18de218b22c9c5930bc21bcc2bd85a68b2716242bd86df0b2535be2bf8409083935b62c583350849359e2d384851ace1bba2cec5830ba209e42ce4d6b836a006a351c4830afe1024351867f083935a633e8d678de21a826b2c18105a5358e37d862a8c5f095c0dbc5a7036e18ba6b0c57b0b25357e308867f8dc219fa346c68d0df618326aec6fb0d191a1e37d86869ab718446acc6e10c5d355e11481fa880b1b7c37086a287f70fec04484049aab17242cd4d538afe102420d4d518012005c1914d4f85720a5a6a6c2a10535352e042808908f535262e68d47854a16f26a2c6cb0c05350e27185769a8315f425e8d3f8b4e1acc0dbc6e10de506d60da81b70aed34f61e983409a770f541c64d3987ba025a69bc45d076534d60b9847a9a67005c06b46998dd21a62698c373008934be2c1859c9a5b0f3c2014d2b86de0112692c3cd1a4934a605783690089349e1e6835f068134961af84029a47118415485bc9a4311842de4d1f8b460dec68ec4351a37169c3468d198df61bb268bc22d03f934562d1837b0a591ac637886b09a2711742de43f98b460dec21d43f187e20fe404b4d118af616242c94d0f818e04aa686c5a308ca103421a458f8af6163a685c3e307ce2b72684c33506a9) (ReplayFast.packedGroup 6 0x12d2721c5590ab6390a73fc45f092d39f615e8e3e9b0716e42d58d8289770c1c5a344198ac6106425d4e7b8b7216dc0ab8155005e01e2737c4a91cdd0cae250832b0a511b4e36986b29cf314ec25185289cef0aa429a8073042939d618a831d0035395e2c08e568e7b144c280873c9ce316047384e738ba2166a738c5dd1ab20952737c519099939b615685c28e331df406687189cd7081c5d646d9893e15f436c4e6980ae014c22d84509ccf0f943704e659c1e120a731c1a505bd3986341841a97b711841d94bd797b62f5c09a8b8e9ca7115c7294e5f84ae397631a86e71ac1396e25b8e598d6a18c2726c2a700a2014c72647398a26141c39c4deb9bd6169a72bc1b71b0139462bd8e509cab128425b4e5380ae014c23784509ca33624727c5130b1d393622f81a102ad392e1bd85289c93142c25b4e4786f610d2722c40b0839390e20e8e4184ae1a1631a86849c7f17342e24e3d8d5a178c2a64e3b979a085a71cc6ad0d6a12d271bc6c10a5538d6003801103b538ce3a8852a9b1b169433344a78b4a3632002c4a7000938c620183b29c5f09243174e2d83320b62715c05100a6117c0cd81568bcb179420e46c98d921772714cdc90835389e2bd858f0dba389635886670aba12da5d1c1371745388e11481b903c936360f786ed0c6e0a0a0dfc1bf038215da1bfcd8d06fd388602783c30be1387e0b880969c3b05cc04b4e1b87b60d1a70cc40b086d368e01c8da29c2f178c3714e1587260182709c43306f9180e30185ed00c138462058d1e9c1f1a9c3774e0d88b60562705c0c51ac5382626481da9c0f00e400d4e058b961702701c4af0aed38061e384d9067137fe04a808903ca002c0224dfd856a092c14a4dfb88c201cc0ad4df9892a125c21483fe9beb37d4464850b140537d62898507118537ce24f84b69be317442de4def8c1e1a826f6c27d1a5d37ae30b813e865712d435486c486430c84006832a9bc702ac03c4ddb80660e9c6eac2eb0645372634186ee968f19f435884b50ac6106a59fc30907392cee22c8073165304840ac480b8dda1aec29648098d5a1b0429747ff8ae2133c266803905da0c8a3fac63b1ab236123e3c7c708391f5622d87d48fdf185437747e38d4212023eac121089d1f1e34187b98dca35823bac04b009e373420586910d9319fc20e4427895a12ac00d41539012054c2d085c9101615ec027804d0dda199c35d86dd0a5e155c6b041539012109c34986c102a61fd436487ef08de013c026852d0e2714e42e046c98b4637cc2134579809e0134296419f854216f20c7c19f031e025a21ec40d0879109e0a987f50af2013c024804d0e261fbc23787750f8e1f8c2e285c1046614e440485430a5a0f4436286c909221b7c336839b07c61ee42138d1110151e96066813e8eeb054c3fa846f0b82054c3fa846f0eea11341c085430f1f08cc2e2477582a61fd423785c50b8208cc3ba83810a851dd60a987f508de17142e082330a72101c3ea804f009a20242a1852d07a21b14360867f08360bf46f183ac8ea31b0435647138096013c6f645798096013c22b8ded0fdd154e15682d2888318dc30641539bb6012c024804d0882154c3f787ff0f4a37ac3c781530b7a15b42bc85830ade202c39d8dd30e260484594844f16760a5c59f8b4708f211dc1158dc901fe055239dc6110c2e1b7c309c5a70aaa35820a9c049009a375415086130ea21dd40a9820903921cea6f5cdeb0b4a012c0268dee8fff012c02687ff0f1e16943ba8581164d37be3ba8b278dda092431b82888fff376c22085530fde013c14f82b90b7a17142bc85830ade16144058d4f0ffe1f8c22485890a0e2c9c2c845538882376c2a987130b46012c0278def0b7a15e437687d51aba37326f7c5a30096013c6f78df3087537be025804d0aa2159c37685a70c6e185c1448dd30f1e0a7c3d245538b4611046ed804b009e154c6f6cdcd0fa9154e025804d0d2e357432086ed0aa615e414485bd05461e3a220c4411be21c4a220c4410f4a012c0278dd30c26183430b866b1aba37bc3f785a3087615442d344418096013c6f6878f057217142318df50fde116422184410f8e2d0c5a08df78da6379a6fac04b009e168c21c8df38d2a37ac3774df18096013c22d84610faa1fbc3e38dcd1bce19ac3494ded8b4a012c027804d1bda0a1c14482ad0aa6171435686ed08c619ac6ae84390fde37be6f384590f8d37b632085a71bd715fc3ea4de984920a226f2c1b303f5376e6ed8de51bce1f1c29888091b9e1ffa6f3c04f009237626f2c04f009a19ac40485a10a5e153c3564dcf809e01346e74ddb809e012436486c10cda376c6f1c53110121ffc2d0857d0d5937862e285c3052a08b41ee85429bbf1b7c3624ddd9b1235826edc7c71bb30f941cd4dd782fe0b6a6e9c04b0092374a6eac04b00920a8c3898dd3830204f26e8c6790d221b7c6b04dcf894214ba6e6c40b0875372e33586129b93014405480969b8f00240ea435985d20d641a0461b830a186c02f4dc58bd219526e1c01d0076026c6df80db1b8317f42f34dbf8272017a5e6c58503b52f0e22f815a89bb2f3426e8bc29b7b009c03b4dbb87a2150a6dcc175018204a26dbc535076936d62238d0e893310a4249c4990b5a124a695c02d1a5536ce04f8021072e018a6d8c129025a031c2264daf8056)) (q (ReplayFast.packedGroup 6 0x19f47614f218ace1072342c68508393c7e05884029d7f3afc2ca4e3f857238fa78ec6df0b293c6e2838d889e331b742ca4ec98cce177436e8d591d92163a78bc49f09fa38e276bced708393b4e28b8ed29e2b372420f4f139ab2096a788c0cd11153c3e0e689329e0b10247824f0d801a076a6f8c5831be13c2e19a84de9e1303346b74f07860e354a770c0cd03023b846b74f05819a1f1a781c31909a51f1e2c487c69e030c6c1db4eff863e074c2694efd9ab2095a77dc57b0afe27aa77cc1cd0a163502404c5a110113bde2aa86669deb1b742c74ef386da042276fc0cd08423b5e342825a9d2f15f474b4229830204ea0dcc1b9045207fa76ac0bb01ad3a5e2d08e969d871074753c56704ad2c9e2d28b269d2f12844044deb8afe03346f54e958b12377273dc5a50b4226ca724c1811c1d38ee22f8e948e7715ec39d47b981421ee26e5c5b11c7536fe0568ea69b7b007c76a4d99813e36626dac01d1b7d2cee1518b3a8a4f0f04293466588b61992171c3b905c52d160bc8ede967b007476b4b2b88c23b0a405c4fd1be5036e01d80da8f8b0a7c6a7479d8b9a3bca3c2c1791b7916662e485988e9f009c74b46a582f236d2337c5c90b8519a62b1843a8ccb048422846238242113c2ba829a8a5b012c0268de8890b0f741168096873b0f641ac413d8cca1e143a7866b0cde185c311804b009e118c09e866908721fc43ce871510161a9423186230a5a0e3c2c0804b00920f9424286ad02fe2cf41ce8b2b1cf602ac5a2479d8c46012c024813f019a1f5a3bbc3e509011d3e311804b009e118c09e866908721fc4724852c8cd3188c29685b70b56012c02780490d261a5c33586171bce0e6c3fb83df0cd2126c0bf81a10eed0e76311852d024211bc3ce8de70fed04f61ce87c50c4614b438a813d0b461fc42378dca827b188c29685810b6e16ac025804f0092169c35686170cd604f46e9839b02fe1fdc1ef866909350e76311852d0b02013c0248ef50e9e2cf4356866b073a0c243eb4b3d8096012402685a30b4a1fc43c88121167a08345954ef58f8a188c11f87529c93379c405c46f0fed1f1631187a68f0b19943c2880b0f8a188c29685b70b56013c024879d1bce0e6c3fb83df0cd212423cec66b0f39202e311852d0e2a1e9c4058dcb8fee379c6e58dd2901714b42db85ab0096013c0248669092212541ef817f0736372c09e47c58a5a0e3c2db85ab0f8a0484227845108260e1c1eb85c08f8b188c2c0804b009e1fc42d186ef0d2a1ef66e687d68f0b1994311852d0b561e143fb8de70cd61e7415c85c48f4716042d286ac8f3b160435685a50f211e1633285b70b5619a40d284948eef04f438a4209839e0822334c6230a5a1f5c33484290f7919a6027804907c60c0c1cd86690cfe354c3f347518ea61d3e29988008e8f068473f46238c4614b2393c5170b360984279471f8b021d42311c5a10b02013c026880b009e01242a486ad0cd60e6a296c5810b56013c02686230a6614c43e487470b421d44296852f0a7215942e182ad047e1e74253871e8c47188c2c085ab0f8a14d43a788010b4208fc3d187510b42012c027804d0a5a14bc29c85650dda18dc2e1828905721e32311c6230eee14d43e48dcf09421b1435487450e4d188e0268049039e08243118d590c4e160412a85610b4d1dde3a98dcf09421b1435487450e351d8e125826c8e8b0734724471f85721e12332c6650ec614d438f46658eee1d143b8804f00920e6c33286bb1de91dde3a287710a9215f4027804d0eee168440547458a661c7e3a2823b0e3d3bd66e787769de70af42e14ef1802a00240ed4eef9bbe3582776c57504e135fe0158d7e9887172c2e24ba3806a035a5cecb9d1746310a74ec5091d393bae25484f093a3274455280cd10c53ba674e8ac50a2623ca74ec5150a2224b26dec0c71d39355e0538dbc85c70b8c1c8837c8687139c1a1482d8372355a412c0c70896358a409c8131dd220940e6882c9dd307240e588369027204440e81cf10253b9e0cc82a70b9a0b62772c46102b536266c485948f7304e43dc4ee38816106a770c67d0d42121a707ce0f090d3b7e224812a81bf057c05080de8c37026c30d4edd882e15da5cec13902662e7276dc57304e11bce00e80b502be1bcc76b46fb82da1bea3dcc20700bd05360a685bc8d1711641d94425884a1a2c3dc4ed98bd2017a76bc1390136018270bc5951c2e153276ac20700c53b4e25484cc9da30a8c0954ecf8c6a096a766c181090d18b62c7862d04ad3b2e090824b052d397672e8d849d93156c12b4ec78952133a762c5250a4612a42694ec38a6a01cc1db4ec185ce0df275fc6dd0bc2095275ec1cd1b013aee13d8d549d5f0a8c7574d6d881235b275cc5331a913ade13c8e729d6b14cc2de4eb384f61ba2758ce5904a937ee1548dfa9d5f116c09081549d5b0ae414f82da9d57116c2de4ea9895213d234fcd6d09021a1c34f4e3b8b6a38ea753c045000e064c04b4ea583fe07ec751c24b1d430a8414b434387b60d0a74fc2eb07093a762238d629a430a8c6904e9b82ca02e406e4e9985f215da74bc0a700893a56154815717863a4e05d8d629d230f5c17c83869d1f063c73f4e8d8d5a1b042944e8b8d821a4a744c6bb0c5537f614f8dfc9d0f1a3409e4e858b0e163a6a3c5d31a8d3a0e1838e818942) (q (ReplayFast.packedGroup 6 0x421601c84cc9b3300846cc508382ee358a6e3c0151b8d4206175801a81bb02d406e507f845607fa77dc5811df541f611781e4a0f70e0c1d64f859cc23e1457750798236113a83bd06f0aed41d612484a6a0e707246c0507184e2030c2bb506f849a093c00d43fd879e0ff2836c23103c941ae2ac841aa0d3046c0c58154a0cf03f40a84cb980e62f6a593c581164d318e65c82d118c5419612088c09e77117c79d5063817a02fc2bb4f39832e3ce2830c15701f205626dbc4611b6d417e13d826ca0bb019c0ab505b831e025c0338e3a952f0f9c1f28a96a0b3271412088c8a0af104c1c34e5b839e396a82ac12108a5414e248849b08e6063a828c50913ad413e2508528a09b16242c8504b8816102453c504986124122785c53b1e1541162e981a105464112807d00f0dd937b62e7842b1bd9046615182c902320a5a824c307153d411e1848307152d3e262058f88a08b0ae416d4e61881639827e7c2c71f9e0a521f7c3f707de025a745ce8b07f13f2e2d08fcaa087048414b471388c61c4a80ec57b0546400c58c901d1d2a2c2a80ecb190af60b147dd8fb7021607b474a8ddd0aae156480e8afea06b17bc1f5501da03a1bb434a86bb086e41042954f558afa1bb47aa86bb040640d2820c4630a72171a7e6c9ed0b423a527cdc2a3058a3f340788f9aa07f15f478d4fc5a01e18aa54ccfc5012d1bde184830715311abe37b86ae9f37092c7cd8762a07b17242e2903108f540ee0378ee4a0731aa44054f95839a3e5281bc10b02a9383e1f28e0ea06b1284295503384f634ba69fc5a11a7d3ac67588e549633168c2d08b189c6f1ab42508e36a0631724337902f87ba1712816c3d508f50fd61eb8e9907190fb61f683f4a0573a2c294502986f60e627bac57d1ee9409e2328482a04b0bd41a450238afa3d52810cf2d0979407e18486b6a03b16843774dd18b123742393c4a90e4d406e29c84631f4d40661ee847aa02f08fc11d88daa02b09044ad5013847e08ec46f501187aa0e22807cd5d086d2b662d185a115b140361568f4291530904454500b847e2602804cff3006605627e3c3031c511b3673a84cc8d3b098414a44d1863a134211ec69d0d9908d600c8fc6810308f411a8080a00f09ec2cd500584762322801c12105463eea800c3031aa53ffe23184809ed3118c7b44ffd847e2a2a7fdc4a909a13fe623185c49fef118c21a4ff59a3638627f9c15502b202a403c4ff188160fe27f7c00b00320c8a7f6cdfd105a3e2a7f5c585095215da7f4c6130c6a09542b0855b1bb93f9e2b082549fcb168c2d08aec9c63014402b8083011e38c27e3c015082e3f1a128c25105293f8e1c48fe187aa0f5c7d34fdf894614ec29549f98b4616844fc4fdd82e205527edc5110a2622e27ecc51113a936262bd8d889faf0a5c14c805504a1094e029805505310946128825300353f56029805102b118be2c0862e9fa7168c2d08b1c9fa30dec3f146138dce184a7a7cf4f07693f3e11685c29f9b092c1628f9b04e93f2e3768d5d07f13f2617583869f8f161412884ad0aed1f8e23287e31a193f160ce82da9f170ad47c54fc3839209527e0c4f509e60f6c1a04f258a623c927dfc10b08753ef62988ed28d0b1a1412c4fbb84960b1414b4fb983da3ede12582c505293ed62838fb3839e3e467c88e269f6309ec216859e9f5f168c7bd4fad85f213327d5c5c91ebd3ea6175838a9f4f17242e04efd8a0e14445614e5f9dfa15542b08e5e9f4b160430886171ab2169c2b082569f47103421a4fa1839e07344554f9f839e07344594f9d9a1a2c327cdc82d05293e6614d8297045607ea77ec57b1df93e5e2bd8ddc9f2b073c45445918af6164277ecf5d0bba156c77e4f938392248a7c8c55b1d7d396e72d825a8583092c16082949f1f160c7c6c24b0aed3e2e13b87629f1310344bf4f8784960a72730c40d15d11ade7408e610d6d3e162048b02913f073c0e6889e9a7f34fc7404f8386120c1c54e4f778c6a3dda7c0c30708353dfe01c83269efb161c7ae4f7b881638a27bcc309168d3dde2ad82549eeb073c7aa4f738ad613c27b8c2c90b893dbe20486849edb1a7436d4f6b87be383a790ce5904b538a62bf8e289d07356433f8f2104b114362868e829ed3170429c85288c47116c15186229d330bdc74c4ecf9d9e169a6f8c29f1be1353e14f824b1a9d3d9e0668f229ecb06043754f239c863c8a7b1c3cb070d3d8631986350d06169c2af841e9ebf0b142e24ea79d4e107a7aec5811bb93d6e6e484209eb310243644f5785e20f4c1c34f558b4212847a9cd3f096d3a362d084a11d191dd606687749e9b02147a64f519abe35ba7a7c38d07960eda7a6c12b0112005c1c64f4b8a0e14245654f49854a37c27a3c57b0afa280a7a2c18107ce121a7a1c5c90b893d0600a801703fe02541c64f298122024c79447e38d1e1f8a79fc10b1bd10fd61fa80969e7b05fc1694f3b8b06173c2de4f398316025a79bc2f907193cd616285c69e6717342e041bd837a366a798c5a51c5f16047174f2f883e3cb634186b68cd30f5c1168f288a9f19a42a785510a5e3a2c21d46698dda20246ae86689e570be417584cc838307040d984ce9cdb14e47364f2983fe00641c64eef8b0e3bbc73c4e858a023a12793c5110b1d3c9618c8e6e818305d4060812a9e473584761c6dd0bc2) (ReplayFast.packedGroup 6 0xd22001c0030df522de1b18d3c8ff30d346d247d9837e07fa19dc42306751f460b582248f9f06c470447c784d215dc17780c3082d1eee17383388f27058411085f0844b013411285f485e30bc4693478185de381a3b9c3d521d91dbe5c88107171d1db61d090c286b71fd4846434386b60d0a3b3c2a900ce056a39cc5a10e711d2e4958bd68e8729dc42c80cd13891cf622d90788e73168c2d28a408e630b84700472f8b0a365a394c0b507611c9602691148e4700bc06b4721806e035a001c003066d064e0c984948e3b031409446a3916e227c470445384f609ca0a5c35319e9002e0058019064d00463a187392222052c2d187430d4600442bd86ed0d76114c28987230e86144c39081ef0e391c860a585471a2900463518743000e004427d85110a021c840ea853121b23b1c18c87ba8d471d0c35185330296168c2bd873d1e4a39bc17e872108a60dec356866b0a960e62390c7290e851bfe23d8e7c8d471d0c39885130e49114e88c87428297015c028800f000e014c37f80c90296035c86d911b08b6055c22982a30ae21d2c3a1857b09f61c84351850705fa13343b947219cbe1d0a351cf5b0ecd052e37f800f000e035c37f80c90e86015c029819b02961c84734845308c6101c3a1817f0a261cbc35187c70fa11a8e35187d90e8316842c947218eda3c8c3e746ff8dfe446c3a18e530a261cbc2c4857b0e421dbc3fc85a11eb91c860bf808b01061c840d48e690e82118c15187808e4305fc2e68721057a171423187819cca1d2e2d285a10f251d0602880531c191cc628887428e5b0f9424346ff8e861cc43a185130e821d0c28986ff0e5a1d2c39087228e9744443c0472185721c82396c7430a261bfc2d0872d0eb21c8a396c7430af608fc74a874a8e43015c02a805305320a742dd857508a51bfe3a1851300a2014c0a886ff0b4a1d0c289872104921cb45cec0cd0c5d1cf639e874297332e745cc511d88be190a88dc7430e63144c39847298a261ca288cc5130e81445e2318e7ca0570dec8158434a22b08941d851139ade15fc6e44e8d8afa3a32691c5351a4538c6231840d086d35362988e310632425214dc24b05351d6602a8053049635323a1c4fb2226389c3a1823b0eb1444e888805100aa083c0e28ebb101e1e5c3be85a11cad444602a8053058a3e1a887c135030d443602a80532211442e02a805305420a62884c29f0531441e29884cca1c71684333450f8a1e438a54cc2a915314416150910503ee0942882c01b024e3f5a881c2930aed3e862d08f969afb23044fe81cb128500e601c8d7d064d3e4e7d08f93133144062b28254a1ff16142c18524a1fb04e440946b98b0a00ac0ed81b303ae16d42d8874f042912f625e86b90c6a3f9c6a050c9874a02ac86450fb8ca6193a87cc49f1c7143de2c190f59552275c3eec0cd10cd1bc601686f08e3303242d985b50b063f5438c87dca1e7068c24d4289849207bc1444f2b9e560e1a0b9c1731c7d43c615c829f21df173416b50ed85ee11141c650eba0c6006a874c1bf03f53bd65a38ef4a1cf15dc13284f8a1cb14e42a650e3839a3e42870c5a30bb9437e29984ce8e4f1724393866ea1bb14e43ce508782f2421a785c5031e1530d60b281691869436e2db85b902ad01e62db85bb0429009e0138078a1ab255449a81cd11391abe20584a1061212d41bd86ae96471034723492ba1aa24ac59150d98a62135286bc0bb017e113a86ac13916453136026804b189940be8178542987308b40ff4be3892202c424a4ba18a0e34fa1e6c3cd001a01125cccb9117b204d45f14b23974204cc5cc492b826e30e227ec92b164624b427e8930a1a724b446481cf116543460e481cb140524ae28985070a0224aa591c50b0a0a2c8a867c1bb03c94336153815683f306fc0fc50cb886204aa864c3cb07fd30260b08c08a18f0b9c1e08338a18b021404983fea1870f2c7e450c182f204a285fc04d00962e5a122c04d043a080c12250bd8056076c0ea90bb8a66133285cc0af06e6100c3a783fb07960ed21e9c4a90a2e133a1a4c3d305e20d227a9c45708de113a713c27b1c4d3b4e2d58ed29c4f13ec6aa42bb8afa389c2ab85551ea506460c882bb05a942de01c9080a01b40341694e378afa38da0a7c1f51f3505360a7814ca04b097c81250b587820b9c19b4dc19b82036a859c3e51acd42c621686e88cbb19f432e4f6f9ede36127fcc2ad1ff139762c48e5ca15f15ec6c650ad821a19e2846c249050915a62d282490ad117962f2858e8f7300743dc4db780e636da82ac45b20a91d1e2e987469dff14d477f4dbd813a36f26dac09b1b693d1e2e4878e9a5f14cc84645db8b023d1a2e7c5cf04f634ba1d8c03b0bb50ebe1d885b7075d42ae0af80dca15315fc7ad4e258afa389284cc5cb08ae4262853c4af06811e3e3c785c0a14b15042e150a3881a043421b50a18e9e083a84fc0cd1b0934be2158d2e9e4f0c0c2c48d530d061b94793509d9ae2356e6ad8d84a137170c1168fcf053203140954d83857e360a84cc46f092d425e0c08482a12b014402b83b4a1270384138509180d20eca03cc0a700f1423e2b9826e8c3700740b0861aa11b12b40e884ce838307040ff416f82de358a845c01b023a3f5a744ce890a5542260f68d9a8537014c02a829a9cd739ac644508180ae4202843c17d052d)))) (q (q (ReplayFast.packedGroup 6 0x57c05180bb049e00ac0d883bb017e388c62689d480f706c485b884b06da0d74694834b00561c84029808d0da2135c03d8cf719fe0f0442a407b80f6011c02980fb109621241b6835d01462144663407b811a1b4426b805100a6212c424836d06ba34a41a5807f10aa33dc03d8857840235fa42ac8530cb235146bc8c5890a71eec680407b80f62f246798c53072604d437a806490a3057c1dd83b10172316205fc0bf1fd6076a425c0e501f6306a424c0f506da320a390ce7503b51ade35b86bf8056365a35bceeb06ba39ba34fc4630eed1986251853b205502c62e58c43092a02c424844df97461c84269435784f6213442584090dd210b4423835710aa137c6aa84fb0a2e214c35b885689bf0bf4183830310910d5e13d85cf10a2213442586e9085a211c19a840907ce140c1ab86bf0d3e162c2318fa70a72137c251885686af19841ab484990a63ef442443579aaa1ba427d842d108e0f9c19a8356980f301c0b2815f02d630ea603cc0702ba059c6064c079812301a8aec581019a3b3a768ced105393f7e00d81e5082a3faa74fc3d720da3a7c20a8b909b8b0f5c1c34d279b8a36ca242c05509091be61dc80a31a4e1be238ec177051e1c726fcc087012a37e2049c0850126100a6efce851bbe3f7a875c02921d534860e78e568fdf151c682431386263482114c7ef04513d3e03985351e9d456e15482a5224e21628acc46f1885455e16590a4a2ab0bd427c46d98b161b628a9c50b225926b62d185a5135945462be8d3ea29f05e40964ec98af63b2285ccd292171453605685f6a297143c46d51498a323b1a8a2c4a91c41449e120882289ab13542664d5b821a03346ad44d5884e074c26a4fc5821a3f146c251159d2a08bc776510f819a3e9409d50bf8b4a3622828c50720a1426e2838f90a11715fc2c089b89bdf15cc6f7507b84923ac60e68eb09c5f033471746cd8ae6093c366483793fa20dc0c089c09ab7356c09d4d879b0e1de2838ce9108991f662b785750fb12a5e2d18a9716cd27a61f383e315a90f460ae89e8816302c41e8433b878a0cea760c3c11d810d162b583448ff30eec3fc419184ee0642834c5cb224d3fd602490be825f05d40974fe9858e426a2a7c5a30a9d3dc6151908a9ec3093c8384f558b423d5277ac5811fd1184e2bd86129ad715fc7b04d2188b241ea684c45b20d1281e23c8f7093ff15ec2c089fa93e711247fa4035806a35aa4f4c09b221d27560f2821b07611cc61a78730868b15cc1a243f388ba14c41f983190759270e6988cce93670c2477a48c7918e3e6a3bcc7791a12270a463c5351a411de64638a070ef2403c73d4779918e281c2e6877913fe09f42ce8d5513d210b427d857f13aa1c4e33383e70d4238f438984808f8b15d471f84470f89251e30e860101b5231e4f985890ef227fc2e69115118e26cc71f82b908c645144a34ead8b9a3ab28a3c57b0ccd45160bf8405880a34428a1c1b31871450632282129c5b0a9c716503783c2070a807c27921e11de63bc85cf140d403622e86429fb3043480747798ef211bc8a04f278816391421b8eb5819240da3bcc5cb0ef1251e11d82db054a251a684c241118d2f8e29a819e93bb161475a477997c61de422e89e913ba10a421589d5140e3c9c4f9465fa0020c0c340865f1a111de65f187790856281a3bcc77907be125c0818be28ef339f44e185c50b820ab411982cd0a7227cc3bc8d110dc61b9c2f1864b05a605fc24b83f11fb215325f1c5c50ef240345f18495092217041e8c3d11c0d403622b89e913f215fc80684932286281c2e283df0ef20b2c16685c107e214e47ec8e3ca287231c1208ded138540364f4857f08ae27e40bf81a51386169c3259143201a281a8a1c457228327e44f4857f0bba1b7c68889f2a27f0b2c2e1513d8a2e3ada89dc0cd084104ee066813aa27311642988383062e0ed289bc3d1080544d62be857f15493e6625881fe806f00dc1934f21854604847cc4df39e4237ca405cf21101544ce0e68f210e8937be1378271045e433a6b8cd711bde409a745c37b1d1614a2898c57f0d9144be15685c6a25b0734880512b84822282880c5810d5a169c35a8635220212da2efc03f0bbd44a620485890bc9449e239853f0b81449602c82051cd50bd617a8340a0d741ac6b05123876e11641c683ae9c5b09dc7164e138786384a017c157005e0552018c03500620562045c083011606a2890c5dd0aba12d288fc4cd09563d3a88dc0bb02550d1617a834488e311c439e44b9839a12e412d45df8e620f1c2ef46038042026c09a8603022944661488784a22b16947cb462187ca153217cc2f9071507ae2898e4f0c4207aa876c30909691346254851909a141e615481548973396425c4913922641e2861c82d04e93b467688294a0f315546c44b018b12161c58049138a2616244894e1d80ae0f5470e42d78b5616e416b4ff582f240b27adc24b1c153a562ba826e84b314d41ff42098492073c14481ef041204dc12c4e218a66134a70fc4090612106a706c5a30afe3fd265cc535197138262b9826c9c0f08cc70f4e01814238026d3c0a31b4d34b62468d2c9c03088c2fa44eb86ca13ac6ff834684270eec1a6821286870ba41a14d2782c638821e7c3cf091a11ea5ebc08906812e462768576971f3a84416829c948300540ff434989ce) (ReplayFast.packedGroup 6 0x1be208ac0fd0167010c06c807b0362077c0f2907d010e02cc6d781070d6d02ce0a18043036200ac03d81df20fa41b42e185cb0166339c0b581db09660d2c0f28095010e41b43908cfb19e2301420082e1016a00941c785ef0c1502ce08a81b103be41f483685c30b5600ac0f2804303aa076c10d808d00f602cc0a18cdb02d6182c30282dd05660b44662810118ed050e0ef802b03620794043809520fa010c06c807b0e5e1b5481286b6816702cc05a84d509d62fea08ac1b103be388c83e906d0b8616ac01581e5010e010c0ea85af042a01ec2e585c70772076c04a8091011a0cb42578329022a35e40a1816b0c1602cc05a842700362f6422482fa82872fc462880db18da050c0d4411580f6010c0d881df1c46079483e802b03b641b42e385c30b5607542d7821501220254257843109660d2c2ff86090cc619441128cd717e2329c17080b5004a149c1888ce1071e11246ab8c510262059408a42258c0e191430282dd0c0201ec02181b103be079483e802b20da171c0468091012a12bc19483c7043605ac15987250e62010c0b581df005606c40ed907d1c46036401d807b05a2130435b8ca31386029411244c180561cbc080825f0982320a392c2d1197e0404637429585420a52390d06d20fa388c6828ce7180a32dc67d83bb014a05ac05a804d13a917be2ff84158ca20c421dcc1b103be41b43ce406387720e4c1f585ef00c507ae120823f1021077e0d8802b1aee08ba021c07b0362010c0ef8167036200ac0f280e103b6023421390bc83bf010c20a8fb1036241b483e807b038a077c35b810104ee041c61981eb0e42303c1688c1e8e4301ec0218415036241f435b810720da151c61941eb83d62a444718513186107ae39081eb0a762a4a390c53b11c907ae2c381ea8d6f423c85e4415845e010e20a86b7008636bc1b981b120da124235bc1b1082a079404a8091011a41b483e802b0e5e09a407081db084e1ada35fc40d14d91ade19d85c7095f02fc23d4491985615246194415805601fa209c5cb21490cee2bb8329882a104c00d422f80f606c40b3c02b03b612a485e41138b12394203fc1b11aed01ee0d8836f00f601fc694906d06da152c3f740bf8b96170a03fc36f00f6152c0d8836f00f6004435f8e75063202fc6ab80d300560db402184af06ba130c03f826102cd01fe0d8836f00f6004435f8e7500560c548378319017e355c06984af00fe0cec0988d2906ba130c0ea820b0166078c265822f09ae0d2c1378101180e182c2ff86070c12191408990c718ea0ca45fc411398aa337c0898cac82cf059c08440bf86de1afc03d8011008612bc015835d09860c5483780bf020209bc0b3c53f1c0d02fe0b3802b03620dbc03d8011095e0d7426186bf062a07540f184cb09da1cbc05f90eb1de60984752821482e321c42c9886882cf0dbc03d854b005606c439786bf06de0d7403d8011098613b42578d2906da010c18a906f0b5e16ec0ea82a9054a43ac0b8826102ce2ffa19dc4af067505c613781091a7212440b881a8898706c477581da895f0dbc03d8011036200ac0ed80e11ce90cee1b68d291855059e194836d1a52059c63e432980fe0db4694817f180e338c6158c5702660b4405089470309059e0808cce826f22cc11f88e680ff01ec008802b0e5e06c40ed84c309961b3473a80c70aed01ee694807f00f630b4694826319a101ee01581b103b60ca411881b120da13b426b84af06960d7403d807f06760eec015872f062a132c18c816700aa1b347ef80bf0f8e2f546148c0b0f76029432a85e9026e2e4c1058026826f007409b8e1482cf0c540d8832920da135c257834b06ba01ec03f833b07761adc029805102ce2f546148c1318162e4c3dd80a5003a081409b8ed90ca9059e015800f036241b426b872f04d6098c1348b91082e10c465280a5043a3334028804700a60eec01f87bb0caa195c33185f51d820e4c5de8167173d1ade18a8329036241b427684af06ba01fc19d802b0e5e39d435b80c320ed1ade83684ed09ae0eec01f834b1852304c05f804f0f76029410e8c0b0cae17d461a81670b7e307a194c07f005606c419481e5011a076c73a80e10a9230da257c4af05d606c4015832903ca02540ed8319070d12be175802b0362420402b872f20de3a7c18c86be867730941318cc680ff0db46948d0306da0d740d8802b00fe388c0f2907d20da02340ed8e7501660cec67e8cab19ba0efc052816b0e490cee19d860b02d6339219dc3bb0c0200ec65a8ce5014a1f4203fc07f06da0d2c26b81e30d6e1c843038645095e0cec6418d07015a3872390c32909da0db4015872f036235e40ed80bf18b11ade1b6835d19f108be02b83d7070a1b347ef40bf862a014c73a80c720ed01fe03d836d06ba0d2c015872f017e01fc711832909da300c06d86070c8a33e426b8055095e0cec17590770ee6341a03fc34b06ba0db405f822f0da2135c051815f02fe036403d802b0212098460180b501b6181c322807f095e32ac66e8cf307721c92257c3bb10a50ca61ae802b1dd61adc27881d90a6a12bc194422f86ba0db405f80a302be01ec015822f180601fc05a8d0119f232d467283c10e4902fe694836d1a0501fe0d89081049e1cbc0ed84c3063215dc20a8fa880f734a403d80fb19a101ee03d884910960db41ae8cf90166)) (q (ReplayFast.packedGroup 6 0x1b740648f790ef22a747da80cd12e22cec432472f888a3e32392caa920922b12390c2a316511be60c0872c8de716843bc8e5f15951b562378e530162194235bc7dd155119660d190988ca311bc7024623883a35a484b461b8b46186a305c2c50bdd10162d085a30c1610142378ab68c37168455b44058c16168423185ef05721734878861b0bde0a7c6eb84048c3709f456544058b422af42028ab08c1738fc2f7460988de39f2302c2bd1dcd17be2d285a11441179631187d503ee0ca2295c5c50b820ab429c82830aca14aa0b7c16f02b5149e2d18d1c825b0a4409644d583c213ca265c4a31e15130e2aa855f0bc913063bb8621095f118c29c8f328923168c2c844018b0e3e821e3cf2d09690efe1518eca866f0eec19b43b9855201cc1dbc53504310ec615485331e750c6629d854c85bb067482e42b38afa3c5a145cf8b1b7107e62bb829303f10a0629284f484d708ac3ec42699c461d8a123c319220d08be6b582570ac2159c78a4225818e3fca0efcee508c216e41db41d99f2635f20d4cdc318c105ae77e8f4b1649059e0a58b6c82cb02740528bb68297052c2838ee882973a74774850b11ed03961018ba680870ba41ae8bd6804300ac0d88043008a021c04486d1004213ac6c5816681b30d3c0a5407f99de33e41a68d0280fb09044754021808600ac0228021010e1b442748ebb005606c43978043008a021c368802109d2059c17e914d038a01fc03e8dab04be092c13282d501b223645328a090a2642fa06cc24701b2039408ac241117103960728a230213169472b40e5848e095431986350d061b9c83540d993922aa447585131d7d01f603f802b03621cbc02180450106021c368802109da02bc0ed84e902ce01f426581d5040245343a7831720de006c8759077067637ec06380e5020e03645cc88170a26219a072c109085e0fd469b407f80fe00ac0d8872f0086011404180870da2008427684e902ce01f40ea8201229a1d3c07d825f020e1e042bb8dab018e37ec5cc80d90a2a144441140d99862320c5e98dc3180501fe0d880430e9e00ac02280af010e1b4401081d509d2059c397808309da01f48a6807f01b208046308c191b862eda06cd14d01b231941a88c5e81b300ac0ea82010e9e03641a88c1b1b862eea06ccc171b862eca03fc0430056011404386d1004213a4072807f01fa03645f7407f8056010c02280870da20084274807f19a503960158045015e2fb407e8cce81b30d445f5407f86a2331203ec26906761f1a010c0d9004203ec07e8cc480430364021874f00422f1c0838bb28043045406c80e500fa00ac0218045010e1b4426184e501324534397804900422f7c63d80b5077e0ec40b2816b02da30fc63481df18f1008608a80d901ca00ec01580430e9e011404386d109861f3c03e809902be01fc5fe8bf3077e0e5c01088570bf101fe0af8049016a1bcc1d883bf00fd045606c80e50056010c02280af229a1d3c5e28cf518ea03f45fc88571b850366072802b00861d3c0d88045010e1b4426187cf015e453408a81a901b2041c63e8bcf17fe045e0ea82011b8503660158043008a021c36884c30e9e02bc3e78115176e00ac0218045010e1b44261872f229a026405784e500fa1f3c07281150352012408b8be1190202d41e383b102ca05b406c8c4103be31fa08bc049008645340158045015e02643a781d9078e215c08b41d982be0ec405a8bec835303ec07e89c2822b03940158043008a021c36884d7229a1d3c08a81a9042619646a281d901f603f45dc41d98ede036c2a48ba483530454021874f177e041c5d84115808600ac8a680450132021c36884d700fa03941dd84c309ca1cbc0248115035203f408381d917ba02d41d8816502d605b461e8c6718e2077e87391190f0a0a2c7db41d98776057c1d880b517d106a61dd8c6f02be0ec405a8bf501f632fa08ac21303be195425985e903b208046d940e58056010c02280870da206c426180e5022a135c057874f03b612cc26481a9185e2e5461081df872e00841a682e1042643ec18841a98056010c02280870da2130c0d48107022a02bc2a48c18835304540158043008a02bc248411584c603cc66a85491385039642b80e51846041c60b40e5808645343a7826b01ca098c0798c6317f62f1c66d8c770272186a03ec043229a1d3c03e8d7f040206a408a826b01e6088466d41a984462f2c67d8c7b1b8603f45fe41158446309a03ecd7f00fa00ac0218045010e1b440d884c309ae02bc8a6874f0402045411181170352321407e81db17ca132405a8c7303be182a0d4c0430e9e45340158045015e06c41008117010e1b4426b81a901f603f466a41a983b613240d48dc301b62f040efd1410c0d06a63b78bf71a4e084a08bcd0519022f4407e8dc3180104561118221022a03cc0838c1c822b30cc1358ce681b3057c0b58c6a816701240278b9a80ff33ac1cb8bca8087010c0d480b301f6045401581b100fe41b466a40b99eb601ee7688d62808706a401581b11aee00ac0d8804301b206a483e80b301f6423c07a811509d6079488a809501220234711853906e601ec39785c721d612bc17d84310892152406c8c0718ae00ec02580b91af217fc3008609022e077c1e38e0118f9077e654828119b106a605980fb0086036403d81b1045e41f435b414388fe) (q (ReplayFast.packedGroup 6 0x1a0c241811510ba272c3d781811c923994066913b02760fa41f0816902820c3c11b85f8822b44d40b585c900fa0cac21081050dde1a0c6b783990229120e08289cf155a21840668f58884344d408289d11eb22aba1ccc0cd07310cae0b585c900fa0c3419584210b06348c4ad81051a4226da210c16b00fa17242c18d23047e44aa195c5c90b06348c195441982d6027403e845908561b5203ec143083201f40b59135020a1084231848304fa355427d861b152a102432a885b0d9203344e346558b920a9c6c8461b8a562ab4204901f1579120e89a81051536399c55d44219cfa01f220cc07d0c120272122cdb108a101f603e861b013a09142378463226a04142ee867f0cce1a842418e1f0eee2ab2122c24500fb01f452b42858dee34fc55e4245a26a0274186816b0c360c2c0828fa70a721bb431b85dd0cfe1aa433386cf0d423d0c156828514aa1e6452e83090c421ddc3968e2908421b4c050850b02c6159c20c83c3048a0a0a142c09d061a05ac30d91350616195454a81050d5a19ac37686370bba19fc7a182ad061238a421084070ace0a140858455089e0ddc22d86eb0d6604cc4304655820a177433f8e1f0905186e1598a5e861710ac305416b861a027489a8105060205ac22c830b1552186c73e846308de2afc5598e65081205fc3648acb0caa25cc0f790dd1c6d195606486231bf643da311c5351a91186e532861b157e188c11f89728c472acc0828aa90bba19fc6b78d5301920bf487a8dfb165605fc7b5461b88de29943df81050cce191c3288c43055a08cc16683ef1e7a4262305c4570da905ae1809135020a05ac78d8aa88bdf38a42ac8f9682d70c0489a816b226a041454f85dd0cfe387c559453d8a6a3d22295c309168e1a84367877720361882115c1ff187208ac2e1410f855201cc6db815906ee3efa04ec09d021e06466f682bd032240f2252c2a508cf09f4202409d813a050e55289c9020a454c475409d821e389c087809d226a0c340a1832b08ce04144ad89b7039e4402233c1050b4e18d411f89391d7a2282195ca5f047e25b20a1c5830b9204146918143139a38bc42f41438b061724691832b071e44d41cc810d081604143768fd91aba18dc2318dcd1f4e3d0c29c82ad1c7a4234143821d136e1d7c0a186ea8733160c691837f820a20d48a988168657297c4e888630b9e2aec55781811ae10c360828a1d134e454c46542438a723d52087c10f154a2aa44e4850f11d5043e89a810f04862ad2087c14b226a0274180830b1596408c082840b021e1b2210bc53500e6085a185d13502d60c060a581051b122b12159c24111e5090e55c816b820a3c6a087c1c513ae073c35b83b912e5027604e8a9d153623a42859023039a271a04ed135013a043c5519047156e34fc28588ee821f02740b59135021e04441bd81050dda3a346ae853905663e9a088c37b0612102c77186810cf61b046ae904f203610d2087c09d020a2a9c7c18f7a813b05ac1219135154a2b0c55a837b08161ed43d985c9020a1bb43568fcb1a3e18dc35d866b021a043c08884631cf2218c7d38ac10a7214ac305852903e607c455d84a50da6119c6ec830b013a175a121ca21143a285c50c82430a16232a121c30906f61abc80d832a82d705ac54f8a9b0a0e0dfc2c48a9482d744d4082816b1546285c3d68aa70f562a94554837b0486295c3768e8d1aba14e479982b388c63e8c550424386f61bb45d08e971d1a357431b8301061a07cc0f885390a7a090c1598fcb0872159c231912f05090ace08781110bad05ae89a82b30bde186c184816b15722e8455b416ba26a0acc2f7861b0612041437686ad0bba1aec35a866b0dbe188c0b5837b209e15141cc462386123a048768acb0aae393c47a461b95862ad41bd840b020a1bb47e586ad0bba1bbc68f86370d76042c086866b0cfe1a9c23188630c162aec722872d1bb203240bf805902a1182e3db85cb1c0a41a4621852b04663a3c0f7818f218a0ffc0558e3b12d917be5108a1d1432288c2058507203d0ace2f7830905662b1c5d08ac88bdf2ad45618ac515820dec77745999ef23c62241c8e9020a454c4e34405857a43ba159c10505650f062c3859086ff04142c843398ffe1132082c5a10c360ce43058f4308de2af423190310cde0f04553840514c617bc24185430a2e16646aa877906fe041407f8eaf10c9120e2d0861b06723d0c2378abd08c619bc553840514c617bc116877906fe2194151812105310f062d08ac3154e101453183390b92160c30d85ef0c163d0c231846f157a1de41bf8865118e2a7419083fb1f060f02212c45917c510561518eaa87830f945b9437f8abe033431143398b422b2c553861b0bde1cc42c2848309ae12a4558833908c611bc217837f0abe1554212437f86fe1cbc5be437f8b42168c17390c707820dfa19cc61b0b422a9c39884830952135c5658ab10c16171462185c70b562af42178539170a11a43328d3d16f20ce406486f2867312cc2af8b351a221b74371867d0bc6106c17e802505c2133419c84fb0caa188420a46658b4217bc33288651ece1de2241c5a115962a9c2028a630c3617bc5638e850a021b9426186a701921dbc231846f157a425c241886502fe3aba3b7c5a115962b1c280860b188610bc2918b888e63168456585ef0aaa2b0c0b5858f0986) (ReplayFast.packedGroup 6 0x2447f448538a62447a3c9c5a11c6d0286050879290a3058c6d3484ba2164412265c58b099521266608cc7069a334241acd53129d1ffe0028d8909863f923f7c0050fbb1ce46c446b78aea1adc7a947d9971236223e8c403075d0b2616490870b891afe35f8a6a8f770ae429e42258b6e15dc8318224821f0bf408747b78b5616bc10847b588de41a42e58e050a823a3a279c54109e50946204876e82470a8400b800904a23f5c0fa8123012d1ebe2d285a111a91eae57a8f6711291b362058e468937115c24d46b788de1c7462145ef8bde18a62af841a8a0316942d08956899b18a42e0449b8ae211bc838865083ab0aa44ee41c39c46084205ccd53114d004603583b2800b02e40e2850109f600140ea8d2f0a66070c16280b9038a004425484cd05fa126c7ed8e7b0d9a3fac20387b683ab02e40e182c503a9140677a850083ab07142a387aa836b371c6b981d5082e06d20e1c6b7038509be0d382a505b5030e061826e8d6f001405c84fb0d6e1ebc3da47b79dea3e5c714858913c11ed600284a9017213ec26685ab0b7214cc2e190a51bca14e47db80b9038a1eae2bd8ef50ef239ec7cb85570b1238cc4d581ef127d1cbe79c815a8def0a9401146b79fb6126e3d980b98172070e0e185008163064c23980b083873bd40f487b50b423df43db40b989f600142c2801109523b1c7fd90df0b6e16e429882fd0172134418a907720de101c24d82ad057a0b140e18e750652418c063873920121adc2bd8e290bba1b7c6888a6b0dee3d94439449b800a161425480110172134427d8ffb062a41dc83782fd1d8e16e42d590df0b8a1cbc2d585c30a7e17142db80110d6e126c23d472f802213ec19d84471f761cba24dc5ab0b8a101c23c817b0e723e5c3098e290b1218d448289e112fe41cc51540b9800a13ec7fd8ec70a62161405c82e904ca00b46d542e989523aa41748fc08173001427d8ec70a623fec7f78d510b7216dc2d584a921be42942e285c303f614fc7db87bb0fa211bc3cc80b90e9e34a46df81570936041c3d581e919111f462c6842f07f6152c65945018a2614023e3c53d0f8e170a3e7c5a50b42284a3e3c23104e91efe2998d468f77144428988a111ea07bc46547b78b26245a3d5c5110f55140628088c48f6b140449747b3838a3bd23d7c35d00423aa23d5c8b9102e3d9c4754799859a11d42e2476f819a44c23afd0971ff2359239bce230da20842364c5a50d911cd674a90ce8e633e5445f472f8962070a26acd4f1bfa030486141c383c2135468b81c28def21ec5718f6713d91bce6ca826c86370c6c89146d78596025a27bc4f709e60f64853433d867a13da36ac0d520dd001628380048d6f41a41cc81928c3739f41ee879c8a5709dc30241a38346381a0c9c4290b96064c1f8852a800b144c48a80050a261b542c6890b1e0a37d21dfc24f212500162c6800509f902c62e580b0800b00142c6801102960e64104c5cb08be10a4104819307e1001600286f285cb0f7454c41af8a8214fc04b4023857a186a002c3bf0b1a37d428989150a26234c12485a50e6e1cd42808d111cba1b742f08d811216008c68886dd0cfa16242bd84090196354c7d086d705ca06bc00243bf8d6e144c15182c51f760efc085891f1ba22452364c5a114991a1620480cd0d091ade35b86c88de7144c49146d58a262072364c51312151ade2c685131bea3d9c40e46b385521abe039846102ad1aa62e98e62821f1184087417b849605ec0bc8b8f04e919ee06082748ccb15f471c419388ea064a32ace870875189e13b82d48c3709dc877453da05e170a295d0f3012d02c605885c08907127425a442187be43920cec3e51c7906360ce818d1a6a1214090910888331064210839307222ec2210ccbb072e2ed220ccbb719920e5465e416f82de0562209c2a304960b1408c904320790fa60e283b887c314e42e143998596104a1bfd06f04e1085e1548216865708c42e3430f8ae215d48aa416b9d1e063c04b80ab178504460bb8fdc80fb05ac088900f00f9090e15c85cd1c7e40642e1420988be090a0a1c10b045104ee6b490268223050c89a8105022204ec0888a5f02d617242c1807d020a231c52a8309136e3be446c4111822208240b585c900fa44d4187837f065606040828e6508c63d7a195c105139e454c478430f82221082159c10b050b0a847dd42098b9e05aa088c16b0b0601f42e48111118e0acc89a81050412172414284fb200d0a1629582848413271c8a988e8822305ac03e82b3226a041437786950b06117c2e48209054604147d5846308de044420482c51f763edc337810b03da14e421b8e37156d044654a8ab102222aaa180c1811c1d05ae89a816b06010c360e7915c82d705ac082830d13ae454c47b430d8b1204147ae90510b2105ae082816a8487172c829420997c63e6a0b5cf1b156504562378f5320ae114204ec0cd1edd01f60a1809d02d601f408a830f08b214f41869135020a0cac6aa84fb0732177437685a71ab219fc31b862707c2090c42e8ab10412272a121cd6f07d21de4121879c87d303347ba886487c3209c49c8f0912d50e661878420865705ac13c8114861f05ac08a8169854e119a08ac32b226a041408a813b8dde1a0c42389b7019a35bc52c4115847e44ac20c832b00fa0e3c89a8105040210842d386ef0c2e))))) (q (q (q (ReplayFast.packedGroup 6 0x44e4d682bb022622f42c484908227072c089893e89ab0af48ac84d48b1f164415d85a503964352248c491117d13462d18940884f01042bd84270f3a14e401184d11246234c47e85238b4a0672268c0410a7215ec291858f0aaa134435681090bc607640e4862112f1163e02086c90b21148e11d894480470a7c0114427808215ec2138e7d1196118c26a852311a6207448a891f081a2172291cb190af613442918e5089ab0af412584d48a4704242ac891310ba204a268c23b12a9109e4a2823b11850efe4208aad145d0c767b38acc846b165437286a70e59070e2928b6c81c3041c424408d854e3aaa020c0410952023471082fd000a070c0704225855223d20e1c0410952023471085332292161412582a11b5600cc10c408d80820234254800503862a9428c84d1229216ac2db85b91f36271c354822500a601447ea90db20c203dc66941c38082023425481c309a616ac2dc8005077e092c80181a51f9e07ee11a81fa8387010404684a9000a161417e8d5101c2092c80189c2834b0a8c7db40e193561f72046c0050082023455284a909a616ac3ff8a210c25023617e80e1008245242d5808d000a16543ff86dd0dca1b9c510867d0d4e192c2f78d890b421d7c53a40e1808200142c685950ffe1b74510867d085e17bc6c485a116a6243c3bc81c9130901062c78741055214cc29187d9034a070c71084ad0ae614cc1548a9d008203820d2c523063a0c543ec87410a66163c1548a9d20de070c0d284ad01c3109c070827520fe08420d2c5230e8214cc0d247dd8eee36223ecc58f0e820aa42918759058a3edc02088148e83163c2b8c0050ae1148e3a0858d000a148c2c6842f0fb112166a584848e83163c00287408f33172c2e08dbb1cfd1d0614685cb0336027c37c87dc813f19448ac9099059636ea031c09f00c51be612582c50b861f1c29e80e1045a3b42134c2a1058a09a47db46298cfa18a22c7c08d000a1d0443d85550b423f942c78875159e29d446586e515e21a9c37c47778b4a1684519475f95e21d7c43a4741902200143a088310b122ac46c48aad0b4a1684421474185420b147db81f50a7a172c3cc87410b2a1b9435386e30bc61de4556888f10de1ddc31084630a723cd23ccc799107920c685f88309357165436e867d0bdd20f63bc8aad110115a62048568906320f455689aa90230234002887b0aaa15842d0858f0ef21b7431685e110623f0c48c88111e0a243a43dc5910b12161c4f8887f15562b9a309c58d085e001404685951b12184c36e86e50b422d4c325867d0d4e1de443d81c9124e23943af88208fff1ffc6c485a30b4227e47888fe4844b0c542c2906f044a39d2557c2a704ee364240ac1f71ee22acc2558e208ae33e6c1dfc5950dba15ec77b8aaf102a3942046c2bd01190b5e2b88dee834b134c1b784ce811b069413b808d05ae4522046c79d0b9a09dc817808d04620b5c704826d077e134c1268e7490c7418c26f41a5834a09dc15e879d05aa0b5c76384e901d703ac13946a9849a40da145c24b056a37f46a7882d051609d20d2c2770b1a0694217800510c5189e13b86a8834b0af40d2862695670c7418a8f70956339ec2c84aaf8f5e1642556c0cd1c863b0c2c74aab819a3b22553c7990ef12a9628c8ffa88eb11d404b49678a3210ba314c6290ccd19ee33d8ea08d3b388c34e413792ce04da550cb0d16362c945918ade953f109c19d4a9d80aa0144107409181220b3429e46d7859a1b5a54dc48d07de0b2c62149678482259a54ccadf16360dec59248a391461884455433d8a7e0cf2434c31710d12a5e0f784a71cda216a54ac50b126529ae488850b15ed06fe0df822a857f173415f90a492cf08ec4b34a6391ae142c5274a5f894604347454a4d963e225c0c08a8e902b08ec2804811902208fc40a4a3f8b4616944a84a3d88c23d3a25ac5090969288672986591195287629d885a94273a641da49ed8816149a4ead0390bb925ee7a385428e4b25ec39249d1961a35bc57b49cf86f6153a058c429016121ae1f383e310d5272e2d285a114a5271e68b81dd0b851cf623c873c93870bbc76e424587ae09124d3c0051b11263e1fd85a30b4a2a5c51e497f86123cbc876444f9cd20ca422742fb8aea0bea06cc00d0032015c19d838880ff01fc06c8ced06a233a24bdc97b15ee0c0c1838ade92f70c141838ad0928f342c4a345118a2236224b8c5a30b4a290a4b6c5a30b4a28fa4abc409203d1f4602880570106023c3e8494f802e0c9a4a3ca9f07ca2afa277c4ef1c350bee2b982fa926f367c70d8fa6822b115c08a492f8a2e39ca482c30720423c1a25ac57f0d5a1ad418384b50ac638a247ac45b13b923ce7b6858e91970a3422b889f08de194412283d7070e045400b8128913f0b148ac4659851a41a41cc83ef0cb2025a43dc97b130a263c8008970906320c4066898490e7163c36fc6dd0dbe1ac442b441f8ac6107a087ce451dc6032408748718e9e086235fd04b0d7d21a62988ec521b1219611d895e90c7148c66947b59656420465c47998b42362218cc89f0d46072c49b42c387ce0c62091ce530f69003e007812282f70b0c0bd45698b0215a22f2ce690bc90b7615282dc825b05dc096472188b61c82146c5cb0f3102ce02580b284d70a34135485d8b4a3f6242dc5a11c65215e2be912090ab) (ReplayFast.packedGroup 6 0x40218343192d018e09a8c44808702bc64c83bd00c619cc33185e9015e3264110821d1922323c0538ba9025a010c649412d85c636642188433026204b46224063865602bc64c809907d60e44649822300c500060008349814e2ea21a1c0af193215242a58ca10692327a000c001040f02b462d40638a9632841a18c9e800301240578c99193a0ef4195808702fe1abc42880010926325c0318201040e08146438de5191d124e0578d3d06c60d942498c9f0b3e00143fd46af865602bc64c8099011219c41f5839719260d6464d432b993602bc64c808906561b0c64f83530d5d1b0e195834b078a17e62fc8ca08d5f0d64649462582721b0c85545f9815e152464c432b869602bc64c8099192a029c056803f07760d341a88ba918b6324c64f8049046e17a400f8ca1044617cc0af8324803f00fc0578c99077602b462d80a71752012411b85e70142324400f85bf19390c960798c10803f02b462d8163003d0a4e0578c9901120e3c1c98fc9192d08de0168189071e0e4c6ea8c9683132cf407e8be6803f00b40538ba9015a316c00f8c9705d603f40798be71822370414987b90992321a00fc0af19320eec01f80a7175202bc64c8393009202b462d8099064a321c00f8dbd040e179c2f685f90142187c64885bf193a11fc11b8188864b132401c43178b7e3242149c325006e0e3c59e8be6832f160c2e488c683171614312416f82b207b479f411f902234bc28e8fee81eb07440e98a9e81a70ee48a18e768177128c50e40179cee005c6fd82a90d5e02ec02980730b0a0ee444f8317227236dc74c82931e52382a00bc07308c20aa4299801716562f6c43e831701a605641dc889f023a047c7a08e7681a714cc00b8b2b062e118443e80d31261005e00b819b00e6118415480f502b211846a680730a660ee485c8d29113e047c4294017832e062c039846105520c5c89c8db71af60f2c00b81f50349005e0cd801702de038c07b8d3505960cac1394931913e0ee23dac5810b4a1bb437585a70c6e05fc3da4899913224c45484941855a171423182d11acd24c61208930927f16ac1548067043124ee08481c5042108be2bf822e8f6b18d4291406f8a6a0fb403787b4883f1a0c20f49158b021772482c17f1c1d22662958a05120a294444c85a504922e7457c485b8b02168442d85650c5d24166fe8e231f1523f655189cd019a217a0c2c52502cd02062f683c3009e026c6da808103091d7e2be875e91f31cbc4a448f5a1a623b48688f9f129123b649690d1134121a62c688690081110622087a491c30a9c2c285cd0c49230e2d38f770b2106f60de8d84917b07bc7448d8491773ee46ef48ad8b023632451c8ed047625ac12086f714b1210642088e10476258a1ccd069051a0e6404b489f83a6074400d46a39ec61db47d6431986321a8c4e081c912c5227628b90de90fb014402b83b290f710247e348758a623c0a435c1c50211194e2c2886a8bfb160476743c589ce386a1d7c0af014e0eba147c28f1c15000e2fe865308460f14001487390e6229c11f88dc90e70904432486f9d323d8a436c009129d0e1674c838490d714c468948619b3e386c2e0485d992a0f1464e464b8afa192a421c58120e9166e28b859a9083090411f88ac896307dc258483d92f63e9a41bc4631ccd20c62d28712903b41f4836866e902b21ac43048118a6612b40e884d28fff172c146889f0df11f7629d8e3c8fb3160c3ec40c3818615da3ecc5c91a451eae2d184651ccd0ca6251885a83c30784194423d8a0608f2368cd750da208c4337437f805603cc1bf462588c218923b1c317063e41ba3afc57f0b0227923a0c50b10451cd644d80cd15f51cc606689108e5f261c06688328e5b073448246659c52158c3324405854a1012373c779039a1b9a0e5c7311f2a072c4a046ff89ca3b6a373c779039e22c235dc5830e6a09ca354c61b0dfd157e25a8307078d0b0e12582a11f9e0b1429e423d847a0b0a1e3c55d0abe04147c08509078d08f611e84ca8c9745446a090f90ef2073c4d1431989660c6210ac05500a20852316c28d1535188616287628c27117c0cd8d928c0700b4193406f88c201bc78042e58b9a0a9c15c81191f9e38fc17285c2806b156401a45ef81aa40ea2acc0191e19148e6c28eb52119120e1d682fd09050efe4878f6710410c760668820846b0734410411382260104291886d063a276a089c523022601041df8005046a15642c485910b421eaa11ac00513fa20dc11a45598082148c43e89ef1ece2b921dfc3bf000a41342ac43bf8a4601042d283bf163115660028523008215ec58585a10dda164435d85570ab10efe00285230082227c1df89b08a4717bc002858d0c06148c0b8c86f0b4205c2291c50f0a46033447c46038ef216842c989d88bdf177c002850f0b1e0c2448785a1134d177e0028aa68ab315642bd85cb1196244c1bd8f691a3d163e2bd88730aae155471c45239d9215542b0862c889f116c22744b189621aa20c6c3dd031912467ea872e869f0d3c2ef442782ba180a0cec61b1c9a0a3482d4113800a14ac37b8041084e1e7429c8113004606742878fb3114622742f187a2833b15ec15d81d9033a22d429188ba833b0aec2bd858f039615540ce893a82270af4213915909aa044c2488fb3114e28fc8264491884e0af48ac84d50a1e)) (q (ReplayFast.packedGroup 6 0xd415d8136807f0c64120823f108204dc45385891f421b9a01ac005026d00c63a08896803f24a45468239133d003e0078461212a0ed41c1801f08f2112404b815702a216bc8ab82cb0b8608c401880e701aa41bc3e340318daa09b200fc461001e425400f81570b5e17142e08233059a025a00fc461076a0e0c00790950236025c3c785af0596171c11885ef20de1bca007c461001e007c01a82a900e636dc1dc8445089600c422781590362038c07b8eec803f118484a856d0b92053479c83b5088a3d1a004c009031d003e23090950e7a025c00785a90b5e172401a801700e636dc1dc8ef1003e1c840ac84490596034c2e340359f3614ac09b80051b121f3c12087ae801f1cf42309095012e0b2c2e18231001d009e13d90b0801f0404075400988de19441198c4280070af416d40018002018462d400180060004007400381420d2c00180d71925000e0018c9705ce00240008c9908fe028c1e1839107d619d401a8657066d00060008027008600d41e68c94806b0264004402780ca000c64b8d29192600240408ba90e9e03645f380b50006325c1e1834b06be02f464a40099936002401a800f804e003a01acc9d00120004696402781b22f9c09c80c4801f1d3c5d4400986e20dd4031400380062ea40308c5b01b22f9c09c80c5193602a405640038006325445b8c9a8007018462d8027074a32641c780d917ce00d46498b5516b20024622804b016e0574099800f00ee000c02b80010436025c0be82211921003e1a683bb05c200fc05180250be217d42eb85fb0c9e195c06883110426071c4ea400980ee009c1d583a919362d5c00481470b7a123c4f940098006000402b807702f2025c2248b45229e002403a82c7001d01de01383a5193200d4649834d0776018462d80a3071e327423f83eb0cea195c0964003804e0e9464c803519260d341dd806118b6028c1c780d917ce0f541c08c9d025e058c23f818707d604c40998671188a000c0608c10804f018462d80dd1932028c01383d5193a04bc0b1847f030e04c46ab402780ee018464d80d91aae009c09a848920f211248084135804e355c03b806101b227cc83c845b071101de0308c5b01ba32640518001193a058c23f812f030e04c403b412f993604bc45b8c94825f00d4649861d0cae3274096c0990ff103760568c9a81b70d341dd80bd8df6108c30386451b4900d664d80d917ce00d45d480bd018a04e40818c5a817b02f464d403581b6326c6ed836b06ce326464f83d70069036e1d38fc8818b03140168001008a035e1b68c9a818b326406c8be7192636642f586011936040c0798c5b01b6304205ec3a1015902060af80d917ce00ec09c809b000242ac31285ff0c02351423e85e90c3a2cf41c7839519260da41fe8081193902a61c7837707420e940548c93175217ac2f685e90092026c300861f018a311417880bc818b03645f383df016e0f4421387e31d360c9205ec0bd02f211241e740bd992a00fc06c8be70002327442e8163013217cc06e821b182205d46bd40ad879600041b883fe80ef01dc0068386815303645f3838f074a2cf45d44099884601961928c9a80c3040c64d404386e2326a01ac5451941007e71a803480030d240218c9d015a316c0b180af193211fc1de832b013201941f586770c3e061c0308be7015a316c0008085026204d400f4065815e32641cb8293192501860578c99008632740568c5b08fe0ef41958099003a04e406b8c93052640d40304001886201940628c4500022ea409a82068003000421880c5188a019409880a918b604cc5f380bd0e450316032813100020214062824b02510196032820681b303f464d40d7872e40d46cc4065808632740b180af193211fc04c8187008632740b180af193211fc1de86190d3211aa021c065015a316c00080a71752010c09a8139188a2f9c062802901ad028664d83631929019609880438086324c00080ad18b602840578c990132029c5d48d990bda187c2a48ca10b7e363c6484043800202b462d80a1065602bc64c8099014e00b45d4804919360e741b68c95007e0eec06c812d01fa2f9c0a8801d0086017c2f380650be2324411185bf194104b60568c5b005a029c5d48c9b01b20db4000832b015e326409682670e3a304462286f5046d04b662d8c9105aa34ea06cc131026a04e46228ed517cd02860b0815f1922099c6084043800215cc2ba808716ae080410281f9191d00060008c9a803f446c62240018002010c64a80a71752007c64980af193204b401f80af19320eec1cb8317015a316c02480a10bce062200fc36d015e32640218c950a9232842a5801f193d019615682d101420b543cd404396ae0224032400180860002032c06506c20f141a3830f1a85019605780639932152c64f4043993a02bc64c847f040d000664e8001192a029c5d48207009200fc0578c99077a0cac04c80890086214433883eb071e0e4c1cb80d9192d010e2fc80af19320ef41958221043a324464780430cea19cc32b86630bd2018c64b82e7072642d4709837d084631142188c11052204ba031c0af1932026404382e31b7a321c0d98de518720804148806300c90b8e1c7839705c5010e19580af193202640448b5707d60e3c1c98043192d0b8e64982eb1b8904b62a48ca081b33f246494043870e3a4406c4001993a) (q (ReplayFast.packedGroup 6 0x4fc12f826f051e008c3ca428f809e012c09f825f04de1fcc3ed8dcd0d2e1904296877a85031fd4296426f8b3a012c024827d085a09bc3b587df0f621f3420490f10f1614b431d863f0cfe18547c090010f4a1fb43e088e10e1d09be2ce842d04fa174413386970c8209bc29690f1050109be13386910d1219fc3b487610eca10342328f811ada09bc3b8428184ce1a44344867f0f0e1e243c1840b08ca3e046b6878d04df166c0a942678096013c6e68d0d0f95097e09f87fd0fd61f84206804b009e10ec02e86970c8214b4807800e848b012c0268b2682df012c0248dea827f012c0248245027e1dec0b787950a5a18fc30a825f0e2e1e943ed425f8ef605bc3ca852d0c7a1b0412f88051b9e203212fc2a70b9a1614128416f8b9a0ae43e287e904be1c5c3ea85c302de3ab212fc77b009601243ed80cd1ea21e9209fc13f0b9a167413e842d21e239cc3b287610eb613ec2bf8830827f04fc12f826684db13a4836426784da012c024900f04ce14b4124863b0c7e356430a87a51f861caa133c04b00921e1c06687a51abe099a136c26d201e1c1a136c52d049218ec6ac8fc30df904fe09e85830b9a023409f84a50e0104fe025804904de04fc136861084df16042ce85cd019a09f421690f11ce61eb43c384fb106109b633f8d5904ae159c20e84a50e91099e13e90f10f0e09966b78788848b1ff412284a50e99091602e825f0e2209140258049008603343d28e830c21097e2c185cd054e094609e8eaa848b072439942378b1a00d2110c54d2082120210ec65b043106fe0df82c50b85086e6c4856104aa2a9a10bcb310b79084e190832700660eda103c1cd09fe37ca102c2a11f760b147db8f5f02f212142e141ff89ce36747d341f991ca20840c0892683e7051411d901483e3169437741e18a3a35520e3cd81001d04ce84681331b0906d6216859c83631ecc02041a7819a073412d84b9083e18ca0d1c1c9021106762c081090b4e071432090890421065622f81d4831f0bb4193418d8ba609ba0c4c4a9113903860bb828e80ff038403f41878afe18a20c1c609033905d62c28a9e82df06840c6416b8ad60b5a0b0c36f2141057612f869c829b0334205810d1f8a3fe41ad414580fa053409a85c9028a2364153827d1b2105160a288f1114622e42c0814d02ba118422d88e90f5623ba0aec1350b9205340ea823f1141053640b810511d6228c12888b8828b173c09a41398af6230a09ac8f7025f04144d3412d8b0217740e48f1282472ab402140ff8946392a02ec77900ba03fc091857b1f99048e2528a008237145c80341158a2e3aea087d0e30ef103fe83289be81f31724161405d80ba230207bc3151cdd03ae85786dc80bb08ec4a1405b86f6043484e835b1b0a0584318862b0c661b046ae86370c2a0fe421c8de9027e158c207841103e207cc02e805b0a520f242eb40e98b021bba071c5851d7103563529102813f0ad4060400f813e003a055d1330aba454a04fc0e91422038c002809f008602ac51280d5038a01042cc8a44815702ac5228017047e254a055c0ab135d027e04f89ae81d326bc021827701c60334302883e81c700140219129146d035677a89ae816f102476b400f801e292a04fc09f107d02ae7d9859512a61b7435883b9038a3954524400f801e284412088d0813f0334021400f8b3a28dc13e842d1436003c04f8a470d021af42658a48813f010c204841d0192027a007c9af1436010c00788d0813f0af451b859d085a286c468827d008626bc0078a47066a1744716883f019a24dc5f5400f8ba2166c7398a4509f61cb2004c0091442027a004c09f0ca215048348e53024600242ba8471015e025a004c09f1ca6048c305862d0012027c091800f0ca2150423785cb0b8a41a4729811510de05dc2da816a8013003c04f8e5320d20024237830b0ca215042e585c50c12115c2288177012e1d9c01a809f08de0c2c09186510a82394c2e585c508ae11440bb83f1001e41a400480970ece0fbc0b585b90c120f7c29c80b709f6385c09b400f8616027c237860b0c12394c22b90d70156003c22680e301fe03a406a80ea81c712a426f8ba30a6214cc0898136801f027c05584a90b0a115c23790d70c1603e484c800f0d6e137c1d1886e801f027c30580f921321db421490c90156161483480e310de14c41fb800e81c7027c304860b08ae02ac2e581d508de394c2148d3d0952161418585c50aea3d4c0a2865904ca16f427a84c7008204da055c30b013e19442a0846f0b96171430586091ca6115c1468f5f0732038c1f780ab07e2126c46580ff01d20354075844d1a7a3d8c00c81ff05023d8c00c8265006a372c43740eb83c23bb2071c46f0b96027c2e290690ca2394c0d19098813f027c8ac865108de172c7af828d1ca6115c0cd8245034503760e6892081b315f406bc5a30ccd034e22e8be2818b12a476380c503690346066822e818b421426740c1849619ea05ec34509a502de3518338815b0a8410c87b700e207dc00d40a9834e065415f9069012d02860c180a5090d02662c287be81030a7c0fa82b7053101de118827280eb102c0874065800a1652031c461055201cc0b7821680c3161c47984e08087010c484824114dd010e0218279007e10144c1404395e2168457980050b221624571403f8476242201ac03f1082) (ReplayFast.packedGroup 6 0x144c5534027804e05f40c4c241028905f652d88a31546273413e90f114323dbc29588fc82df404c4548960828f08b4874413f8ef2073459240bb963a226c52990a3162102ce39888c880cf21d40204063920e2bac03380631459019e57581cd0a16019c7c88aee80cf403c1208a6c80c716948a9404f9c7e090c14f9086809b002458f404b821207a471e40498192018a023c049008e01343e480b30dba19340c487d6808f01240338005008e051c6e740478096013c02387f70012172c05987f10dba18e4347813f0fce02ec7af404780ce001402380490ef23ecc3a9816f0e2a1cec6e9416f80ce0014024815387d23e42026c067000a01340a3cf1d0d8901362d080670af6013c026852f0aae3772024c04902a602cc36e863900ce01340a38ddf027d051e0a385850092054c05986dd0c9a183c0338047009a08fc6ef87530ea20a840b786430fee374c6f38715002e1f220a3c04902a6019c0268ddf100104f61258fb7034a0a742d786a50b8903862548585012a15040f184f309f2146417a404981661b7431c8049058a05f40708feb080e019c16582cd058a0ab433e86390b1a012c0268147001204f40df8261038210bc0fe81dd20fe204417e841b050e1e1a0fec04b009e01346578825189507062548067000a013c0268519048e0cf40e08f2b196106fe03380050b1a01340df842f0a32070465241bf8096013c6658825189d038605986dd0c72019c02482c502fa00142c6804d04ba09ac0a38ca3194a00244b3404981661b74023823f037e01240708752837f03843bc40498d1e18e4307804b009e012429680e10fae1e446e687a51d461fc40908714833f35cc1c6404780ce011c0324189809e012459f417d8ee214b43c641478d1e18e4025804f028e0624296817c83131a3c31c87870a5a051a0becdcd0f15051e025804f028d05be347864d009e01240be87f1001211640b7417d8096013c3de416f8fee37643e440e18b42451c033404781c21b7402381fd1b9e019c3bc850f0e7d04fe0be8778808f1b7409f80470dba04fc3bc40478dba05bc31c852d008d05f62968790808f1e442c28047053e092c6fe8d4f056a17343ce8e7d1f9e40bc39f823b09521d4c17280d4827f07f409f416f83fa200409fd0dd0af1038603387a70b42164c3d040b380ca019e05980e1027e02cc03386110cfe1d743cf8f090f4102ce059823f04821c6a0a3c76b1b9a1d92033c067027e1c24059870104721bf205dc463087902ce0a380b300ce04fc025804f009202ec3b5875d0e0a01743b2840b0302195205dc16f028e02ec059813f029205f4066877505021e2a0bec7cd00861e7c133868d1ba505be0a380bb0166019c025804f0e1e1c2c6e686970c8214b438381498b920812070c067027e012c024870901c21d720a3c5cf017502ce05980bb00ce04fc00487050eba01746e981810c2a19242a98148816702cc05d858300ce00242e48147001e0a847dd8fb7058a092c7af844701aa07d40df905f09da14f20a3c16f016604fc0a3877f0f0e374c06686110cfe09920a3c13d017617242c182a1028d05be05980bb0b06019c38385c9054204f40a3c19f023f3eec2218f5e8167019c2d2811f0e0a1604059411f823e012c024800900ba051c021411f823e02ec025804d1ba6183431b8287055a05266e986170d563d0c2319096823f019c09f804b0092047c3844147888214b208fc75d0a5a18fc30a80e18f4a1e7a05dc80d017604fc3d480670e2e168407086ef0c2a374c00487fc81c316043bd40bb8fe61f6c033871700960124137804b009e18346ae825e80cf019c05d8757027e08fc3d440bb8176002403387f301c21a4c360880d00ce04c48ad80bb1b9e20142c2853322390386033804b009e097a05dc0670ef61ff405d87f30b46160468d804b0cf21fa205dc0670176400c3ca40bb80ce09143bd40b39a6614b2033c5cf00cd01b62bb82971d32031c20b406780da019c7cd406d80da019c025804d016609ec62340b38b92271a036c5c900ce271c0c485c90b06051c0a4816e80cf013c024804d00ce01b408f80bb01c22ebc0598f431e8e290484140e19fc202ec03680670b0605f47fa87d91e8603841c2417d8176047c03686691f4d02ee08f806d00ce012c024804d017605e40be80b3172e19a433740bb80da047c033902d0b0602cc6b18e0b0f0a00542bb847b0092013c0268baf012a0f741ec8f990176054a08fc19700ce013c024811f04f62ed208fc06d023d0626024804d04f62eb208fc2f907160bdc7c740bb89ba07945d5406d8552160c2e4825080cf0aa42c185c904a2019c036804b009a047c05d878b164e1daa05dc04b009e168c05d8dcc823f012c0268787164e1d9205dc6950afa1bba036c0670096013c036878d0fda1dc4296863f0d2a37343e9406d80ce0a3c039811f0b92012c027804d1fc608ac62440678b920a3c0398583008e012c027804d00ce3f8c6248b411686082c036818902a602ec3e48df70fed01b60238583051e1724033804b009e013414887ed0a9e2002033c06700da0aa450384150bca083423b8299058e025a148c0730afa012c027804d1fc62d0c3768e971aba1f5c6e687f0851f17240a482a90b0605be09e85bc827f04fc6f6852b0e2e20343ed877b0b4205ba137c7a50ef5097e6e687da827f)))) (q (q (ReplayFast.packedGroup 6 0x1fc1cc80fb0ecd01fe22f819b0b96075403e828d00121be4430808700fe096404a84730f31055e0838b868257117c1a585cb03aa04ac5b68cd31a460c840ab82c51ebe092c0db848d05ea21220abc45f03360a341a582a900121d3c0ab412b88be172c0ea852481db035c2e5800900ca1b7433e868f03263d7c1518fbb08c6042c076810b00ca1b74347800901d608fc35f8437202503b607680c5130226248008f0712ea062c4ca40ed9f1210da06bc0eb0256019436e80090af603b403080d7201503b6076819f0b9603ac09581c70ca60aac7af8463007e019436d86870dba0014004857b03f607f455680d7018a21e46b6888883fb019436e80eb001215ec333823f0b4626f20fdc57b03f61344333419f8b9603ac09581c70ca60aac16281b7001209140cf83f283f72ab441788291ada209a076c0650dba00242bd81fb0cce168c07689f683f704ac0028065001203ac36e857b0cce1b7c2d180c5060e402c03041c78bbe1ecc089412b8256064e00487ee82570a3400285cb001207f415082c5050a44442c285b310aa170c0db902f018204ac0c984e909de3bc4436807d00fe2e1c316811281df0a8c88e4077838e16740fd80ef057a1e7403b86ba83f716742cb8eb6838f071c75b84e90f39071e2ce8279057a03bc13940e59cd64494072415782ae3a4c0ad41b78b8a0f742e141b19efe084a0c6cb190ccd061e15e861b04ee06da09ec2ef142504e683482bf057238fc886818d08e903ae2958023000a36242d285a10eee361c26140e18b1615a2063c10706fd019e0e3805c8083010453f8241122d010606389f111322b9c0708b0900ce26343f280651ece1b7443f85e1002e01040e28d81041a28e2070c89913e2019436e86b1000a245c0e68e55161d031e0da859d018e10ac58240c7914616744f885810b9a3adc27d859721e220c451c40679dea072448b4061812629dc063806114e603840338a7081c326e4049914b14ed0186070809314ee01842518a7480c3001403080c700ca1b742f089b911b6079c6c08a0b054222ec53a40e18a7629d2063d01712b9024e2e78092817311f4049ceb3085a010c52b85c92116236c28a87130b4229d2048c7451cb2078a036c62f0ace44c201fc5df036203ac03682010bbe1614254824b0aee101c29882c501c204f46f284d305fa07ec03286dd0cfa002420d8091007d01b62ef8005012601b4020409381d6019c7f685850952092c2bb840700ca1b7433e8531058a038409e8de509a60bf420d80b904822572036c1c50271019e254821b01d61d642c2824b01260cec150853300ce0994806806c81270744258406d802e0a842998585049615dc1628fbb040a01b40638d0f0b5a270c04983ac81d703ac0c340b9817222920c3c5df04b6099400b85310952019436e867d04aa071426982fd04ce07240c388cc84cf20d44a6425580ca1b742f082550bbd09960d885de84b7177c03286dd0bc2096c02081c504ab09542b0855b1f2d096e03286dd04b642bc132409988ba0262132ca2b0b123e8451940eb81d6019212dc5310952096c0e284d3063e0bf403388690bbe019436e867d000a2ab425485850836354c203870d20ed096e2ef80650dba17846c0825504b6156c7d08d8680cf177c25487b300cd086e0e98eff00810246002809107ce165411d823f0dc6178c2a685390f3a23942d085108123001410087b3134e168c08280910272019c0e48573095a1ebc790800504ca086a09cc1390aaa158468c4265800a362455385a103920efa02dc58510c5011e023805a84bf011c2ec425d808e1ca2129c047069d094602385d681bf011c06f4247808e175210dc5950dba178410d404b8b020f9402541e3a2a607347f341b79e3e0b520bcc59b0b560f4a0bbc17702f23d0a031c4b3036e018c4f141dd860e14242be85c906960f1c38941b7818a0c1c284834b078e19920bec241117d05ce0b98eac826b092454b40ed95d63d9c44340c582fa02440ee80c5026a06c2073c0e701da056a09ac1350542005c0db8f25058a3edc71180c0836f05f400b81e2826b05f409a8017048e078a09ac17d0dee009c4ff81b714b6090409a41b7808207140db8d610dba17846c08a0f0482233a0dbc5330aaa06dc12842478a6600142ca86dd0bc2091c128c55b160209540e29148848f3e844458f6715d909162e5858500ce01042b984ab07e60fd426641fd8b960a34162824b050a170c0608d0f17221ffa062c091018a0772043c0870112416a062c0c5000a2c646c440c580fa05f40628739207d031628380c50a1e07f42c742438a0e40fc2aa8ad913663f920fec8fb0612241a062c2a11f6e07d40fb828504960b1412981fd0a1e03120f1caa311fa3c8a0eec02703c607740118a42841b092c17241dd804e05f47e989ff0b4e18d429581dc83fb046408e806e83c7009c0e5c1cb15150776446909f15dd072e1208920812302440b741bf9ffa265a048c17d004e02440828ab90046286412481bf10be2e7455141bf80fa23844358040812302440df40c590323d9c48340918046070404888cf04762542048ce7d057a186c2e681cb0d5234d416d85b90122161428c80c48397244c6b086dd0bc236040e2804100ce3cdc1f941bf837e07064cb823b124106fe0df81cb213506fe48f823b132905f601389fb117e) (q (ReplayFast.packedGroup 6 0x3d438c80c901a201f42c285b50b0616c45a88b8706e60d941b78b7f16ee2dd447a82190422029c08080f1045a2d2c59c815f016a036c5c18d3900fe13a439b410f800a01f42c184fb02262d4404f81e904c2040413b810f11cd044e068835f0a962dfa04fcb5b170e15ac2c18b7709ea027a068c5b50b621ae4438807d020e03445a8410f96e20b445a540f5821e03d403e410f820e01f2082c10701eb03ec59940ed815e44da03ec58501da2d9403e801b01ea0d4c1a88b5d0de22d8207ac07d0b0a160c0e1407d81ea01f45b640f581da152c5b240ed81da0dc45b440ed8b0a160c0c240d98b0616140b340d18b0a160c05bc00511e902c65c08549171902b62c2856b0b0613c427e40a3840200d204fc4db1131027669c827481272e1c0838b6c80ff2ce45a58b7f16b62dc45bb8b330146089c1dd825c80fb0dd45b440318b0a160c018406b81fa040c3a7874a803701ac03e85c9023601ac03f8145003612941208a6080ff01f40358145003607cc89e900f13a625bc0d18a1e80e304f451e401b803605140c480710476256a038c01b031201ac26b80f9141226dc2c0806b0b9201f42e7809314ba228c7b780cd108e005c1128a550f56031200dc06b0b3a10ac035816900d6129400d85bb00e1006e0a2801b047624e200dc07f00d637c403581450036228c11d894b013a209a03fc5b90b5616dc03e89dd00fe07ca04ac50b20f501fe2dc807188ce01ae097806b03122992035c06b13ae01c44338581020a169c31a807f1446427c554407f80e20a9403e85cd01c60ae42c2824b1a9e1e7473e811f00fe1a945c8809e80e301c451186f71f3501c64eb81450dee068c4b9406b828a08ec4b9403f89460382008c011000a173c57b4011800a2bdc2e4801100fa10b481940118022168457a401192160d2c0028af70b921d7c28a8010803701ac2e881b51d6e13ec00d875f0021006e0da913d00e2279c01f89e1066a010c1f385d110c2006a038c03f0ba23adc27d80430b021c4a01fc071036a051401f89c880e306d489e827d21e2010c50b8a2b146208f4519406b84fa43c43bb403f834612944b4401b84fa061c661401180861c4c03e400d802212cc006807d00360c1c3bc81dd0a12223c0d38926803712cc03e8307000a226c3bc8933027e3b7a006c00d002200143bc873516223c3c05b400d836a0032008c00d000a2bec02185cd096606d413e8eb700fa43c427d87770afa1c4a006c00d00c20904487400d8022001454a800c8023389c006c779000a0044323800d16422a4c44d873503021de400280d11e623e9488782d305fa0c24529814102160ab457080591f760a147c385b90b5e16d42dd83b51ebe170c3b98146801b1de400d800d039a3f9c896400d8ef2003441081f90ac20924186910f11aa0acc458401b8b92160c3bc857d0c6218d46ac86b50b4e215c2d1855d0b4a0c2403184b7039a1b9c46a8425120100463bc857d0bc2199c7128561039a003618e8256800b0014008801b012a00344d385a100d608d43bc400d801a00fa00dcf67154d0046075806100220014120890f121a16841e0400d812a019436e85e10af6003400d8011058a092c03885c30a7a1f1c11880f10c4101c612582c50b5e3edc41686f2801b02542c280650dba00442998071058a092c88882a104d20a1403f829502ba07dc060812701ea05d4089800d015901fe1508de080e317842bd801b8036199a01fc011012a00fc44a8401112500fe2ef8f6701d60184120890a802300fc04a857b002201f400280650dba1b9435380710bbe01fc871889480ff03ac03f81231ece3d14030407180ca1b742bd810f002201f403880650dba19f43588005002201f404a8f07155a1434440407181d601fc030804300ca1b9435386e30bc61b74002809507ce02c44568487058a060441d4011812a00440e3406b8b423bd43bc4011812a03ac03286dd0bc2269c00d8011046d006e2d285610b4239ec6c382568023025403286dd0d1e15ec162824b22220a1414a81f500360364035812b1ebe16b40088125031901ae04a80650dba1a3c00d80d9058a092c14a81f5050a444429a857b1e6a170c0bd86a50b5216b41f68e03076601c4425818c80370b14125829503ee07d4142810b22220d2c1bb801b1e6a118c22484390189006e150853507ae03b41f681af00d63d3418981270636006a076c2c9024a16a41fa40d9858a092c14a81f5050a444404a80650dba0d2c076812b1ebe16b4008812501b20312008c53507da00440d7412b858a092c14a81f5050a444429a817b0d4a0fb40d7806b07661a2c2d98b91018103b6162824b052a07d414291110a6a019436e86b1000a025479a85c302f61a942d485ad07da120c2bb40d780ba366c0074095812a15c400b8264812b15c403286dd0af6025480180d70486063206bc07f0ae202540d281f7029e0aa47dd811d0496046488882c500ca1b9435386e30bc61b74002806f00fa035c058c4bb0162010a06bc571203a0252058c3e70441025603286dd0af60254058903f000a054c73d40b180ca1b74002857b012a199c2c785a50b421ddc1848a26812b1b24333407f81ae03b41548e2b00fe019437185e3000a117c2e580b10c26108489f407f81ae03b41548e2b000a117c2e581d50b1a01f40cd812b0a4a055c691911d0642) (ReplayFast.packedGroup 6 0x2c32080c12103321aca040c45b1406201c2ed8adf020a040452781210faa415404082dd07aa05cc04b410188b6169437685a70c6e18d42d2819902022c7c15385cd125a012c7368522820b06640808b1f15be0a9c22d880715ee2c343e28a4f0b4a22b473391130d421b3c23180c909823ccc6848767035e13f2080c0ef01f70a9c82280d31b06060a075caf708fa01342d285db01d62a3c2ee86ef0cfe1a540138e7d08c60684153845f1e4d03ae16780fb055a310c23180eb01f311f402680270b9602b454c80f881f7280c547845f026203ac8ad87b481f32bdc2ed89ec81eb280c476810881e3160437640eb81d62682077c9a11406176c07788971f36293c2d282490bba35647e1892c81df2bdc50180cd0bb603bc2ee867f13a103be4d085a5149e008c075c23f151d032e08581ed0a9d028e5018f6f019e032c204845b151e09242d285db1006028c4d0915b1bf641e456f810b1cce1ed47388e29164e11a415781ad05fe0942055c0c91ede2bda052c53508ba029204fc2a110a902464dd809f14fa02ac2ae809111b902ae4dd809f14fa454c46e409f81d62a044dd858101de299c46e80ab14f60f9407884fb0a2a027a055c06111ba26ec0758a810b4202ac42683b110e503c607585a11c7a14e429d8727008103be4dd88dd01e2213454085a101dd03c600b886481df0184055c0cd015501266c08d85038a0122075c005150502ae0558a7d045e3cc417e8a0d22ba04b431781c512be156c8a28e5101f22a0a06ec009004d036e2d0806c805300a409e40d9805203ba061c029018503560148da2811b00a404640d380524472068c0290c4503160148da0817300a43c040b180522e42057c02921cd02b60148d22814f00a47b040a58052351a04ec029037501f6014857680e3017441c89b5215a27d2031c02904963e6c039900300e100c622c80278062009c0cc803100fa009c13c85d1054e0b7a013c02711be02740318a86813b009c03e85cf150a26f42c080310826283c0d1809d12c1009e013817c813f3ec400d402780c6009a049c5030035009e03e85cf01260b3c0b7807d004e00c408a801713d2160404e8b1300862b5448e8afd0a0a197a04ec07d0062045407c801700fa009c1a585c904f6401c4c784fb0e25024e11f807d006226543ec85c9004e2b5c1028aff12da21ec008407d800a27ec0498b1b01ba01f456d80931636031418289fb0a1212f2049c0930046072a049c92112e227fc1208a8b0052070429980310552031488e85cd0a2a1c4c58b407d95de03141a5803100fa005c2af8b1a80fb01f47cd803080fb0314577803112e212d458d801711c206fa03dc3e3003500c6002807b160622340188aef1f0a03343b78d6f0ac23902018c0050062173c4fd407b8b9e00c2032c307003500c603d8065006201f44de884f141e001454580b9019a3dbc53c407d82fa019403d807d0482206203ec181018a0f9c24382410d421784467909f120d01ee02e8065001e09242d28885173a010a032c029058a0194125807b162e19bc7a1891d0476024c4c9407b80ca01ec03e809d13fe438c58e409d80520b1412580310cde3d0c0b78093850a0a5406080f909da035203ec6a1018a0f9c1208ecd103101ee0188a8b029205ba032c0310af6019436e807b00fa438c544407b8af6019403d86dc80fb031403286e50d4e1b742bd83e721c6121c0c0888a80f7438c58a40458052034a018c19101d61bdc0e040298b0a160c0228525008a00a401885850ad6160c1ba83650a3e13e41318b68808b00c403d804506e200c4058803106c602b203dc02901e616142c18092805316142c1802900f601f4049c14b170d01f687f807b806200a45c5807d06e601ea03ec029006201165c58547170d00a601480310b0a160c022807d1ee601fc27e8031016101fe057848d1b5101f61ba90fe808b00a42b783631b3e041c07e804509d609c2022c029006213dc010874f012500a601480310b5201f42d98107020204145c58b3917062d2c24a80b504460f2469280df08462dda014c031005201f42c28583008a0dc41af809f170d011606c802980fa02bc1b98d310b6616142da85b10e9e011410c80290126041c080810516a22cbc03f8b4a812716c42da82190b6616142d48b69169a085c5968103169201fe0ad90fc80fb16142c1809300fa01fc04e80310b0a160c1b18b7b013f3dcc27e409380620cb40498f73013e2e2c59c8b83170e108c26c8040813f024c04e836d020e00c45b78b3716d62d945b68b5d044605b40528252813b16cc2d48583085e040c24b40938b0a160c03e807f86ea149203ec031171601ee2a48b7e806301f406880f1020e0274018837306ca0dbc5bb810516722dfc5ba8b83016a036a018c09300fa01fc06881070042001427d803106be027a018c4fb00fa01fc2c281d701f6040401080d1000a15ac2c184fd14d637d427a83db06ba01ec07a8dfb00620334082407b813a16c42c2807f03ae16d40158bcd043a16cc1d6807b1aad027603e85b10b6a01fc2c281d700562f3410e80f1014e38d4010856f013901ee03f802b00fa2f340d985b1020216d42c281d701f616cc0aa821d014e3bc471a856f0ada11340878097046601ea087c07d0b6a03ec2d985a90222171207ac07f004215ac7ab84f480ff01f4083810f000a))) (q (ReplayFast.packedGroup 6 0x20407180dd0132059c73e84630916052404f86610011027e0e680dd01f6174c0b8812f1d5a05340804081813e0294040409f806a13f4040809f02ce071c10381cc813f059c24f81c701b20374025840b12fd02060e3803502ce127c27e80b70102202c11d80b0810300d404f8e5b0101073607d8efb00e1071e0e38ded016607341528626839b08ec0b441cb848e179a08fc0751c5102ce059811e838f174c55741c3821e041c0e4804a838305bc8a8417587be126403d414580e204360ba80b080e3051c0df817d022201c46c686a1025639f4054c0dd0d3e0172038c1bf025605f40888085021a01c40878779054a17340a2837b1fe21a4c3608e7902ce000e054800280e305f408885a50dda357403841bf82fa04442d280850dda35740a380d10062043c08691171c31006e1aa801a83770cc400d41b78666006a0d9c32f003506b61a6801a834f0f9c00d419f866a006a0ccc431082d064e2188d62804f1144013419188aa009a0c6c445004d062e1c18026831311dc01341878892009a0c2c43f004d060e223802682430484013418188b6009a0bfc51b03fd03be1ab80ee81db0dcc076403b8076097a061c24f018505f6011814682eb08e40404173847602020a1c14b048202ca091c125024605c40a1828482df142400d416d81c2049a09ac1d906323d94409404d826a027a002c005009900d6002803480e3001403840b3800a02ca00fc005003d05a600288f882cf001444c415d800a1cba0adc00514c50566002894682af00143924155800a272a09bc005026d054e0029126829700143a14149800a39820a3c00520b10516002877c828300143aa413f800a2ba209ec005147504ee00289f48273001450a4131800a2a32097c00515a104b6002897c825700144ef4127800a2b4a092c00514d1048e0028adc823f0014411411b800a224208ac0051065044e00289c4822300144da410f800a27aa084c0051251041e0028986820b00144cf4101800a28a207cc00512b103d60028a3481e300143cb40ef800a2162075c0051089036e00288d681b3001448140c1800a264205dc005123502c60028948813f00144594085800a20e2040c0051191013e0028882809700144884049800a21da022c5dd0dda356431b80488013001402280851526012c529828b000a02c40428a9301c6012c529829f00121734125811f009d012e00280808013001400480851526173402280bb0096027c52940bb800a0214549804500961354529409f813e04e43dd40b1800a24cc09f80b1164200140428a930176008c52940bb800a0024013808515261734022889b0ef209fc6c0810d0c561b1c6ae8ff9017502c60028035008a11f40064085800a0212051c2c5017e0a342e5800904963a8404f80c11a1e02c429e4085848224ca040c779008a2bec39a8f6f1621012e0028009004e172c3bc80451136053457d4045800a0204549877901b6294c12489cb1ce2012c0224081800a24cc00280851642028c570877901b6294c4e585810101028e00285cd01b6294c3bc88e1015a00d44d281cf02110216002808515260a9c05185cb0005021602580848147001404281a10145021600280db14a61de404289a5006a073c6c08d59000a1de406d89cb122902160028009004e172c3bc80db14a609244e5880f010a065401a83991622226420686d881472a4c025c04b004e036c051404b800a1de48018a5301b20ab4078800514a6272c0048b210ef2160400b8ae10dde0f9435380eb0b8e14e4025893281d700140048fff1641028e00280f5002e2b841548a53139603bc59087790b021bbc1f28f310d2a032405180eb0dde19b4154810b02b241e402c817f1bb210cc85940f5800a294c3bc80f1934a068c49940ef800a172c0ca823f1349036e00290031fa6009c1518fbb02160b143bc80f11aba036c59080eb8cf22c4206dc005188638c458840d984fe1de40028a531396160411f86eb01e2169c4d2817f0c6e18d4154819d0b6e148a063c021018d01f6125807c810f08ec1208964810b0214043408d811a009a055c3770143113401340758606006a026d0051291011609f8932806b00d456f8045163e02ac5018a8f15ee0f940268075112d013601a8045163e176c02680270b461bb46ae80a0814716dc2d68941033901d67708b0c808b00d402288970b96002401380a3149e168c2ed86ed1aba3d7c2318aa0808b201c586819b08be002401385a30b9600d456f8af7008a036429b887b01f2006c2318df9041101160758a4e806b01d42e58035015a03ba01ac0750012009c2e580ab112e028c5278045006901d603a804d112e280c57b80cd01b62c9203ac5db004e168c07a81011f364384376867f1aba01d40084101804e02ac58f8a03112e293457b80cd161a04ec4e840f5804e02ac5018a4f01ea225c5268d5b15ed03d65278027140603bc1dc81c51b0218ac3198d5d0d0601d457b40ab8dee008c05540a39406053457b40a195323e72040c04b0a7220dc799404d81de400c5278081151e03d415885a5009a2c3450185db02622bdc7b781090dde03240e286a70772028456f8905014503d65019003149e020454785db08b609242d2810901e2169c37586370c6a05fc141852304060aa44d04081810203ba055c0f5149d02060408101033237ec5018a4f0156) (q (ReplayFast.packedGroup 6 0x168401180e90d0600d411d80b2806b17f40e48d6f0175009e011810702d235bc06040238b02007c00185cd11c202b401a80090942008c04a804c8047007c00188e100c6173405680f9001200d40ad8f74803f008c00f80271df60512013c09f001216840138567081218bc00f80cd009d00be032802e804f007c07f80090b4244c2011c01f0296018404880090b42444a00fc00300c6007c08881390046005c01a811900c60552011c23f01f1007e0a38efb026e1694022401b9aa6197400d400380063bec01f80710009000e01f80590092007c00185a5004e011c77d86ed0c6e17746ac80230b9a399c70784630b8a0ab40994059803e000c2d2847d004e00fc02383e504923bec33386a10bba19fc01185cd0812387c3b78035017217042e28539055a002402c84a70229011e09780eb222500fe2958022804f008c0238efb003e173400185a5027e04ec09383e50bba3564004803f0f461b0433582490b4a36045ce81c5009e009c04680bb0a66078c01a4059803e0f9429980230006169477d82a50b9a09fc71e84fb1a5e08ac49d4047800604ec06081a30175006e0cf80930035008e00185a51df6177433f8023008e04bc6a98126808f000c2d28efb0bba35640a380231b02071409780470dda0bf403780d922a600d45528e2102ce12740b640238046007c77d80590f5604fa02cc0030b4a3bec00f85dd1ab2051c6c081c500460f9402386ad0d8219ac0048027a0520dec17e83091cf203dc01a40238006051c02385a51df61bb42ee867f1ab2009c0308d81038a024470f8d53006a0bf401140278006051c12485a5004e18bc12080b2804f007c00185a51df61bbc353869f00ce007c00181470492169477d86ed0c6e1ab4335862f0192009c085908d05a2383a013c5a5004e0ddc6ec8059120a0542023c0030b4a007c77d86ef0d4e011c09580d3021e035c033807300ea101c05480ab0da5011e0048047006a055c0e0404780063bec00f847d02b2002407d803f0b4a018477d8e0f060201240238107055214cc168819c808f169477d85dd1ab2360410081c2807f169437686370bba19fc356866b00e601d47078e67215244ec369839f1aa638a40b1809b08c6033c1bb837908da101c34d81910bd2042c144805e805f05bc3324023954a002401f8166803f007c37b801f0046002401780350bb6000c02380dd06f616943768e8d1aba14e408d4047800604ac04a80d8805f172c0018195005e04ac0758f30805f172c0ca80dd0006002401781671df601c425485330b4a1ab4435866b09a6452417e807b205100be06e837b0006169429d8e790d821e8c35680850aa2297a011c1310482042200fc02f003e000c004804700da04b43d18f310cd6032406e837b0b0205240ae8fcb0336042c0a88059004501b602380dd0b96002400181ef0f46210c36082ad07c234540364047821a044a017c02f020a08ec084402f801200bc0048173000607bc0e380dd1b0a06f431882ad0d8202fc29c8d1500dd00be0e380dd000602c4096814101c636141bd86310c56011c3608d5d022a14a4153845f0342158c21a843b08c6042c017402983120282011c5270736118c0ba40038006008c014406d824a08e406c4023804604da014c00301f208ec06d40038052000c09c824101b5000e01480f10b9a0a940368003010101b60048029020201b400783e5054a173409e80a301ea00d40ad8956814704f400789dd1fa20602036c1110b4203d4052806c80531bdc01480090146032c07fc14302a6052a065c2a11f6e07b4142810b058a00a40be85810b4203742d386350dde1a9c34181230c5e03fc42d85651d4e14e440483950722171c6f580b8814705f42c080290012168405180cb06f603ac09140cb85420a140658fb6814700a4051411b8b9617040a48ff68233454c06d40ff80920184114804281ef2a940b340eb825e03340b840e7834e0172071d0dd026d035e08f810e81a7051408940b99ffe046a052c0eb019a03d2033c067013f0184120804a80cf06042d1809f1df61bb46ae80670d9a002204fc46101f501ce03a8fae80cf16b423185c5055a3bec22f81810b4616dc03185bb00ce01cc232800f033a0172039c1810b4616dc03185bb0276067409e40678b46169c31a86ed0c6e01cc23280d700ce080c0824073812208fc060406f825a08ec06c402f805e117c0d090cd1bc61d1a031cf9b00530a8c01481a503da3eec090810b0012029429c8f3508c602e2014c1a503ee07d41518fbb023a092c08c829b013e14d4039846100c601bc01481b0817338344e7812e816f02246d640a5813e00d43c98008813f0a8c0be80b7013e029405c824b1ebe069479a811903da034c0b3893f035d034e29c85810652002205cc2a30172053c16040b983a6074415180b7013e029429980d3002e038c254824b1f760b1479a811d1ee202e407b90bb07f60564217826d1b2a333a071c1d1016e027c0f282a304963d7c0d282c504d209d42d6820b01cd02962998214813f0a8c299809f05fa118c069817d0b02002400b80a51f5e04ba052c5a106f638443698042813f05f4004809f01c614cc04480a502ce451473785f681f7049412080d881c70a8c29980d302f636b205bc1210509029629d85a10e3e03fa04fc01701b2005c1208023024902662d080088103) (ReplayFast.packedGroup 6 0xa00ac00d803f0046005c01580090006010c25f84c5002a00040228019013a3fbc02e874f033200c41d9804d004a011a000c621007e002400184c9000e008c015805d01e61d3c000827100ca03943b1816100b1000e00180f30055000e004800b007e000c00e826d04e5000e16280090072000c005803f005600340108c39001e058401a806b03d600f2007c10300550036004800d00560d64037804f0b7e02bc1768602801b00240448d2b007d000e004886d00160c8417e80170006004c018800d004a009c0c480a1058a00842ba818f025214fc61c80d5006602b40728501001e00a4008400f807e13ec325400d800600244368017001e00347af8128801b003c004832110da004c0188003003e0034023401f80120bac301400f80120c8443680130306003a009c00303260124865400f8012000c4368321007e00c40c3800f009e003427286210251003e0c38009064200c4001886d007e01f48608521001b005c0048321000e00ac8ab8d29012e424403485b901fa1242003c009000e004c193800d00a201540298009007e008c6a685310992118403c800f01ca00ec3a58702801b004c00383230013008c004805100ae020c04787d10806000420c81a70f8500260178009008200fc02582f309c60314006833f002e1b5c02185590e9e34f401183af00b500361628064801300bc16282ad005600fc011801700ba03cc07e810300021d3c00480430ebe01b400f802d00ca083c072850100c60034030401f858a008c032805a801300ac079802f058a0b3401f8023009e05ac3a7805f0042007c6d780b70011007e01180171c42134c4e380668013017c010874f0056008c01f805d000203f400f810301e60024063827105f6062c4f98035006d017e01580f302d6013c01782cb00e209c4126805f0112150a02fc74f058a008c2fb805e80e337fc2a1402f805601c4079802f1d2a02740224071805600fc00e84e901e609ca037c03f0dfe05aa00fc01f17d1005600a80a720fa030a02dc20f00b501b60158559018d019e298805a80cb06e4138826b04e5018e60a8be91762370c62e405980f6016201bc92b006d01860d68c8a80bf00ac00d84d31c4214c483f805a80bb01fc076802080b70fec000807b01ca01660d38976809f148401f404d803200540cc8185031a0eca01bc1a71029003e365800f006d00360068134800705dc001404b82fe000a024c1970005011e41e8002808b207400140438b36000a020c937000500f600680ee80770034045402f88a6000a015c6e90005009e8188002804b3f8400140219f4e000a00ec66f0005006e2168002802f172400140098da2000a002c27b000500060018001085a333a000c005000202242fb4001999e005c00d8009068e330c000803d01e603f43a7810318322fb45db816518c202d400e815f043e009401081b30376037a012cccf01e630640818c6101fa2fb43a78bb7000a00ac0d58116804309440db803a8037005c000803d000a333c01c855903ae32f41a0820119860b8407980fd0e9e040c0158c1917da2edc63081db016a00946da81ab0395005e01080058006003400d8017005e05e464681e903ce009c6688001010e13ac00240278006005c0178179191a079c0008e232141006e00b800d0482024200bc003005e05e45b18b67002e010404987dd1231005e001802f02f201142998ccf0856005c0218925033e006c66182fd0179005e006804516ce009c46288e3121a3b84204881f002e047c47f4045801a21cc01388af047e238a013c027000500be0018c8d199e10ac01781d916c62d9c02284630dc101160018b6316ce17246aa85c109f614e471e402d83be3b94016886d001616e48408bda805f333c100874f005e2eda01fcd55000500be07980fd020630640d48bec8047173c001400d800609e4006401f835a2faa007c4bf00b50036006840503ae43c400f802f004616945a790d50392073c469400d80061294001803f001a07840d38d5509f643c400785a1008a08ec46a4045a1e2140201fc003001a07840d38d5509f616940074023800600346aa84fb034e003e00f858100450036001800d054a174403b82bd05b1003600185cf21e2003c00f852b00863554006803f125e0114415899d1336128c84f862b01c2262a022c0031aaa14ac2e790f1001e007c006803f125e09240218045111e249c0e48685160d011600185cf21e2003c00f852b0086000c2e7823b124a206c29d84a3019a22f201fc9990476248a006c003003e092427d85cf001a3ac47ba88aa8053000c7f08e291f5e101c01440358e9e419a013c19f126e330a00fc02f003e00d401f875f004d00fe89e8002806b1bdc01f893d000627844f3819f0b9e24dc02e81a704fa2d7c01a403f800615fc2e7805d04fa43c4022803f126a169488b86e0808b000c2e780e6807f15fc01ac0030b9e09f4878805d1cfa118c24086a703e208ec45a40278006173c13e8d5509f643c402e89b1034e009a00fc003036a007a017c1b50005007e001857d04fa37b402e816f003e069c87889a9004f1694011ce3d095e1b8200fc065078e00ba004c0030a2e166c1748ed2800b067c66140038006002400240038012007c00180d11df611840df4009803e1bdc04c80090b0237240134009801208ec02540098012))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok22195 : (runProg 6 (evenMask 217) (s22195,get4 s22195 0) p22195).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1_H2_R1.H4 := by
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
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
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
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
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
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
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
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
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
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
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
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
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
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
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
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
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
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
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
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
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
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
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
  have Z1766 := (m.upC 34 0 [35, 32, 38] (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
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
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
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
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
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
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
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
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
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
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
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
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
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
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2530 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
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
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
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
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
  have Z2937 := (m.upC 56 0 [57, 24] (by decide))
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
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
  have Z2952 := (m.upC 56 1 [57, 40] (by decide))
  have Z2953 := (m.upC 56 1 [57, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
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
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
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
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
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
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z4051 := (m.poolC true [13, 19] [4] 0 0 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4147 := (m.poolC true [19, 37] [4] 0 0 (by decide))
  have Z4148 := (m.poolC true [19, 37] [4] 0 1 (by decide))
  have Z4151 := (m.poolC true [19, 41] [4] 0 0 (by decide))
  have Z4152 := (m.poolC true [19, 41] [4] 0 1 (by decide))
  have Z4156 := (m.poolC true [19, 42] [4] 0 1 (by decide))
  have Z4160 := (m.poolC true [19, 44] [4] 0 1 (by decide))
  have Z4163 := (m.poolC true [19, 47] [4] 0 0 (by decide))
  have Z4165 := (m.poolC true [19, 49] [2] 0 0 (by decide))
  have Z4167 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4175 := (m.poolC true [19, 52] [4] 0 0 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4245 := (m.poolC true [21, 59] [2] 0 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4265 := (m.poolC true [25, 35] [2] 0 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4375 := (m.poolC true [28, 35] [4] 0 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4421 := (m.poolC true [31, 35] [2] 0 0 (by decide))
  have Z4423 := (m.poolC true [31, 35] [4] 0 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4473 := (m.poolC true [35, 41] [2] 0 0 (by decide))
  have Z4475 := (m.poolC true [35, 41] [4] 0 0 (by decide))
  have Z4477 := (m.poolC true [35, 42] [2] 0 0 (by decide))
  have Z4483 := (m.poolC true [35, 44] [4] 0 0 (by decide))
  have Z4489 := (m.poolC true [35, 49] [2] 0 0 (by decide))
  have Z4491 := (m.poolC true [35, 49] [4] 0 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4495 := (m.poolC true [35, 50] [4] 0 0 (by decide))
  have Z4496 := (m.poolC true [35, 50] [4] 0 1 (by decide))
  have Z4499 := (m.poolC true [35, 52] [4] 0 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4591 := (m.poolC true [42, 44] [4] 0 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [4] 0 1 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4665 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4685 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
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
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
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
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [19, 42, 52] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5931 := (m.poolC false [36] [57, 60] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [57] 1 0 (by decide))
  have Z6039 := (m.poolC false [5, 12] [60] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6155 := (m.poolC false [9, 43] [60] 0 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 20] [57] 1 0 (by decide))
  have Z6247 := (m.poolC false [12, 20] [60] 0 0 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6269 := (m.poolC false [12, 36] [57] 0 0 (by decide))
  have Z6271 := (m.poolC false [12, 36] [60] 0 0 (by decide))
  have Z6275 := (m.poolC false [12, 39] [60] 0 0 (by decide))
  have Z6278 := (m.poolC false [12, 43] [57] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6363 := (m.poolC false [17, 27] [60] 0 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6387 := (m.poolC false [17, 43] [60] 0 0 (by decide))
  have Z6409 := (m.poolC false [18, 27] [57] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6411 := (m.poolC false [18, 27] [60] 0 0 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6541 := (m.poolC false [27, 34] [57] 0 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6549 := (m.poolC false [27, 39] [57] 0 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6551 := (m.poolC false [27, 39] [60] 0 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6611 := (m.poolC false [33, 39] [60] 0 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6639 := (m.poolC false [34, 43] [60] 0 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6659 := (m.poolC false [36, 43] [60] 0 0 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6691 := (m.poolC false [43, 46] [60] 0 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6695 := (m.poolC false [43, 51] [60] 0 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 20, 51] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 43, 54] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  intro h24 h28 h30 h44 h46 h54 h56 h64 h68 h76 h84 h90 h91 h106 h107 h117 h120 h127
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := posOk (f:=f) (i:=68) ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mpr h68)
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u4 := (R u68 Z141 68)
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u88 := (R u24 Z1182 24)
  have u27 := (R u91 Z1341 91)
  have u57 := Z2931
  have u121 := Z2932
  have u123 := (R u127 (R u121 (R u91 Z3057 91) 121) 127)
  have u62 := Z3177
  have u126 := Z3178
  have u63 := (R u127 Z3211 127)
  have u67 := (R u71 (R u68 (R u65 Z115 65) 68) 71)
  have u125 := (R u127 (R u126 (R u121 Z3151 121) 126) 127)
  have good : Claims4 f s22195 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z4679 u117 117),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1076,(R Z5401 u90 90),Z1076,Z1076⟩,⟨(R Z2080 u120 120),Z7166,(R Z2080 u120 120),(R Z2080 u120 120)⟩,Z3425⟩,⟨⟨(R u7 Z317 7),(R (R Z5025 u107 107) u117 117),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1461,(R (R Z5621 u107 107) u117 117),Z1461,Z1461⟩,⟨(R (R (R Z2475 u44 44) u46 46) u64 64),Z7482,(R (R (R Z2475 u44 44) u46 46) u64 64),(R (R (R Z2475 u44 44) u46 46) u64 64)⟩,Z3712⟩,⟨⟨(R u76 (R u68 Z589 68) 76),(R (R Z5144 u84 84) u117 117),(R u76 (R u68 Z589 68) 76),(R u76 (R u68 Z589 68) 76)⟩,⟨Z1718,(R Z5791 u107 107),Z1718,Z1718⟩,⟨(R u56 Z2671 56),(R Z7838 u44 44),(R u56 Z2671 56),(R u56 Z2671 56)⟩,Z4055⟩,⟨⟨Z774,(R Z5269 u106 106),Z774,Z774⟩,⟨Z1899,Z6682,Z1899,Z1899⟩,(R u62 (R u57 Z2972 57) 62),Z4372⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4917 u84 84) u117 117),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u24 (R u7 Z1137 7) 24),(R Z5528 u117 117),(R u24 (R u7 Z1137 7) 24),(R u24 (R u7 Z1137 7) 24)⟩,⟨(R (R Z2162 u44 44) u46 46),Z7271,(R (R Z2162 u44 44) u46 46),(R (R Z2162 u44 44) u46 46)⟩,Z3512⟩,⟨⟨(R u24 (R u7 Z342 7) 24),(R Z5061 u84 84),(R u24 (R u7 Z342 7) 24),(R u24 (R u7 Z342 7) 24)⟩,⟨(R u126 Z1535 126),(R (R Z5663 u106 106) u107 107),(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨(R u57 Z2512 57),(R Z7596 u28 28),(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3759⟩,⟨⟨Z635,(R Z5170 u84 84),Z635,Z635⟩,⟨(R Z1759 u106 106),(R Z5848 u117 117),(R Z1759 u106 106),(R Z1759 u106 106)⟩,(R (R Z2715 u84 84) u120 120),(R (R Z4128 u84 84) u90 90)⟩,⟨⟨Z800,Z5301,Z800,Z800⟩,⟨Z1951,(R Z6936 u28 28),Z1951,Z1951⟩,(R u62 (R u57 Z3129 57) 62),(R Z4435 u107 107)⟩⟩,⟨⟨⟨(R u76 (R u68 Z182 68) 76),Z4973,(R u76 (R u68 Z182 68) 76),(R u76 (R u68 Z182 68) 76)⟩,⟨(R u56 (R u24 Z1200 24) 56),(R Z5562 u117 117),(R u56 (R u24 Z1200 24) 56),(R u56 (R u24 Z1200 24) 56)⟩,⟨Z2323,Z7302,Z2323,Z2323⟩,Z3596⟩,⟨⟨(R u65 Z424 65),(R (R Z5081 u84 84) u90 90),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u91 Z1590 91),Z5693,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2590,(R Z7746 u28 28),Z2590,Z2590⟩,Z3801⟩,⟨⟨(R (R Z678 u30 30) u46 46),(R Z5200 u90 90),(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨(R (R Z1813 u67 67) u107 107),Z6269,(R (R Z1813 u67 67) u107 107),(R (R Z1813 u67 67) u107 107)⟩,(R u127 Z2869 127),(R (R Z4176 u84 84) u117 117)⟩,⟨⟨(R u65 Z856 65),(R Z5346 u90 90),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u7 Z1990 7),Z7015,(R u7 Z1990 7),(R u7 Z1990 7)⟩,(R u127 (R (R Z3258 u123 123) u125 125) 127),Z4523⟩⟩,⟨⟨⟨Z269,Z4995,Z269,Z269⟩,⟨(R u91 Z1372 91),Z5593,(R u91 Z1372 91),(R u91 Z1372 91)⟩,⟨(R u126 Z2394 126),(R Z7448 u28 28),(R u126 Z2394 126),(R u126 Z2394 126)⟩,Z3658⟩,⟨⟨(R u91 (R u76 Z522 76) 91),(R Z5121 u84 84),(R u91 (R u76 Z522 76) 91),(R u91 (R u76 Z522 76) 91)⟩,⟨(R u1 Z1663 1),(R Z5748 u117 117),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2635,(R Z7783 u44 44),Z2635,Z2635⟩,Z3861⟩,⟨⟨(R u7 Z713 7),Z5239,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1852,(R Z6542 u28 28),Z1852,Z1852⟩,(R u57 Z2944 57),(R Z4267 u90 90)⟩,⟨⟨(R u91 Z958 91),(R (R (R Z5373 u90 90) u106 106) u107 107),(R u91 Z958 91),(R u91 Z958 91)⟩,⟨(R u56 Z2038 56),Z7077,(R u56 Z2038 56),(R u56 Z2038 56)⟩,Z3333,(R Z4595 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4695 u117 117),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R (R Z1101 u30 30) u54 54),Z5509,(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨(R u57 Z2086 57),Z7179,(R u57 Z2086 57),(R u57 Z2086 57)⟩,Z3443⟩,⟨⟨(R u71 Z322 71),Z5031,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R Z1472 u30 30),(R Z5628 u117 117),(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨Z2481,(R Z7502 u28 28),Z2481,Z2481⟩,Z3719⟩,⟨⟨(R u76 Z595 76),(R (R Z5150 u84 84) u106 106),(R u76 Z595 76),(R u76 Z595 76)⟩,⟨Z1729,(R Z5802 u107 107),Z1729,Z1729⟩,(R u56 Z2678 56),Z4071⟩,⟨⟨(R Z783 u12 12),(R Z5277 u107 107),(R Z783 u12 12),(R Z783 u12 12)⟩,⟨(R Z1921 u117 117),(R Z6695 u44 44),(R Z1921 u117 117),(R Z1921 u117 117)⟩,(R u57 Z3021 57),(R Z4387 u107 107)⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),(R Z4928 u107 107),(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u71 Z1167 71),Z5540,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u76 Z2286 76),Z7281,(R u76 Z2286 76),(R u76 Z2286 76)⟩,Z3545⟩,⟨⟨(R u71 Z362 71),(R Z5065 u84 84),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u126 Z1546 126),(R Z5670 u106 106),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R u121 Z2535 121),Z7668,(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3763⟩,⟨⟨Z646,(R Z5176 u84 84),Z646,Z646⟩,⟨(R Z1763 u106 106),Z6038,(R Z1763 u106 106),(R Z1763 u106 106)⟩,(R Z2740 u54 54),(R Z4148 u84 84)⟩,⟨⟨Z808,(R (R Z5330 u90 90) u106 106),Z808,Z808⟩,⟨Z1959,(R Z6961 u28 28),Z1959,Z1959⟩,(R u126 Z3200 126),Z4463⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4980,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u57 Z1242 57),(R Z5568 u117 117),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2336,Z7337,Z2336,Z2336⟩,Z3618⟩,⟨⟨Z440,(R (R Z5086 u84 84) u90 90),Z440,Z440⟩,⟨(R u127 Z1595 127),Z5700,(R u127 Z1595 127),(R u127 Z1595 127)⟩,⟨Z2602,(R Z7754 u28 28),Z2602,Z2602⟩,Z3808⟩,⟨⟨Z687,(R Z5206 u90 90),Z687,Z687⟩,⟨(R (R Z1817 u67 67) u107 107),(R Z6310 u28 28),(R (R Z1817 u67 67) u107 107),(R (R Z1817 u67 67) u107 107)⟩,(R u56 (R u24 Z2888 24) 56),(R Z4215 u106 106)⟩,⟨⟨Z875,(R (R Z5353 u90 90) u106 106),Z875,Z875⟩,⟨(R u7 Z1997 7),Z7020,(R u7 Z1997 7),(R u7 Z1997 7)⟩,(R u127 (R u126 Z3291 126) 127),(R Z4539 u117 117)⟩⟩,⟨⟨⟨Z288,(R Z5003 u107 107),Z288,Z288⟩,⟨(R u91 Z1381 91),Z5606,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2406,Z7454,Z2406,Z2406⟩,Z3674⟩,⟨⟨(R u76 Z576 76),(R Z5127 u84 84),(R u76 Z576 76),(R u76 Z576 76)⟩,⟨(R u65 Z1689 65),(R (R Z5759 u106 106) u107 107),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2646,(R Z7799 u44 44),Z2646,Z2646⟩,Z3866⟩,⟨⟨(R u7 Z720 7),(R Z5248 u106 106),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u68 Z1857 68),(R (R Z6554 u28 28) u44 44),(R u68 Z1857 68),(R u68 Z1857 68)⟩,(R u57 Z2948 57),(R (R Z4279 u90 90) u107 107)⟩,⟨⟨(R u24 Z983 24),(R (R (R Z5378 u90 90) u106 106) u117 117),(R u24 Z983 24),(R u24 Z983 24)⟩,⟨(R u56 Z2050 56),(R Z7129 u28 28),(R u56 Z2050 56),(R u56 Z2050 56)⟩,Z3373,(R Z4615 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z4904 u84 84),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z1124 u88 88),Z5514,(R Z1124 u88 88),(R Z1124 u88 88)⟩,⟨(R u57 Z2102 57),(R Z7217 u28 28),(R u57 Z2102 57),(R u57 Z2102 57)⟩,Z3454⟩,⟨⟨(R u71 Z330 71),Z5040,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1487,Z5645,Z1487,Z1487⟩,⟨Z2501,(R Z7588 u28 28),Z2501,Z2501⟩,Z3737⟩,⟨⟨Z618,(R (R Z5155 u84 84) u106 106),Z618,Z618⟩,⟨Z1735,(R (R Z5812 u107 107) u117 117),Z1735,Z1735⟩,(R u56 Z2683 56),Z4095⟩,⟨⟨(R u76 Z790 76),(R Z5283 u107 107),(R u76 Z790 76),(R u76 Z790 76)⟩,⟨Z1925,(R Z6897 u44 44),Z1925,Z1925⟩,(R (R Z3093 u28 28) u64 64),(R Z4407 u117 117)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4933 u117 117),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u71 Z1174 71),(R Z5546 u106 106),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2295,(R Z7288 u44 44),Z2295,Z2295⟩,Z3568⟩,⟨⟨(R u71 Z369 71),(R (R Z5069 u84 84) u117 117),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨Z1556,(R (R Z5676 u107 107) u117 117),Z1556,Z1556⟩,⟨(R u121 Z2548 121),Z7676,(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3776⟩,⟨⟨Z652,(R Z5185 u84 84),Z652,Z652⟩,⟨Z1767,(R Z6130 u28 28),Z1767,Z1767⟩,(R u126 Z2815 126),(R Z4160 u84 84)⟩,⟨⟨(R u65 Z840 65),(R Z5334 u90 90),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1973,(R Z6993 u28 28),Z1973,Z1973⟩,(R u126 Z3204 126),Z4483⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z4984,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u121 Z1279 121),Z5579,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R Z2345 u125 125),(R Z7366 u44 44),(R Z2345 u125 125),(R Z2345 u125 125)⟩,Z3633⟩,⟨⟨(R Z461 u12 12),(R Z5108 u84 84),(R Z461 u12 12),(R Z461 u12 12)⟩,⟨(R u24 Z1614 24),(R Z5715 u106 106),(R u24 Z1614 24),(R u24 Z1614 24)⟩,⟨Z2610,(R Z7761 u28 28),Z2610,Z2610⟩,Z3829⟩,⟨⟨Z699,Z5227,Z699,Z699⟩,⟨Z1824,(R Z6386 u44 44),Z1824,Z1824⟩,(R u57 Z2936 57),Z4235⟩,⟨⟨Z897,(R Z5357 u90 90),Z897,Z897⟩,⟨(R u71 Z2013 71),Z7030,(R u71 Z2013 71),(R u71 Z2013 71)⟩,(R u126 Z3303 126),(R Z4564 u106 106)⟩⟩,⟨⟨⟨Z292,Z5010,Z292,Z292⟩,⟨(R (R u91 Z1391 91) u123 123),(R Z5611 u106 106),(R (R u91 Z1391 91) u123 123),(R (R u91 Z1391 91) u123 123)⟩,⟨Z2431,Z7465,Z2431,Z2431⟩,Z3689⟩,⟨⟨(R u76 (R u68 Z580 68) 76),(R Z5131 u84 84),(R u76 (R u68 Z580 68) 76),(R u76 (R u68 Z580 68) 76)⟩,⟨(R u65 Z1698 65),(R (R Z5770 u106 106) u117 117),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R Z2660 u123 123),(R Z7814 u44 44),(R Z2660 u123 123),(R Z2660 u123 123)⟩,Z3875⟩,⟨⟨(R u71 Z739 71),(R Z5254 u117 117),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u68 Z1862 68),(R Z6586 u44 44),(R u68 Z1862 68),(R u68 Z1862 68)⟩,(R u121 Z2961 121),(R Z4291 u90 90)⟩,⟨⟨Z1038,(R (R Z5385 u90 90) u107 107),Z1038,Z1038⟩,⟨Z2061,(R Z7141 u44 44),Z2061,Z2061⟩,Z3382,(R Z4635 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R Z4913 u84 84),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R Z1128 u88 88),Z5524,(R Z1128 u88 88),(R Z1128 u88 88)⟩,⟨Z2145,(R Z7252 u28 28),Z2145,Z2145⟩,Z3469⟩,⟨⟨Z334,Z5049,Z334,Z334⟩,⟨(R Z1497 u125 125),Z5656,(R Z1497 u125 125),(R Z1497 u125 125)⟩,⟨Z2505,(R Z7592 u28 28),Z2505,Z2505⟩,Z3750⟩,⟨⟨Z628,(R (R (R Z5161 u84 84) u107 107) u117 117),Z628,Z628⟩,⟨Z1750,(R Z5824 u117 117),Z1750,Z1750⟩,Z2695,Z4116⟩,⟨⟨(R u76 Z796 76),Z5292,(R u76 Z796 76),(R u76 Z796 76)⟩,⟨(R (R Z1945 u46 46) u54 54),(R Z6922 u28 28),(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,(R Z3118 u123 123),Z4421⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4950 u90 90),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u24 Z1193 24),(R Z5554 u107 107),(R u24 Z1193 24),(R u24 Z1193 24)⟩,⟨(R Z2319 u46 46),(R Z7297 u28 28),(R Z2319 u46 46),(R Z2319 u46 46)⟩,Z3591⟩,⟨⟨(R u1 Z398 1),(R (R Z5076 u84 84) u90 90),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u127 Z1583 127),Z5685,(R u127 Z1583 127),(R u127 Z1583 127)⟩,⟨Z2584,(R (R Z7737 u28 28) u44 44),Z2584,Z2584⟩,Z3783⟩,⟨⟨Z663,(R Z5196 u90 90),Z663,Z663⟩,⟨Z1788,(R Z6218 u44 44),Z1788,Z1788⟩,Z2825,(R Z4168 u84 84)⟩,⟨⟨(R u65 Z849 65),(R (R Z5342 u90 90) u106 106),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u7 Z1981 7),(R (R Z6997 u28 28) u44 44),(R u7 Z1981 7),(R u7 Z1981 7)⟩,(R u126 Z3208 126),Z4495⟩⟩,⟨⟨⟨Z247,Z4989,Z247,Z247⟩,⟨(R Z1312 u28 28),(R Z5589 u107 107),(R Z1312 u28 28),(R Z1312 u28 28)⟩,⟨(R u126 Z2382 126),(R Z7393 u44 44),(R u126 Z2382 126),(R u126 Z2382 126)⟩,Z3647⟩,⟨⟨Z493,(R Z5115 u84 84),Z493,Z493⟩,⟨Z1655,(R Z5728 u117 117),Z1655,Z1655⟩,⟨Z2619,Z7777,Z2619,Z2619⟩,Z3854⟩,⟨⟨Z703,Z5233,Z703,Z703⟩,⟨Z1846,(R Z6411 u28 28),Z1846,Z1846⟩,(R u57 Z2940 57),Z4248⟩,⟨⟨(R Z913 u84 84),(R (R Z5364 u90 90) u107 107),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R u71 Z2021 71),(R Z7064 u44 44),(R u71 Z2021 71),(R u71 Z2021 71)⟩,Z3323,(R (R Z4576 u106 106) u117 117)⟩⟩,⟨⟨⟨Z296,(R Z5021 u107 107),Z296,Z296⟩,⟨(R u91 Z1427 91),(R Z5617 u107 107),(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨(R u127 Z2443 127),Z7471,(R u127 Z2443 127),(R u127 Z2443 127)⟩,Z3696⟩,⟨⟨(R u76 Z585 76),(R (R Z5138 u84 84) u106 106),(R u76 Z585 76),(R u76 Z585 76)⟩,⟨(R u65 Z1704 65),(R Z5781 u106 106),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R Z2665 u123 123),(R Z7828 u44 44),(R Z2665 u123 123),(R Z2665 u123 123)⟩,Z3879⟩,⟨⟨(R u71 Z746 71),Z5262,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1874,(R Z6639 u44 44),Z1874,Z1874⟩,Z2965,(R (R Z4300 u90 90) u117 117)⟩,⟨⟨Z1070,(R (R Z5393 u90 90) u117 117),Z1070,Z1070⟩,⟨Z2074,Z7153,Z2074,Z2074⟩,Z3390,(R Z4660 u117 117)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z4685,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u24 Z1077 24),(R Z5406 u90 90),(R u24 Z1077 24),(R u24 Z1077 24)⟩,⟨(R Z2081 u120 120),(R Z7168 u44 44),(R Z2081 u120 120),(R Z2081 u120 120)⟩,Z3427⟩,⟨⟨(R u71 Z318 71),(R Z5027 u107 107),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R Z1469 u30 30),(R Z5623 u107 107),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨(R (R (R Z2477 u44 44) u46 46) u64 64),(R Z7484 u44 44),(R (R (R Z2477 u44 44) u46 46) u64 64),(R (R (R Z2477 u44 44) u46 46) u64 64)⟩,Z3713⟩,⟨⟨(R u76 (R u68 Z590 68) 76),(R Z5146 u84 84),(R u76 (R u68 Z590 68) 76),(R u76 (R u68 Z590 68) 76)⟩,⟨Z1723,(R Z5794 u107 107),Z1723,Z1723⟩,⟨(R u56 Z2672 56),(R Z7844 u44 44),(R u56 Z2672 56),(R u56 Z2672 56)⟩,Z4056⟩,⟨⟨Z778,(R Z5270 u106 106),Z778,Z778⟩,⟨Z1902,(R Z6690 u44 44),Z1902,Z1902⟩,(R u126 (R u121 Z2992 121) 126),Z4375⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4919 u84 84),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u24 (R u7 Z1139 7) 24),Z5530,(R u24 (R u7 Z1139 7) 24),(R u24 (R u7 Z1139 7) 24)⟩,⟨Z2207,(R Z7274 u44 44),Z2207,Z2207⟩,Z3530⟩,⟨⟨(R u7 Z343 7),(R Z5062 u84 84),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u126 Z1536 126),(R Z5664 u106 106),(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨(R u57 Z2518 57),(R (R Z7648 u28 28) u44 44),(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3760⟩,⟨⟨Z637,(R Z5172 u84 84),Z637,Z637⟩,⟨(R Z1760 u106 106),Z5855,(R Z1760 u106 106),(R Z1760 u106 106)⟩,(R (R Z2717 u84 84) u120 120),(R Z4136 u84 84)⟩,⟨⟨(R u76 Z802 76),(R Z5303 u117 117),(R u76 Z802 76),(R u76 Z802 76)⟩,⟨Z1953,(R Z6942 u44 44),Z1953,Z1953⟩,(R u62 (R u57 Z3130 57) 62),Z4447⟩⟩,⟨⟨⟨(R u76 (R u68 Z185 68) 76),(R Z4975 u117 117),(R u76 (R u68 Z185 68) 76),(R u76 (R u68 Z185 68) 76)⟩,⟨(R u56 (R u24 Z1202 24) 56),Z5564,(R u56 (R u24 Z1202 24) 56),(R u56 (R u24 Z1202 24) 56)⟩,⟨Z2325,(R Z7303 u44 44),Z2325,Z2325⟩,Z3611⟩,⟨⟨(R u65 Z428 65),(R (R Z5082 u84 84) u90 90),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u91 Z1591 91),(R Z5694 u117 117),(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨Z2596,(R Z7749 u28 28),Z2596,Z2596⟩,Z3803⟩,⟨⟨Z680,(R Z5201 u90 90),Z680,Z680⟩,⟨(R Z1814 u67 67),Z6271,(R Z1814 u67 67),(R Z1814 u67 67)⟩,(R (R Z2874 u117 117) u120 120),(R Z4184 u84 84)⟩,⟨⟨Z859,(R (R Z5348 u90 90) u117 117),Z859,Z859⟩,⟨(R u7 Z1992 7),Z7016,(R u7 Z1992 7),(R u7 Z1992 7)⟩,(R u127 (R (R Z3259 u123 123) u125 125) 127),Z4528⟩⟩,⟨⟨⟨Z270,Z4996,Z270,Z270⟩,⟨(R u91 Z1375 91),(R Z5594 u117 117),(R u91 Z1375 91),(R u91 Z1375 91)⟩,⟨Z2401,(R (R Z7449 u28 28) u44 44),Z2401,Z2401⟩,Z3663⟩,⟨⟨(R u76 Z573 76),(R Z5122 u84 84),(R u76 Z573 76),(R u76 Z573 76)⟩,⟨(R u1 Z1666 1),(R (R Z5754 u106 106) u107 107),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2642,(R Z7787 u44 44),Z2642,Z2642⟩,Z3862⟩,⟨⟨(R u7 Z714 7),Z5241,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u68 Z1853 68),(R Z6549 u28 28),(R u68 Z1853 68),(R u68 Z1853 68)⟩,(R u57 Z2945 57),(R Z4271 u90 90)⟩,⟨⟨(R u91 Z961 91),(R (R Z5374 u90 90) u106 106),(R u91 Z961 91),(R u91 Z961 91)⟩,⟨(R u56 Z2042 56),(R Z7078 u44 44),(R u56 Z2042 56),(R u56 Z2042 56)⟩,Z3335,(R Z4603 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4703,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1108,(R Z5511 u106 106),Z1108,Z1108⟩,⟨(R u57 Z2089 57),Z7186,(R u57 Z2089 57),(R u57 Z2089 57)⟩,Z3446⟩,⟨⟨(R u71 Z324 71),(R Z5032 u117 117),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1476,Z5630,Z1476,Z1476⟩,⟨Z2484,(R Z7524 u28 28),Z2484,Z2484⟩,Z3722⟩,⟨⟨Z599,(R (R Z5151 u84 84) u106 106),Z599,Z599⟩,⟨Z1730,(R (R Z5803 u107 107) u117 117),Z1730,Z1730⟩,(R u56 Z2679 56),(R Z4083 u106 106)⟩,⟨⟨(R u76 Z785 76),(R Z5278 u107 107),(R u76 Z785 76),(R u76 Z785 76)⟩,⟨(R Z1922 u117 117),(R Z6698 u44 44),(R Z1922 u117 117),(R Z1922 u117 117)⟩,(R u57 Z3032 57),Z4391⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z4930,(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u71 Z1169 71),(R (R Z5542 u106 106) u107 107),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u76 Z2287 76),(R Z7283 u44 44),(R u76 Z2287 76),(R u76 Z2287 76)⟩,Z3563⟩,⟨⟨(R u71 Z364 71),(R Z5066 u84 84),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R Z1547 u90 90),(R Z5672 u107 107),(R Z1547 u90 90),(R Z1547 u90 90)⟩,⟨(R u121 Z2541 121),Z7671,(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3764⟩,⟨⟨Z647,(R Z5178 u84 84),Z647,Z647⟩,⟨(R Z1764 u106 106),Z6039,(R Z1764 u106 106),(R Z1764 u106 106)⟩,(R Z2741 u54 54),(R (R Z4151 u84 84) u106 106)⟩,⟨⟨Z811,(R (R Z5331 u90 90) u107 107),Z811,Z811⟩,⟨Z1960,Z6965,Z1960,Z1960⟩,(R u126 Z3201 126),(R Z4473 u106 106)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4981 u106 106),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u121 (R u91 Z1274 91) 121),Z5570,(R u121 (R u91 Z1274 91) 121),(R u121 (R u91 Z1274 91) 121)⟩,⟨Z2339,(R Z7339 u44 44),Z2339,Z2339⟩,Z3619⟩,⟨⟨Z450,(R Z5103 u84 84),Z450,Z450⟩,⟨(R u127 (R u91 Z1597 91) 127),(R Z5703 u117 117),(R u127 (R u91 Z1597 91) 127),(R u127 (R u91 Z1597 91) 127)⟩,⟨Z2605,(R (R Z7755 u28 28) u44 44),Z2605,Z2605⟩,Z3823⟩,⟨⟨Z691,Z5223,Z691,Z691⟩,⟨Z1818,(R Z6334 u44 44),Z1818,Z1818⟩,(R u56 (R u24 Z2897 24) 56),(R Z4220 u107 107)⟩,⟨⟨Z877,(R (R Z5354 u90 90) u107 107),Z877,Z877⟩,⟨(R u71 Z2007 71),Z7021,(R u71 Z2007 71),(R u71 Z2007 71)⟩,(R u127 (R u126 Z3293 126) 127),(R (R Z4555 u106 106) u107 107)⟩⟩,⟨⟨⟨Z289,Z5005,Z289,Z289⟩,⟨(R u91 Z1384 91),(R (R Z5608 u106 106) u107 107),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R Z2425 u63 63),Z7456,(R Z2425 u63 63),(R Z2425 u63 63)⟩,Z3675⟩,⟨⟨(R u76 (R u68 Z577 68) 76),(R (R Z5128 u84 84) u106 106),(R u76 (R u68 Z577 68) 76),(R u76 (R u68 Z577 68) 76)⟩,⟨(R u65 Z1692 65),(R Z5762 u106 106),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2649,Z7802,Z2649,Z2649⟩,Z3868⟩,⟨⟨(R u7 Z722 7),(R Z5249 u107 107),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1858,(R Z6558 u28 28),Z1858,Z1858⟩,(R u121 Z2951 121),(R Z4283 u90 90)⟩,⟨⟨(R (R Z994 u4 4) u28 28),(R (R Z5380 u90 90) u106 106),(R (R Z994 u4 4) u28 28),(R (R Z994 u4 4) u28 28)⟩,⟨Z2052,(R Z7130 u28 28),Z2052,Z2052⟩,Z3375,Z4623⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R (R Z4905 u84 84) u90 90),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z1125 u88 88),(R Z5517 u117 117),(R Z1125 u88 88),(R Z1125 u88 88)⟩,⟨(R u121 Z2126 121),Z7236,(R u121 Z2126 121),(R u121 Z2126 121)⟩,Z3455⟩,⟨⟨(R u71 Z331 71),Z5042,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1490,(R Z5648 u117 117),Z1490,Z1490⟩,⟨Z2502,(R Z7589 u28 28),Z2502,Z2502⟩,Z3738⟩,⟨⟨Z620,(R (R Z5157 u84 84) u107 107),Z620,Z620⟩,⟨Z1739,Z5818,Z1739,Z1739⟩,(R u56 Z2684 56),Z4103⟩,⟨⟨(R u76 Z791 76),Z5285,(R u76 Z791 76),(R u76 Z791 76)⟩,⟨Z1928,Z6915,Z1928,Z1928⟩,(R (R (R Z3094 u28 28) u44 44) u64 64),(R Z4408 u117 117)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4935,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u71 Z1175 71),(R (R Z5547 u106 106) u117 117),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2310,(R Z7289 u44 44),Z2310,Z2310⟩,Z3569⟩,⟨⟨Z387,(R Z5071 u84 84),Z387,Z387⟩,⟨(R (R Z1578 u27 27) u63 63),(R Z5678 u107 107),(R (R Z1578 u27 27) u63 63),(R (R Z1578 u27 27) u63 63)⟩,⟨Z2560,(R Z7678 u44 44),Z2560,Z2560⟩,Z3778⟩,⟨⟨Z653,(R (R Z5188 u84 84) u117 117),Z653,Z653⟩,⟨Z1770,(R Z6154 u44 44),Z1770,Z1770⟩,(R u126 Z2816 126),(R Z4163 u84 84)⟩,⟨⟨(R u65 Z843 65),(R (R Z5336 u90 90) u117 117),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1974,(R Z6994 u28 28),Z1974,Z1974⟩,(R u126 Z3205 126),Z4489⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),Z4985,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u121 Z1280 121),(R Z5582 u117 117),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R Z2346 u125 125),Z7381,(R Z2346 u125 125),(R Z2346 u125 125)⟩,Z3642⟩,⟨⟨(R u76 Z467 76),(R Z5109 u84 84),(R u76 Z467 76),(R u76 Z467 76)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R Z5723 u107 107),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨Z2611,(R (R Z7764 u28 28) u44 44),Z2611,Z2611⟩,Z3830⟩,⟨⟨Z700,Z5228,Z700,Z700⟩,⟨Z1830,(R Z6387 u44 44),Z1830,Z1830⟩,(R u57 Z2937 57),(R Z4239 u117 117)⟩,⟨⟨Z909,(R Z5358 u90 90),Z909,Z909⟩,⟨(R u71 Z2016 71),(R Z7032 u44 44),(R u71 Z2016 71),(R u71 Z2016 71)⟩,(R u126 Z3306 126),(R Z4567 u106 106)⟩⟩,⟨⟨⟨Z293,(R (R Z5012 u106 106) u107 107),Z293,Z293⟩,⟨(R (R u91 Z1392 91) u123 123),(R Z5612 u106 106),(R (R u91 Z1392 91) u123 123),(R (R u91 Z1392 91) u123 123)⟩,⟨(R u127 Z2435 127),Z7467,(R u127 Z2435 127),(R u127 Z2435 127)⟩,Z3690⟩,⟨⟨(R u76 (R u68 Z581 68) 76),(R Z5132 u84 84),(R u76 (R u68 Z581 68) 76),(R u76 (R u68 Z581 68) 76)⟩,⟨(R u65 Z1700 65),(R Z5772 u106 106),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R Z2661 u123 123),Z7821,(R Z2661 u123 123),(R Z2661 u123 123)⟩,Z3876⟩,⟨⟨(R u71 Z740 71),Z5256,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R u68 Z1863 68),Z6611,(R u68 Z1863 68),(R u68 Z1863 68)⟩,(R u121 Z2962 121),(R Z4292 u90 90)⟩,⟨⟨Z1041,(R (R (R Z5386 u90 90) u107 107) u117 117),Z1041,Z1041⟩,⟨Z2067,Z7145,Z2067,Z2067⟩,Z3384,Z4643⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u67 67),(R Z4914 u84 84),(R (R u65 Z34 65) u67 67),(R (R u65 Z34 65) u67 67)⟩,⟨Z1129,Z5525,Z1129,Z1129⟩,⟨(R (R Z2157 u44 44) u46 46),(R Z7255 u28 28),(R (R Z2157 u44 44) u46 46),(R (R Z2157 u44 44) u46 46)⟩,Z3470⟩,⟨⟨(R u7 Z336 7),(R Z5052 u117 117),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R Z1498 u125 125),Z5657,(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨Z2506,(R (R Z7593 u28 28) u44 44),Z2506,Z2506⟩,Z3752⟩,⟨⟨Z629,(R (R Z5163 u84 84) u107 107),Z629,Z629⟩,⟨Z1751,Z5826,Z1751,Z1751⟩,Z2700,(R Z4123 u84 84)⟩,⟨⟨(R u76 Z797 76),Z5293,(R u76 Z797 76),(R u76 Z797 76)⟩,⟨(R (R Z1948 u46 46) u54 54),Z6926,(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,(R Z3119 u123 123),Z4423⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4969 u106 106),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u56 (R u24 Z1195 24) 56),(R Z5557 u107 107),(R u56 (R u24 Z1195 24) 56),(R u56 (R u24 Z1195 24) 56)⟩,⟨(R Z2320 u46 46),Z7298,(R Z2320 u46 46),(R Z2320 u46 46)⟩,Z3593⟩,⟨⟨(R u65 Z418 65),(R (R Z5077 u84 84) u90 90),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u91 Z1585 91),Z5687,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨(R Z2585 u54 54),(R Z7742 u28 28),(R Z2585 u54 54),(R Z2585 u54 54)⟩,Z3784⟩,⟨⟨(R (R Z675 u30 30) u46 46),(R Z5197 u90 90),(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨Z1790,Z6246,Z1790,Z1790⟩,(R u56 Z2826 56),(R Z4171 u84 84)⟩,⟨⟨(R u65 Z851 65),(R (R Z5343 u90 90) u107 107),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u7 Z1984 7),(R Z6999 u28 28),(R u7 Z1984 7),(R u7 Z1984 7)⟩,(R u126 Z3209 126),Z4496⟩⟩,⟨⟨⟨Z262,Z4991,Z262,Z262⟩,⟨(R (R Z1314 u28 28) u30 30),Z5590,(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,⟨(R u126 Z2384 126),(R Z7413 u28 28),(R u126 Z2384 126),(R u126 Z2384 126)⟩,Z3651⟩,⟨⟨(R (R Z514 u12 12) u27 27),(R (R Z5117 u84 84) u106 106),(R (R Z514 u12 12) u27 27),(R (R Z514 u12 12) u27 27)⟩,⟨(R Z1656 u88 88),Z5730,(R Z1656 u88 88),(R Z1656 u88 88)⟩,⟨Z2623,(R Z7778 u44 44),Z2623,Z2623⟩,Z3858⟩,⟨⟨Z704,Z5235,Z704,Z704⟩,⟨Z1847,(R Z6434 u44 44),Z1847,Z1847⟩,(R u57 Z2941 57),(R Z4259 u90 90)⟩,⟨⟨(R (R Z914 u84 84) u90 90),(R Z5367 u90 90),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨(R u71 Z2022 71),(R Z7072 u28 28),(R u71 Z2022 71),(R u71 Z2022 71)⟩,Z3324,(R Z4583 u106 106)⟩⟩,⟨⟨⟨(R u7 Z305 7),(R Z5022 u107 107),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u91 (R u76 Z1430 76) 91),(R Z5618 u107 107),(R u91 (R u76 Z1430 76) 91),(R u91 (R u76 Z1430 76) 91)⟩,⟨(R Z2449 u107 107),Z7473,(R Z2449 u107 107),(R Z2449 u107 107)⟩,Z3707⟩,⟨⟨(R u76 (R u68 Z586 68) 76),(R Z5140 u84 84),(R u76 (R u68 Z586 68) 76),(R u76 (R u68 Z586 68) 76)⟩,⟨Z1706,(R (R Z5784 u106 106) u117 117),Z1706,Z1706⟩,⟨Z2666,(R Z7829 u44 44),Z2666,Z2666⟩,Z3881⟩,⟨⟨(R u71 Z749 71),(R Z5264 u117 117),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1879,Z6646,Z1879,Z1879⟩,(R u62 (R u57 Z2966 57) 62),(R Z4307 u90 90)⟩,⟨⟨(R Z1072 u117 117),(R Z5395 u90 90),(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨(R Z2077 u120 120),(R Z7154 u44 44),(R Z2077 u120 120),(R Z2077 u120 120)⟩,Z3412,Z4665⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z4687,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u24 Z1079 24),(R Z5410 u90 90),(R u24 Z1079 24),(R u24 Z1079 24)⟩,⟨(R Z2082 u120 120),(R Z7169 u44 44),(R Z2082 u120 120),(R Z2082 u120 120)⟩,Z3428⟩,⟨⟨(R u71 Z320 71),Z5029,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R Z1470 u30 30),Z5625,(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R (R Z2478 u46 46) u64 64),(R Z7485 u44 44),(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩,Z3715⟩,⟨⟨(R u76 Z591 76),(R (R (R Z5148 u84 84) u106 106) u107 107),(R u76 Z591 76),(R u76 Z591 76)⟩,⟨Z1724,(R Z5797 u107 107),Z1724,Z1724⟩,⟨(R u56 Z2673 56),(R Z7845 u44 44),(R u56 Z2673 56),(R u56 Z2673 56)⟩,(R Z4059 u90 90)⟩,⟨⟨(R Z779 u12 12),(R (R Z5273 u106 106) u117 117),(R Z779 u12 12),(R Z779 u12 12)⟩,⟨Z1919,(R Z6691 u44 44),Z1919,Z1919⟩,(R u126 (R u121 Z2996 121) 126),Z4379⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4921 u90 90),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u7 Z1143 7),Z5535,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R Z2210 u44 44),Z7276,(R Z2210 u44 44),(R Z2210 u44 44)⟩,Z3531⟩,⟨⟨(R u24 (R u7 Z344 7) 24),(R (R Z5063 u84 84) u106 106),(R u24 (R u7 Z344 7) 24),(R u24 (R u7 Z344 7) 24)⟩,⟨(R u126 Z1541 126),(R Z5666 u106 106),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R u57 Z2524 57),(R Z7650 u28 28),(R u57 Z2524 57),(R u57 Z2524 57)⟩,Z3761⟩,⟨⟨Z641,(R Z5173 u84 84),Z641,Z641⟩,⟨Z1761,(R Z5858 u117 117),Z1761,Z1761⟩,(R (R Z2718 u84 84) u120 120),(R Z4144 u84 84)⟩,⟨⟨(R u76 Z803 76),(R Z5308 u117 117),(R u76 Z803 76),(R u76 Z803 76)⟩,⟨Z1954,Z6945,Z1954,Z1954⟩,(R u62 (R u57 Z3131 57) 62),Z4451⟩⟩,⟨⟨⟨(R (R u68 (R Z190 u67 67) 68) u84 84),Z4977,(R (R u68 (R Z190 u67 67) 68) u84 84),(R (R u68 (R Z190 u67 67) 68) u84 84)⟩,⟨(R u24 Z1203 24),Z5566,(R u24 Z1203 24),(R u24 Z1203 24)⟩,⟨Z2332,(R Z7322 u28 28),Z2332,Z2332⟩,Z3613⟩,⟨⟨(R u65 Z430 65),(R (R Z5083 u84 84) u90 90),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u127 (R u91 Z1592 91) 127),Z5696,(R u127 (R u91 Z1592 91) 127),(R u127 (R u91 Z1592 91) 127)⟩,⟨Z2598,(R (R Z7750 u28 28) u44 44),Z2598,Z2598⟩,Z3805⟩,⟨⟨Z684,(R Z5202 u90 90),Z684,Z684⟩,⟨(R (R Z1815 u67 67) u107 107),Z6275,(R (R Z1815 u67 67) u107 107),(R (R Z1815 u67 67) u107 107)⟩,(R u56 Z2884 56),(R Z4191 u90 90)⟩,⟨⟨Z864,(R Z5350 u90 90),Z864,Z864⟩,⟨(R u7 Z1995 7),Z7017,(R u7 Z1995 7),(R u7 Z1995 7)⟩,(R u127 (R (R Z3260 u123 123) u125 125) 127),Z4531⟩⟩,⟨⟨⟨Z271,(R Z4998 u117 117),Z271,Z271⟩,⟨(R u91 Z1378 91),Z5596,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨Z2402,(R Z7451 u28 28),Z2402,Z2402⟩,Z3671⟩,⟨⟨(R u76 (R u68 Z574 68) 76),(R (R Z5123 u84 84) u117 117),(R u76 (R u68 Z574 68) 76),(R u76 (R u68 Z574 68) 76)⟩,⟨(R u1 Z1669 1),(R (R Z5755 u106 106) u107 107),(R u1 Z1669 1),(R u1 Z1669 1)⟩,⟨Z2643,(R Z7792 u44 44),Z2643,Z2643⟩,Z3863⟩,⟨⟨(R u7 Z716 7),Z5242,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u68 Z1854 68),(R Z6550 u28 28),(R u68 Z1854 68),(R u68 Z1854 68)⟩,(R u57 Z2946 57),(R (R Z4275 u90 90) u106 106)⟩,⟨⟨(R (R Z966 u67 67) u84 84),(R (R Z5376 u90 90) u106 106),(R (R Z966 u67 67) u84 84),(R (R Z966 u67 67) u84 84)⟩,⟨(R u56 Z2044 56),Z7081,(R u56 Z2044 56),(R u56 Z2044 56)⟩,Z3337,(R Z4604 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4715 u117 117),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1112,(R Z5512 u107 107),Z1112,Z1112⟩,⟨(R u57 Z2095 57),Z7193,(R u57 Z2095 57),(R u57 Z2095 57)⟩,Z3451⟩,⟨⟨(R u71 Z325 71),Z5034,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1484,Z5636,Z1484,Z1484⟩,⟨Z2485,(R Z7526 u28 28),Z2485,Z2485⟩,Z3733⟩,⟨⟨Z609,(R (R Z5152 u84 84) u106 106),Z609,Z609⟩,⟨Z1731,(R Z5805 u107 107),Z1731,Z1731⟩,Z2680,(R Z4088 u107 107)⟩,⟨⟨Z787,(R Z5280 u107 107),Z787,Z787⟩,⟨(R Z1923 u117 117),Z6710,(R Z1923 u117 117),(R Z1923 u117 117)⟩,Z3071,Z4399⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z4931,(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u71 Z1171 71),(R Z5543 u106 106),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u76 Z2288 76),Z7285,(R u76 Z2288 76),(R u76 Z2288 76)⟩,Z3564⟩,⟨⟨(R u71 (R u68 Z365 68) 71),(R Z5067 u84 84),(R u71 (R u68 Z365 68) 71),(R u71 (R u68 Z365 68) 71)⟩,⟨Z1553,(R Z5673 u107 107),Z1553,Z1553⟩,⟨(R u121 Z2542 121),Z7673,(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3773⟩,⟨⟨Z649,(R Z5181 u84 84),Z649,Z649⟩,⟨Z1765,(R Z6062 u28 28),Z1765,Z1765⟩,(R Z2743 u54 54),(R (R Z4152 u84 84) u106 106)⟩,⟨⟨(R u1 Z817 1),(R Z5332 u90 90),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1971,(R Z6972 u28 28),Z1971,Z1971⟩,(R u126 Z3202 126),(R Z4475 u106 106)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4982 u107 107),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u121 (R u91 Z1276 91) 121),(R Z5573 u117 117),(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩,⟨(R Z2342 u125 125),Z7341,(R Z2342 u125 125),(R Z2342 u125 125)⟩,Z3620⟩,⟨⟨Z459,(R (R Z5105 u84 84) u106 106),Z459,Z459⟩,⟨(R u127 (R u91 Z1598 91) 127),(R Z5711 u106 106),(R u127 (R u91 Z1598 91) 127),(R u127 (R u91 Z1598 91) 127)⟩,⟨Z2607,(R Z7757 u28 28),Z2607,Z2607⟩,Z3826⟩,⟨⟨Z692,(R Z5225 u106 106),Z692,Z692⟩,⟨Z1819,(R Z6362 u28 28),Z1819,Z1819⟩,(R (R u56 (R Z2899 u54 54) 56) u64 64),Z4227⟩,⟨⟨Z879,(R Z5355 u90 90),Z879,Z879⟩,⟨(R u71 Z2010 71),Z7026,(R u71 Z2010 71),(R u71 Z2010 71)⟩,(R u127 (R u126 Z3294 126) 127),(R Z4559 u106 106)⟩⟩,⟨⟨⟨Z290,Z5006,Z290,Z290⟩,⟨(R (R u91 Z1389 91) u123 123),(R Z5609 u106 106),(R (R u91 Z1389 91) u123 123),(R (R u91 Z1389 91) u123 123)⟩,⟨(R Z2427 u63 63),(R Z7457 u44 44),(R Z2427 u63 63),(R Z2427 u63 63)⟩,Z3677⟩,⟨⟨(R u76 Z578 76),(R (R Z5129 u84 84) u107 107),(R u76 Z578 76),(R u76 Z578 76)⟩,⟨(R u65 Z1694 65),(R (R Z5764 u106 106) u117 117),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2652,(R Z7808 u44 44),Z2652,Z2652⟩,Z3873⟩,⟨⟨(R u7 Z723 7),Z5252,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u68 Z1859 68),(R Z6562 u28 28),(R u68 Z1859 68),(R u68 Z1859 68)⟩,(R u121 Z2952 121),(R Z4284 u90 90)⟩,⟨⟨Z1023,(R (R Z5383 u90 90) u107 107),Z1023,Z1023⟩,⟨Z2057,(R Z7132 u28 28),Z2057,Z2057⟩,Z3376,Z4627⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z4908 u84 84),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z1126 u88 88),Z5519,(R Z1126 u88 88),(R Z1126 u88 88)⟩,⟨(R u121 Z2128 121),(R Z7249 u28 28),(R u121 Z2128 121),(R u121 Z2128 121)⟩,Z3456⟩,⟨⟨(R u71 Z332 71),(R Z5043 u117 117),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R Z1495 u125 125),(R Z5654 u107 107),(R Z1495 u125 125),(R Z1495 u125 125)⟩,⟨Z2503,(R Z7590 u28 28),Z2503,Z2503⟩,Z3739⟩,⟨⟨Z621,(R (R Z5159 u84 84) u107 107),Z621,Z621⟩,⟨Z1741,(R Z5819 u117 117),Z1741,Z1741⟩,(R u56 Z2685 56),(R Z4107 u117 117)⟩,⟨⟨Z794,Z5286,Z794,Z794⟩,⟨Z1931,Z6916,Z1931,Z1931⟩,(R (R (R Z3097 u28 28) u44 44) u64 64),Z4415⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4940 u90 90),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u24 Z1184 24),(R Z5549 u106 106),(R u24 Z1184 24),(R u24 Z1184 24)⟩,⟨(R Z2316 u46 46),Z7290,(R Z2316 u46 46),(R Z2316 u46 46)⟩,Z3570⟩,⟨⟨(R u1 Z389 1),(R (R Z5074 u84 84) u90 90),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u91 Z1580 91),Z5681,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨(R Z2581 u54 54),(R Z7683 u44 44),(R Z2581 u54 54),(R Z2581 u54 54)⟩,Z3780⟩,⟨⟨Z654,(R Z5194 u90 90),Z654,Z654⟩,⟨Z1773,(R Z6155 u44 44),Z1773,Z1773⟩,(R u126 Z2818 126),(R Z4165 u84 84)⟩,⟨⟨(R u65 Z845 65),(R Z5338 u90 90),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1975,(R Z6995 u28 28),Z1975,Z1975⟩,(R u126 Z3206 126),Z4491⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),Z4986,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R (R Z1310 u28 28) u30 30),Z5587,(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨(R Z2347 u125 125),Z7383,(R Z2347 u125 125),(R Z2347 u125 125)⟩,Z3644⟩,⟨⟨(R u76 Z477 76),(R (R Z5111 u84 84) u117 117),(R u76 Z477 76),(R u76 Z477 76)⟩,⟨(R Z1653 u88 88),Z5725,(R Z1653 u88 88),(R Z1653 u88 88)⟩,⟨Z2612,(R (R Z7765 u28 28) u44 44),Z2612,Z2612⟩,Z3833⟩,⟨⟨Z701,Z5229,Z701,Z701⟩,⟨(R Z1839 u44 44),(R Z6409 u28 28),(R Z1839 u44 44),(R Z1839 u44 44)⟩,(R u57 Z2938 57),Z4245⟩,⟨⟨(R (R Z911 u84 84) u90 90),(R (R Z5359 u90 90) u117 117),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R u71 Z2018 71),Z7051,(R u71 Z2018 71),(R u71 Z2018 71)⟩,Z3317,(R Z4571 u106 106)⟩⟩,⟨⟨⟨Z294,(R (R Z5017 u106 106) u117 117),Z294,Z294⟩,⟨(R (R u91 Z1393 91) u123 123),(R (R Z5613 u106 106) u117 117),(R (R u91 Z1393 91) u123 123),(R (R u91 Z1393 91) u123 123)⟩,⟨(R u127 Z2437 127),Z7469,(R u127 Z2437 127),(R u127 Z2437 127)⟩,Z3691⟩,⟨⟨(R u76 (R u68 Z583 68) 76),(R (R Z5134 u84 84) u117 117),(R u76 (R u68 Z583 68) 76),(R u76 (R u68 Z583 68) 76)⟩,⟨(R u65 Z1701 65),(R (R Z5775 u106 106) u117 117),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R Z2663 u123 123),(R Z7823 u44 44),(R Z2663 u123 123),(R Z2663 u123 123)⟩,Z3877⟩,⟨⟨(R u71 Z742 71),Z5260,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u68 Z1864 68),(R Z6614 u44 44),(R u68 Z1864 68),(R u68 Z1864 68)⟩,(R u121 Z2963 121),(R Z4295 u90 90)⟩,⟨⟨Z1051,(R (R Z5388 u90 90) u107 107),Z1051,Z1051⟩,⟨Z2069,(R Z7148 u44 44),Z2069,Z2069⟩,Z3385,Z4655⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),(R Z4915 u84 84),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u24 (R u7 Z1132 7) 24),Z5526,(R u24 (R u7 Z1132 7) 24),(R u24 (R u7 Z1132 7) 24)⟩,⟨(R (R Z2159 u44 44) u46 46),(R Z7256 u28 28),(R (R Z2159 u44 44) u46 46),(R (R Z2159 u44 44) u46 46)⟩,Z3471⟩,⟨⟨(R u24 (R u7 Z337 7) 24),(R Z5059 u84 84),(R u24 (R u7 Z337 7) 24),(R u24 (R u7 Z337 7) 24)⟩,⟨(R Z1499 u125 125),(R Z5659 u117 117),(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨Z2507,(R Z7594 u28 28),Z2507,Z2507⟩,Z3756⟩,⟨⟨Z631,(R Z5165 u84 84),Z631,Z631⟩,⟨Z1754,(R Z5833 u117 117),Z1754,Z1754⟩,Z2706,(R Z4124 u84 84)⟩,⟨⟨Z798,(R Z5294 u117 117),Z798,Z798⟩,⟨(R (R Z1949 u46 46) u54 54),(R Z6928 u44 44),(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,(R Z3120 u123 123),Z4427⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4970 u107 107),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u24 Z1196 24),Z5559,(R u24 Z1196 24),(R u24 Z1196 24)⟩,⟨Z2321,Z7299,Z2321,Z2321⟩,Z3594⟩,⟨⟨(R u65 Z421 65),(R (R (R Z5079 u84 84) u90 90) u107 107),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u127 (R u91 Z1586 91) 127),(R Z5689 u117 117),(R u127 (R u91 Z1586 91) 127),(R u127 (R u91 Z1586 91) 127)⟩,⟨(R Z2586 u54 54),(R Z7743 u28 28),(R Z2586 u54 54),(R Z2586 u54 54)⟩,Z3789⟩,⟨⟨(R (R Z676 u30 30) u46 46),(R (R Z5198 u90 90) u106 106),(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨Z1797,Z6247,Z1797,Z1797⟩,(R u56 Z2828 56),(R Z4172 u84 84)⟩,⟨⟨(R u65 Z853 65),(R Z5344 u90 90),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u7 Z1986 7),Z7007,(R u7 Z1986 7),(R u7 Z1986 7)⟩,(R u126 (R Z3210 u125 125) 126),(R Z4499 u117 117)⟩⟩,⟨⟨⟨Z265,(R Z4993 u107 107),Z265,Z265⟩,⟨(R u91 Z1368 91),Z5591,(R u91 Z1368 91),(R u91 Z1368 91)⟩,⟨(R u126 Z2388 126),(R Z7445 u28 28),(R u126 Z2388 126),(R u126 Z2388 126)⟩,Z3653⟩,⟨⟨(R Z515 u12 12),(R (R Z5118 u84 84) u107 107),(R Z515 u12 12),(R Z515 u12 12)⟩,⟨(R Z1657 u88 88),Z5736,(R Z1657 u88 88),(R Z1657 u88 88)⟩,⟨Z2632,Z7780,Z2632,Z2632⟩,Z3859⟩,⟨⟨(R u7 Z707 7),(R Z5237 u106 106),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u68 Z1848 68),(R Z6538 u28 28),(R u68 Z1848 68),(R u68 Z1848 68)⟩,(R u57 Z2942 57),(R Z4263 u90 90)⟩,⟨⟨(R (R Z916 u84 84) u90 90),(R (R Z5369 u90 90) u117 117),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨(R u71 Z2023 71),Z7074,(R u71 Z2023 71),(R u71 Z2023 71)⟩,Z3325,(R Z4584 u106 106)⟩⟩,⟨⟨⟨(R u7 Z314 7),(R Z5023 u107 107),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u76 Z1439 76),(R Z5619 u107 107),(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨Z2454,(R Z7479 u44 44),Z2454,Z2454⟩,Z3708⟩,⟨⟨(R u76 (R u68 Z587 68) 76),(R Z5142 u84 84),(R u76 (R u68 Z587 68) 76),(R u76 (R u68 Z587 68) 76)⟩,⟨Z1712,(R Z5789 u107 107),Z1712,Z1712⟩,⟨(R u56 Z2667 56),Z7832,(R u56 Z2667 56),(R u56 Z2667 56)⟩,(R Z4051 u84 84)⟩,⟨⟨(R u71 Z751 71),Z5266,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1893,(R Z6659 u44 44),Z1893,Z1893⟩,(R u62 (R u57 Z2970 57) 62),(R Z4308 u90 90)⟩,⟨⟨(R Z1073 u117 117),(R Z5397 u90 90),(R Z1073 u117 117),(R Z1073 u117 117)⟩,⟨Z2078,Z7157,Z2078,Z2078⟩,Z3422,Z4667⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z4688,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u24 Z1088 24),(R (R Z5413 u90 90) u117 117),(R u24 Z1088 24),(R u24 Z1088 24)⟩,⟨Z2083,Z7173,Z2083,Z2083⟩,Z3430⟩,⟨⟨(R u71 Z321 71),Z5030,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R Z1471 u30 30),Z5626,(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨(R (R (R Z2480 u44 44) u46 46) u64 64),(R Z7491 u28 28),(R (R (R Z2480 u44 44) u46 46) u64 64),(R (R (R Z2480 u44 44) u46 46) u64 64)⟩,Z3716⟩,⟨⟨(R u76 (R u68 Z592 68) 76),(R (R Z5149 u84 84) u106 106),(R u76 (R u68 Z592 68) 76),(R u76 (R u68 Z592 68) 76)⟩,⟨Z1726,(R (R Z5798 u107 107) u117 117),Z1726,Z1726⟩,⟨(R u56 Z2677 56),(R Z7849 u44 44),(R u56 Z2677 56),(R u56 Z2677 56)⟩,Z4067⟩,⟨⟨(R Z780 u12 12),(R Z5275 u106 106),(R Z780 u12 12),(R Z780 u12 12)⟩,⟨(R Z1920 u117 117),(R Z6694 u44 44),(R Z1920 u117 117),(R Z1920 u117 117)⟩,(R u57 Z3020 57),(R Z4383 u106 106)⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z4925,(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u7 Z1146 7),(R Z5538 u117 117),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2285,Z7277,Z2285,Z2285⟩,Z3534⟩,⟨⟨(R u71 (R u68 Z361 68) 71),(R (R Z5064 u84 84) u107 107),(R u71 (R u68 Z361 68) 71),(R u71 (R u68 Z361 68) 71)⟩,⟨(R u126 Z1542 126),(R (R Z5668 u106 106) u117 117),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨Z2530,(R Z7656 u44 44),Z2530,Z2530⟩,Z3762⟩,⟨⟨Z644,(R (R Z5174 u84 84) u117 117),Z644,Z644⟩,⟨(R Z1762 u106 106),Z5931,(R Z1762 u106 106),(R Z1762 u106 106)⟩,Z2735,(R Z4147 u84 84)⟩,⟨⟨Z804,(R Z5328 u90 90),Z804,Z804⟩,⟨Z1957,(R Z6949 u28 28),Z1957,Z1957⟩,(R (R u62 (R (R (R Z3194 u30 30) u46 46) u54 54) 62) u64 64),(R Z4455 u117 117)⟩⟩,⟨⟨⟨Z194,Z4979,Z194,Z194⟩,⟨Z1235,Z5567,Z1235,Z1235⟩,⟨Z2334,(R Z7333 u28 28),Z2334,Z2334⟩,Z3615⟩,⟨⟨(R u65 Z431 65),(R (R (R Z5084 u84 84) u90 90) u117 117),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u127 Z1594 127),(R Z5698 u117 117),(R u127 Z1594 127),(R u127 Z1594 127)⟩,⟨Z2599,(R Z7752 u28 28),Z2599,Z2599⟩,Z3806⟩,⟨⟨Z686,(R (R Z5204 u90 90) u117 117),Z686,Z686⟩,⟨(R (R Z1816 u67 67) u107 107),(R Z6278 u44 44),(R (R Z1816 u67 67) u107 107),(R (R Z1816 u67 67) u107 107)⟩,(R u56 (R u24 Z2885 24) 56),Z4211⟩,⟨⟨Z873,(R Z5352 u90 90),Z873,Z873⟩,⟨(R u7 Z1996 7),(R Z7018 u44 44),(R u7 Z1996 7),(R u7 Z1996 7)⟩,(R u127 (R (R Z3263 u123 123) u125 125) 127),Z4535⟩⟩,⟨⟨⟨Z287,Z5000,Z287,Z287⟩,⟨(R u91 Z1379 91),(R Z5599 u107 107),(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2403,Z7453,Z2403,Z2403⟩,Z3672⟩,⟨⟨(R u76 Z575 76),(R Z5125 u84 84),(R u76 Z575 76),(R u76 Z575 76)⟩,⟨(R u1 Z1672 1),(R (R Z5756 u106 106) u107 107),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2645,(R Z7793 u44 44),Z2645,Z2645⟩,Z3864⟩,⟨⟨(R u7 Z719 7),Z5245,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1855,(R Z6551 u28 28),Z1855,Z1855⟩,(R u57 Z2947 57),(R (R Z4276 u90 90) u106 106)⟩,⟨⟨(R u24 Z971 24),(R (R Z5377 u90 90) u106 106),(R u24 Z971 24),(R u24 Z971 24)⟩,⟨(R u56 Z2047 56),(R Z7097 u28 28),(R u56 Z2047 56),(R u56 Z2047 56)⟩,Z3372,(R (R Z4607 u107 107) u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4716 u117 117),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z1123 u88 88),Z5513,(R Z1123 u88 88),(R Z1123 u88 88)⟩,⟨(R u57 Z2100 57),Z7200,(R u57 Z2100 57),(R u57 Z2100 57)⟩,Z3452⟩,⟨⟨(R u71 Z326 71),(R Z5038 u117 117),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1485,Z5641,Z1485,Z1485⟩,⟨Z2486,(R Z7568 u28 28),Z2486,Z2486⟩,Z3735⟩,⟨⟨Z615,(R (R (R Z5153 u84 84) u106 106) u117 117),Z615,Z615⟩,⟨Z1732,(R (R Z5807 u107 107) u117 117),Z1732,Z1732⟩,Z2681,Z4091⟩,⟨⟨Z788,(R (R Z5281 u107 107) u117 117),Z788,Z788⟩,⟨Z1924,(R Z6891 u28 28),Z1924,Z1924⟩,(R (R Z3092 u44 44) u64 64),Z4403⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4932,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u71 Z1172 71),(R Z5545 u106 106),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R (R Z2289 u106 106) u107 107),Z7286,(R (R Z2289 u106 106) u107 107),(R (R Z2289 u106 106) u107 107)⟩,Z3566⟩,⟨⟨(R u71 (R u68 Z367 68) 71),(R Z5068 u84 84),(R u71 (R u68 Z367 68) 71),(R u71 (R u68 Z367 68) 71)⟩,⟨Z1555,(R Z5674 u107 107),Z1555,Z1555⟩,⟨(R u121 Z2547 121),(R Z7674 u44 44),(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3775⟩,⟨⟨Z651,(R (R Z5183 u84 84) u117 117),Z651,Z651⟩,⟨Z1766,(R Z6086 u44 44),Z1766,Z1766⟩,(R Z2744 u54 54),(R (R Z4156 u84 84) u107 107)⟩,⟨⟨(R u1 Z821 1),(R Z5333 u90 90),(R u1 Z821 1),(R u1 Z821 1)⟩,⟨Z1972,Z6976,Z1972,Z1972⟩,(R u126 Z3203 126),(R Z4477 u107 107)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z4983,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u121 (R u91 Z1277 91) 121),Z5575,(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩,⟨(R Z2344 u125 125),(R (R Z7358 u28 28) u44 44),(R Z2344 u125 125),(R Z2344 u125 125)⟩,Z3632⟩,⟨⟨Z460,(R Z5107 u84 84),Z460,Z460⟩,⟨Z1606,(R (R Z5713 u106 106) u117 117),Z1606,Z1606⟩,⟨Z2608,(R (R Z7759 u28 28) u44 44),Z2608,Z2608⟩,Z3827⟩,⟨⟨Z693,(R Z5226 u107 107),Z693,Z693⟩,⟨Z1821,(R Z6363 u28 28),Z1821,Z1821⟩,(R u57 Z2935 57),Z4231⟩,⟨⟨Z882,(R Z5356 u90 90),Z882,Z882⟩,⟨(R u71 Z2012 71),(R Z7027 u44 44),(R u71 Z2012 71),(R u71 Z2012 71)⟩,(R u126 Z3302 126),(R Z4560 u106 106)⟩⟩,⟨⟨⟨Z291,(R Z5008 u117 117),Z291,Z291⟩,⟨(R (R u91 Z1390 91) u123 123),(R Z5610 u106 106),(R (R u91 Z1390 91) u123 123),(R (R u91 Z1390 91) u123 123)⟩,⟨(R u127 Z2430 127),(R Z7464 u44 44),(R u127 Z2430 127),(R u127 Z2430 127)⟩,Z3679⟩,⟨⟨(R u76 Z579 76),(R Z5130 u84 84),(R u76 Z579 76),(R u76 Z579 76)⟩,⟨(R u65 Z1695 65),(R Z5766 u106 106),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2658,(R Z7813 u44 44),Z2658,Z2658⟩,Z3874⟩,⟨⟨(R u71 Z733 71),Z5253,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u68 Z1860 68),(R Z6566 u28 28),(R u68 Z1860 68),(R u68 Z1860 68)⟩,(R u121 Z2953 121),(R Z4288 u90 90)⟩,⟨⟨Z1032,(R (R Z5384 u90 90) u107 107),Z1032,Z1032⟩,⟨Z2058,(R Z7135 u28 28),Z2058,Z2058⟩,Z3380,Z4631⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z4909 u84 84),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1127,(R Z5522 u106 106),Z1127,Z1127⟩,⟨(R (R Z2131 u106 106) u107 107),(R Z7250 u28 28),(R (R Z2131 u106 106) u107 107),(R (R Z2131 u106 106) u107 107)⟩,Z3458⟩,⟨⟨(R u71 (R Z333 u67 67) 71),Z5045,(R u71 (R Z333 u67 67) 71),(R u71 (R Z333 u67 67) 71)⟩,⟨(R Z1496 u125 125),Z5655,(R Z1496 u125 125),(R Z1496 u125 125)⟩,⟨Z2504,(R Z7591 u28 28),Z2504,Z2504⟩,Z3741⟩,⟨⟨Z625,(R (R Z5160 u84 84) u107 107),Z625,Z625⟩,⟨Z1744,Z5821,Z1744,Z1744⟩,Z2694,Z4115⟩,⟨⟨(R u76 Z795 76),Z5290,(R u76 Z795 76),(R u76 Z795 76)⟩,⟨Z1937,Z6920,Z1937,Z1937⟩,Z3117,Z4416⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4946 u90 90),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u56 (R u24 Z1191 24) 56),(R Z5552 u107 107),(R u56 (R u24 Z1191 24) 56),(R u56 (R u24 Z1191 24) 56)⟩,⟨(R Z2318 u46 46),Z7292,(R Z2318 u46 46),(R Z2318 u46 46)⟩,Z3589⟩,⟨⟨(R u1 Z392 1),(R (R Z5075 u84 84) u90 90),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1581,(R Z5683 u117 117),Z1581,Z1581⟩,⟨(R Z2582 u54 54),(R Z7684 u44 44),(R Z2582 u54 54),(R Z2582 u54 54)⟩,Z3782⟩,⟨⟨Z657,(R Z5195 u90 90),Z657,Z657⟩,⟨Z1787,(R Z6194 u28 28),Z1787,Z1787⟩,(R (R Z2821 u117 117) u120 120),(R Z4167 u84 84)⟩,⟨⟨(R u65 Z847 65),(R Z5340 u90 90),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1976,(R Z6996 u28 28),Z1976,Z1976⟩,(R u126 Z3207 126),Z4492⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4987 u117 117),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R (R Z1311 u28 28) u30 30),(R Z5588 u106 106),(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨(R u126 Z2377 126),(R Z7388 u44 44),(R u126 Z2377 126),(R u126 Z2377 126)⟩,Z3645⟩,⟨⟨(R (R Z491 u90 90) u106 106),(R Z5113 u84 84),(R (R Z491 u90 90) u106 106),(R (R Z491 u90 90) u106 106)⟩,⟨(R Z1654 u88 88),Z5726,(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨Z2613,(R Z7772 u44 44),Z2613,Z2613⟩,Z3835⟩,⟨⟨Z702,(R Z5231 u117 117),Z702,Z702⟩,⟨(R (R Z1843 u4 4) u44 44),(R Z6410 u28 28),(R (R Z1843 u4 4) u44 44),(R (R Z1843 u4 4) u44 44)⟩,(R u57 Z2939 57),Z4247⟩,⟨⟨(R (R Z912 u84 84) u90 90),(R Z5361 u90 90),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨(R u71 Z2019 71),(R Z7058 u28 28),(R u71 Z2019 71),(R u71 Z2019 71)⟩,Z3319,(R (R Z4575 u106 106) u117 117)⟩⟩,⟨⟨⟨Z295,(R Z5019 u106 106),Z295,Z295⟩,⟨(R u91 (R u76 Z1426 76) 91),(R Z5615 u106 106),(R u91 (R u76 Z1426 76) 91),(R u91 (R u76 Z1426 76) 91)⟩,⟨(R u127 Z2441 127),(R Z7470 u44 44),(R u127 Z2441 127),(R u127 Z2441 127)⟩,Z3692⟩,⟨⟨(R u76 Z584 76),(R Z5136 u84 84),(R u76 Z584 76),(R u76 Z584 76)⟩,⟨(R u65 Z1703 65),(R Z5777 u106 106),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R Z2664 u123 123),Z7825,(R Z2664 u123 123),(R Z2664 u123 123)⟩,Z3878⟩,⟨⟨(R u71 Z745 71),Z5261,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1871,(R Z6638 u44 44),Z1871,Z1871⟩,(R (R (R u121 Z2964 121) u123 123) u125 125),(R (R Z4299 u90 90) u117 117)⟩,⟨⟨Z1054,(R Z5391 u90 90),Z1054,Z1054⟩,⟨Z2071,Z7151,Z2071,Z2071⟩,Z3386,(R Z4659 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),(R Z4916 u84 84),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u24 (R u7 Z1135 7) 24),Z5527,(R u24 (R u7 Z1135 7) 24),(R u24 (R u7 Z1135 7) 24)⟩,⟨(R Z2161 u46 46),Z7263,(R Z2161 u46 46),(R Z2161 u46 46)⟩,Z3472⟩,⟨⟨(R u7 Z338 7),(R Z5060 u84 84),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u126 Z1530 126),Z5661,(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨(R u57 Z2509 57),(R Z7595 u28 28),(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3758⟩,⟨⟨Z632,(R Z5166 u84 84),Z632,Z632⟩,⟨Z1757,Z5841,Z1757,Z1757⟩,(R (R Z2714 u84 84) u120 120),(R (R Z4127 u84 84) u90 90)⟩,⟨⟨Z799,Z5296,Z799,Z799⟩,⟨(R (R Z1950 u46 46) u54 54),Z6930,(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,(R Z3121 u123 123),(R Z4431 u106 106)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4972,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u56 (R u24 Z1197 24) 56),Z5560,(R u56 (R u24 Z1197 24) 56),(R u56 (R u24 Z1197 24) 56)⟩,⟨Z2322,Z7300,Z2322,Z2322⟩,Z3595⟩,⟨⟨(R u65 Z422 65),(R (R Z5080 u84 84) u90 90),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u127 Z1588 127),Z5691,(R u127 Z1588 127),(R u127 Z1588 127)⟩,⟨Z2589,(R (R Z7744 u28 28) u44 44),Z2589,Z2589⟩,Z3791⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R (R Z5199 u90 90) u107 107),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨Z1803,(R Z6254 u28 28),Z1803,Z1803⟩,(R u127 Z2868 127),(R (R Z4175 u84 84) u117 117)⟩,⟨⟨(R u65 Z854 65),(R Z5345 u90 90),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u7 Z1987 7),(R Z7012 u44 44),(R u7 Z1987 7),(R u7 Z1987 7)⟩,(R u127 Z3257 127),Z4508⟩⟩,⟨⟨⟨Z268,Z4994,Z268,Z268⟩,⟨(R u91 Z1369 91),Z5592,(R u91 Z1369 91),(R u91 Z1369 91)⟩,⟨(R u126 Z2390 126),(R Z7446 u28 28),(R u126 Z2390 126),(R u126 Z2390 126)⟩,Z3656⟩,⟨⟨(R Z519 u27 27),(R Z5119 u84 84),(R Z519 u27 27),(R Z519 u27 27)⟩,⟨(R Z1658 u88 88),Z5741,(R Z1658 u88 88),(R Z1658 u88 88)⟩,⟨Z2634,Z7782,Z2634,Z2634⟩,Z3860⟩,⟨⟨(R u7 Z710 7),(R Z5238 u107 107),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u68 Z1851 68),(R Z6541 u28 28),(R u68 Z1851 68),(R u68 Z1851 68)⟩,(R u57 Z2943 57),(R Z4265 u90 90)⟩,⟨⟨Z917,(R Z5371 u90 90),Z917,Z917⟩,⟨Z2030,Z7075,Z2030,Z2030⟩,Z3328,(R Z4591 u107 107)⟩⟩,⟨⟨⟨(R u7 Z316 7),(R Z5024 u107 107),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1447,(R Z5620 u107 107),Z1447,Z1447⟩,⟨Z2463,Z7480,Z2463,Z2463⟩,Z3710⟩,⟨⟨(R u76 Z588 76),(R Z5143 u84 84),(R u76 Z588 76),(R u76 Z588 76)⟩,⟨Z1717,(R Z5790 u107 107),Z1717,Z1717⟩,⟨Z2670,Z7835,Z2670,Z2670⟩,(R Z4052 u84 84)⟩,⟨⟨Z758,(R (R Z5268 u106 106) u107 107),Z758,Z758⟩,⟨Z1897,(R Z6674 u44 44),Z1897,Z1897⟩,(R u62 (R u57 Z2971 57) 62),Z4371⟩,⟨⟨(R Z1075 u117 117),(R (R Z5399 u90 90) u117 117),(R Z1075 u117 117),(R Z1075 u117 117)⟩,⟨(R Z2079 u120 120),(R Z7163 u44 44),(R Z2079 u120 120),(R Z2079 u120 120)⟩,Z3424,Z4675⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p22195 ok22195)
