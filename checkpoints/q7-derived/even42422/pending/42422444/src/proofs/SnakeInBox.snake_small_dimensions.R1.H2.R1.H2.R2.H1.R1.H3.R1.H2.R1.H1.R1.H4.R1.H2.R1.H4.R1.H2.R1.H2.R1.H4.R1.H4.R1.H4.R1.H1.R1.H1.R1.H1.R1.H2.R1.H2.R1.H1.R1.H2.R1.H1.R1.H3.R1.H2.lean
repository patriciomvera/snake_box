import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1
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
private def s34151 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1116978477548142603) (lf 57349) (lf 57349)) (node (lf 8707709976289488486540) (lf 900814488306286632) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 1728707) (lf 119855223881786) (lf 1728707) (lf 1728707)) (node (lf 141303956185305) (lf 828743704423596040) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 81000833945388945089052676) (lf 119857237147676) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 136902151184567) (lf 819749693805723692) (lf 136902151184567) (lf 136902151184567)) (node (lf 12765696389844703002698) (lf 1008918475173527628) (lf 12765696389844703002698) (lf 12765696389844703002698)) (node (lf 3260687) (lf 6125012663782550487052) (lf 3260687) (lf 3260687))) (node (node (lf 50031738707987) (lf 112163071557696) (lf 50031738707987) (lf 50031738707987)) (node (lf 14161633475) (lf 954863182198259764) (lf 14161633475) (lf 14161633475)) (node (lf 129757943185572) (lf 1130494775330652172) (lf 129757943185572) (lf 129757943185572)) (node (lf 3506491) (lf 891813891221798932) (lf 3506491) (lf 3506491))) (node (node (lf 8338730055520019054755) (lf 1035913683047710748) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 1663051) (lf 8043645207327418089526) (lf 1663051) (lf 1663051)) (node (lf 7449960551) (lf 138001058676774) (lf 7449960551) (lf 7449960551)) (node (lf 3441003) (lf 855785095410728998) (lf 3441003) (lf 3441003)))) (node (node (node (lf 1335443) (lf 116553870114827) (lf 1335443) (lf 1335443)) (node (lf 3288703017) (lf 8456142888) (lf 3288703017) (lf 3288703017)) (node (lf 990910679573217476) (lf 9150503900445091135552) (lf 990910679573217476) (lf 990910679573217476)) (node (lf 2105595) (lf 6494001586253917896712) (lf 2105595) (lf 2105595))) (node (node (lf 2214731789) (lf 15435874344) (lf 2214731789) (lf 2214731789)) (node (lf 105565801250972) (lf 819749698637578284) (lf 105565801250972) (lf 105565801250972)) (node (lf 15101305037) (lf 116556689129556) (lf 15101305037) (lf 15101305037)) (node (lf 3244315) (lf 7969759128750899150860) (lf 3244315) (lf 3244315))) (node (node (lf 1279039888305635348) (lf 119860458373196) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 14295834821) (lf 900825483422728244) (lf 14295834821) (lf 14295834821)) (node (lf 131407143526567) (lf 138001058529300) (lf 131407143526567) (lf 131407143526567)) (node (lf 3342661) (lf 828750302701420570) (lf 3342661) (lf 3342661))) (node (node (lf 127005875298467) (lf 954848888547131420) (lf 127005875298467) (lf 127005875298467)) (node (lf 5167996997) (lf 8265096208204882935862) (lf 5167996997) (lf 5167996997)) (node (lf 1657385143260479536) (lf 138001058758704) (lf 1657385143260479536) (lf 1657385143260479536)) (node (lf 3424633) (lf 7969786166841337839658) (lf 3424633) (lf 3424633)))) (node (node (node (lf 13221568645) (lf 918839882200645643) (lf 13221568645) (lf 13221568645)) (node (lf 29140480991253) (lf 8456192040) (lf 29140480991253) (lf 29140480991253)) (node (lf 16577716423) (lf 105561572851776) (lf 16577716423) (lf 16577716423)) (node (lf 14093884496544365527102) (lf 882806691161735176) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 14161191059) (lf 12214255668) (lf 14161191059) (lf 14161191059)) (node (lf 175926222913568) (lf 8265042159511796252716) (lf 175926222913568) (lf 175926222913568)) (node (lf 6510338137) (lf 137998105485324) (lf 6510338137) (lf 6510338137)) (node (lf 3195173) (lf 6493947549655459119124) (lf 3195173) (lf 3195173))) (node (node (lf 1318945) (lf 14630764634) (lf 1318945) (lf 1318945)) (node (lf 1646665) (lf 112157300195380) (lf 1646665) (lf 1646665)) (node (lf 8121032745) (lf 1130491477735243802) (lf 8121032745) (lf 8121032745)) (node (lf 3211601) (lf 891813892027105312) (lf 3211601) (lf 3211601))) (node (node (lf 58827831877675) (lf 7527172387765978988572) (lf 58827831877675) (lf 58827831877675)) (node (lf 1062970472097464460) (lf 900825483422728250) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 2023651) (lf 1130514569895690302) (lf 2023651) (lf 2023651)) (node (lf 3408255) (lf 8781623053369664536624) (lf 3408255) (lf 3408255)))) (node (node (node (lf 9740205152083120300038) (lf 119855223881735) (lf 9740205152083120300038) (lf 9740205152083120300038)) (node (lf 105015777091763) (lf 116555346772008) (lf 105015777091763) (lf 105015777091763)) (node (lf 1549304248956297288) (lf 1008916276150272072) (lf 1549304248956297288) (lf 1549304248956297288)) (node (lf 3383707) (lf 8781695088973470040072) (lf 3383707) (lf 3383707))) (node (node (lf 85771907383428) (lf 116560447045686) (lf 85771907383428) (lf 85771907383428)) (node (lf 9445602264933595545760) (lf 8265123224305089069100) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 7181492323) (lf 1130496974085505032) (lf 7181492323) (lf 7181492323)) (node (lf 3244337) (lf 6272631656766815633428) (lf 3244337) (lf 3244337))) (node (node (lf 2617548835) (lf 1008892084880736284) (lf 2617548835) (lf 2617548835)) (node (lf 7047028745) (lf 136347495776308) (lf 7047028745) (lf 7047028745)) (node (lf 109412288176133265261609034) (lf 1130507970812559392) (lf 109412288176133265261609034) (lf 109412288176133265261609034)) (node (lf 3490139) (lf 7969786163542802956324) (lf 3490139) (lf 3490139))) (node (node (lf 11068532859376786292748) (lf 8265123215508996046876) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 6510190665) (lf 954875276826345530) (lf 6510190665) (lf 6510190665)) (node (lf 8121147447) (lf 1130534361910591562) (lf 8121147447) (lf 8121147447)) (node (lf 15435874315) (lf 1071984267011932264) (lf 15435874315) (lf 15435874315))))) (node (node (node (node (lf 548869) (lf 136347495235595) (lf 548869) (lf 548869)) (node (lf 1450151) (lf 1035922479140667432) (lf 1450151) (lf 1450151)) (node (lf 1744981) (lf 123153758814266) (lf 1744981) (lf 1744981)) (node (lf 1153058410315186392) (lf 5903651732698609958920) (lf 1153058410315186392) (lf 1153058410315186392))) (node (node (lf 112711552835717) (lf 136349911810076) (lf 112711552835717) (lf 112711552835717)) (node (lf 16644513974) (lf 981879282806980652) (lf 16644513974) (lf 16644513974)) (node (lf 104576584825607806998102042) (lf 112158642618444) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 3195157) (lf 6051252709085342334988) (lf 3195157) (lf 3195157))) (node (node (lf 10404369013426299748362) (lf 126456722931776) (lf 10404369013426299748362) (lf 10404369013426299748362)) (node (lf 46734143692867) (lf 100062672109620) (lf 46734143692867) (lf 46734143692867)) (node (lf 1892455) (lf 1130514566540247052) (lf 1892455) (lf 1892455)) (node (lf 3350935) (lf 1071957876316946452) (lf 3350935) (lf 3350935))) (node (node (lf 29139809902597) (lf 7084369465202851627036) (lf 29139809902597) (lf 29139809902597)) (node (lf 99739700883462732043010058) (lf 9150449851752004452406) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 8523735119) (lf 1130514568285077542) (lf 8523735119) (lf 8523735119)) (node (lf 3285391) (lf 972878685722574886) (lf 3285391) (lf 3285391)))) (node (node (node (lf 1089541) (lf 8456142859) (lf 1089541) (lf 1089541)) (node (lf 4362477585) (lf 1008906378532012072) (lf 4362477585) (lf 4362477585)) (node (lf 990910679573102740) (lf 954868681233039424) (lf 990910679573102740) (lf 990910679573102740)) (node (lf 2105581) (lf 7305658325498614562824) (lf 2105581) (lf 2105581))) (node (node (lf 3288473609) (lf 11543150636) (lf 3288473609) (lf 3288473609)) (node (lf 69823350956087) (lf 981879282807029804) (lf 69823350956087) (lf 69823350956087)) (node (lf 14832738461) (lf 9150593986731289870426) (lf 14832738461) (lf 14832738461)) (node (lf 3375389) (lf 8781442889593360089100) (lf 3375389) (lf 3375389))) (node (node (lf 88521223397525) (lf 136353133035596) (lf 88521223397525) (lf 88521223397525)) (node (lf 13758931077) (lf 1008911876090232884) (lf 13758931077) (lf 13758931077)) (node (lf 9076870068535266394310) (lf 1130488178931875862) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3260743) (lf 828753601236353050) (lf 3260743) (lf 3260743))) (node (node (lf 22542605918217) (lf 85769020981276) (lf 22542605918217) (lf 22542605918217)) (node (lf 7315497029) (lf 8265123229802647207990) (lf 7315497029) (lf 7315497029)) (node (lf 958515) (lf 1130514568956166192) (lf 958515) (lf 958515)) (node (lf 3539321) (lf 1071957877793341482) (lf 3539321) (lf 3539321)))) (node (node (node (lf 11074183301) (lf 105560230330379) (lf 11074183301) (lf 11074183301)) (node (lf 11363716796102272647188) (lf 918844280247222312) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 999917878626533526) (lf 8265060189303468556360) (lf 999917878626533526) (lf 999917878626533526)) (node (lf 141303889002688) (lf 1044936277747367944) (lf 141303889002688) (lf 141303889002688))) (node (node (lf 12013756563) (lf 13690830900) (lf 12013756563) (lf 12013756563)) (node (lf 106115691389089) (lf 900814491930394668) (lf 106115691389089) (lf 106115691389089)) (node (lf 1585320401457315872) (lf 138000118751274) (lf 1585320401457315872) (lf 1585320401457315872)) (node (lf 3260711) (lf 7969687075554907602964) (lf 3260711) (lf 3260711))) (node (node (lf 53330676293649) (lf 15033417824) (lf 53330676293649) (lf 53330676293649)) (node (lf 5973286983) (lf 1008922871206674484) (lf 5973286983) (lf 5973286983)) (node (lf 15638257865) (lf 1130500273828397082) (lf 15638257865) (lf 15638257865)) (node (lf 3391829) (lf 8191210140623480274976) (lf 3391829) (lf 3391829))) (node (node (lf 10994736881380184383498) (lf 7822338307344378200092) (lf 10994736881380184383498) (lf 10994736881380184383498)) (node (lf 647239) (lf 1008911876090232890) (lf 647239) (lf 647239)) (node (lf 2056403) (lf 1130534361105285182) (lf 2056403) (lf 2056403)) (node (lf 10469212167) (lf 1071961177267748926) (lf 10469212167) (lf 10469212167)))) (node (node (node (lf 13422895236) (lf 126452293746699) (lf 13422895236) (lf 13422895236)) (node (lf 105015777091735) (lf 119853881704488) (lf 105015777091735) (lf 105015777091735)) (node (lf 15101272265) (lf 1117002667207360584) (lf 15101272265) (lf 15101272265)) (node (lf 3260681) (lf 6124985642184786214924) (lf 3260681) (lf 3260681))) (node (node (lf 954848892909928580) (lf 12214845494) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 4765294659) (lf 1008900881645305900) (lf 4765294659) (lf 4765294659)) (node (lf 1859779) (lf 1130511267736879112) (lf 1859779) (lf 1859779)) (node (lf 3473717) (lf 6494001592850987663380) (lf 3473717) (lf 3473717))) (node (node (lf 3422871587) (lf 85770363011100) (lf 3422871587) (lf 3422871587)) (node (lf 128107668906183) (lf 900819985864540214) (lf 128107668906183) (lf 128107668906183)) (node (lf 109412288176132714901618730) (lf 1071944680097038368) (lf 109412288176132714901618730) (lf 109412288176132714901618730)) (node (lf 3293535) (lf 891813892295540772) (lf 3293535) (lf 3293535))) (node (node (lf 103915460059301) (lf 8486511165991677591580) (lf 103915460059301) (lf 103915460059301)) (node (lf 6510157841) (lf 112157300195386) (lf 6510157841) (lf 6510157841)) (node (lf 16712130791) (lf 5460866824533992112136) (lf 16712130791) (lf 16712130791)) (node (lf 1032203) (lf 8560181070686570725444) (lf 1032203) (lf 1032203))))) (node (node (node (node (lf 548875) (lf 94561892663307) (lf 548875) (lf 548875)) (node (lf 1564843) (lf 3892740136) (lf 1564843) (lf 1564843)) (node (lf 12544308436063486623764) (lf 136347898544186) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 2056315) (lf 8560009900915381501960) (lf 2056315) (lf 2056315))) (node (node (lf 112161729912964) (lf 12214255656) (lf 112161729912964) (lf 112161729912964)) (node (lf 34638576050203) (lf 94566456131628) (lf 34638576050203) (lf 34638576050203)) (node (lf 9224371956933029675210) (lf 9150566961834990714964) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3162391) (lf 7231844329804901122060) (lf 3162391) (lf 3162391))) (node (node (lf 14631010459) (lf 112163608428616) (lf 14631010459) (lf 14631010459)) (node (lf 11953868503918762827780) (lf 112155286782004) (lf 11953868503918762827780) (lf 11953868503918762827780)) (node (lf 61029808136231) (lf 1130485979774369812) (lf 61029808136231) (lf 61029808136231)) (node (lf 3473729) (lf 7969903248337021779988) (lf 3473729) (lf 3473729))) (node (node (lf 11611185285) (lf 8043600157037493141532) (lf 11611185285) (lf 11611185285)) (node (lf 120410282221763) (lf 900819988146356278) (lf 120410282221763) (lf 120410282221763)) (node (lf 7449976937) (lf 1130507971483648042) (lf 7449976937) (lf 7449976937)) (node (lf 3457393) (lf 8560145025396877279270) (lf 3457393) (lf 3457393)))) (node (node (node (lf 4630585349) (lf 109955995090951) (lf 4630585349) (lf 4630585349)) (node (lf 1466419) (lf 100064014286888) (lf 1466419) (lf 1466419)) (node (lf 16577716441) (lf 981890278997311552) (lf 16577716441) (lf 16577716441)) (node (lf 1941693) (lf 828755799051681800) (lf 1941693) (lf 1941693))) (node (node (lf 401425) (lf 112161729380396) (lf 401425) (lf 401425)) (node (lf 1432213954964701238) (lf 8043645201829859950636) (lf 1432213954964701238) (lf 1432213954964701238)) (node (lf 69825364451407) (lf 119855224012890) (lf 69825364451407) (lf 69825364451407)) (node (lf 3490077) (lf 909828289194442764) (lf 3490077) (lf 3490077))) (node (node (lf 88521223348365) (lf 126458065109076) (lf 88521223348365) (lf 88521223348365)) (node (lf 12027628456416746422278) (lf 105561572507700) (lf 12027628456416746422278) (lf 12027628456416746422278)) (node (lf 1908841) (lf 1130496975025029142) (lf 1908841) (lf 1908841)) (node (lf 3195211) (lf 6494001599448057430048) (lf 3195211) (lf 3195211))) (node (node (lf 57727112241161) (lf 7527136358968959959068) (lf 57727112241161) (lf 57727112241161)) (node (lf 112713566560397) (lf 981884782781349942) (lf 112713566560397) (lf 112713566560397)) (node (lf 974899) (lf 1130534360165761072) (lf 974899) (lf 974899)) (node (lf 3391869) (lf 909828291610361904) (lf 3391869) (lf 3391869)))) (node (node (node (lf 188423) (lf 1117004865827602443) (lf 188423) (lf 188423)) (node (lf 34638307581975) (lf 109959619084328) (lf 34638307581975) (lf 34638307581975)) (node (lf 1108007568218308758) (lf 8486457146985404858440) (lf 1108007568218308758) (lf 1108007568218308758)) (node (lf 3252619) (lf 8560145008904202862600) (lf 3252619) (lf 3252619))) (node (node (lf 46731190509587) (lf 15435874356) (lf 46731190509587) (lf 46731190509587)) (node (lf 106115557171377) (lf 8486421102795223040044) (lf 106115557171377) (lf 106115557171377)) (node (lf 141302345441441) (lf 138004682154094) (lf 141302345441441) (lf 141302345441441)) (node (lf 3195179) (lf 6493974571253223391252) (lf 3195179) (lf 3195179))) (node (node (lf 1297089473536073744) (lf 16643981418) (lf 1297089473536073744) (lf 1297089473536073744)) (node (lf 57729259986953) (lf 116556688949300) (lf 57729259986953) (lf 57729259986953)) (node (lf 61030211084387) (lf 1130512368456482842) (lf 61030211084387) (lf 61030211084387)) (node (lf 3178841) (lf 7305658340891777351716) (lf 3178841) (lf 3178841))) (node (node (lf 1417261) (lf 9150503880653881835548) (lf 1417261) (lf 1417261)) (node (lf 6375989323) (lf 105561572507706) (lf 6375989323) (lf 6375989323)) (node (lf 1728691) (lf 1130534361507938372) (lf 1728691) (lf 1728691)) (node (lf 425991) (lf 1044942878038360132) (lf 425991) (lf 425991)))) (node (node (node (lf 352267) (lf 94568469331996) (lf 352267) (lf 352267)) (node (lf 105015642841239) (lf 123152416636968) (lf 105015642841239) (lf 105015642841239)) (node (lf 136904298930389) (lf 8265123241897275113548) (lf 136904298930389) (lf 136904298930389)) (node (lf 3195149) (lf 7231790286609372577804) (lf 3195149) (lf 3195149))) (node (node (lf 152833659912198) (lf 14227767354) (lf 152833659912198) (lf 152833659912198)) (node (lf 5570617411) (lf 9150620983040286703660) (lf 5570617411) (lf 5570617411)) (node (lf 15906709731) (lf 1130525561388253192) (lf 15906709731) (lf 15906709731)) (node (lf 3408183) (lf 8560036929110215540756) (lf 3408183) (lf 3408183))) (node (node (lf 11208532131) (lf 774704904928591900) (lf 11208532131) (lf 11208532131)) (node (lf 119310502109321) (lf 1008906378532044854) (lf 119310502109321) (lf 119310502109321)) (node (lf 7315742765) (lf 1130500274499485732) (lf 7315742765) (lf 7315742765)) (node (lf 3490145) (lf 8781623046772594769956) (lf 3490145) (lf 3490145))) (node (node (lf 103915728511141) (lf 1035913683316555804) (lf 103915728511141) (lf 103915728511141)) (node (lf 6107603027) (lf 1008922871206674490) (lf 6107603027) (lf 6107603027)) (node (lf 16577781943) (lf 6493884492663606050824) (lf 16577781943) (lf 16577781943)) (lf 864776894657298443)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1116987273641295883) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1958079) (lf 119852807651368) (lf 1958079) (lf 1958079)) (node (lf 117112149942421) (lf 900825487046672448) (lf 117112149942421) (lf 117112149942421)) (node (lf 1007675) (lf 7305649318299359805448) (lf 1007675) (lf 1007675))) (node (node (lf 139271) (lf 13690830888) (lf 139271) (lf 139271)) (node (lf 11585104749883086422042) (lf 7527091331768779194412) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 14832853205) (lf 9150593983432754987092) (lf 14832853205) (lf 14832853205)) (node (lf 3293463) (lf 6494001588452941152268) (lf 3293463) (lf 3293463))) (node (node (lf 18143888236565) (lf 13422641224) (lf 18143888236565) (lf 18143888236565)) (node (lf 13758931139) (lf 126450682773556) (lf 13758931139) (lf 13758931139)) (node (lf 128108608643271) (lf 1130496974890811412) (lf 128108608643271) (lf 128108608643271)) (node (lf 3178821) (lf 855785094336987158) (lf 3178821) (lf 3178821))) (node (node (lf 10847144904496058220550) (lf 9150404801462079504412) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 14631403723) (lf 8265060179407863906358) (lf 14631403723) (lf 14631403723)) (node (lf 893033) (lf 1130522265135022122) (lf 893033) (lf 893033)) (node (lf 3506547) (lf 8560181054193896308774) (lf 3506547) (lf 3506547)))) (node (node (node (lf 4630683653) (lf 7114014727) (lf 4630683653) (lf 4630683653)) (node (lf 3959840803) (lf 123151745237032) (lf 3959840803) (lf 3959840803)) (node (lf 16577667223) (lf 1008911878103760960) (lf 16577667223) (lf 16577667223)) (node (lf 69826438225983) (lf 7969786148149640167432) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 1812127763) (lf 126455380754476) (lf 1812127763) (lf 1812127763)) (node (lf 35738356162593) (lf 864785694911365164) (lf 35738356162593) (lf 35738356162593)) (node (lf 1576329145188302926) (lf 1117015861346893920) (lf 1576329145188302926) (lf 1576329145188302926)) (node (lf 3244321) (lf 828744804740546580) (lf 3244321) (lf 3244321))) (node (node (lf 8117414157133615939732) (lf 123159932829786) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 13490512067) (lf 109959619084340) (lf 13490512067) (lf 13490512067)) (node (lf 66527500755017) (lf 1130512368188047382) (lf 66527500755017) (lf 66527500755017)) (node (lf 3391821) (lf 828759099197227040) (lf 3391821) (lf 3391821))) (node (node (lf 57727649128457) (lf 8486367050803601473564) (lf 57727649128457) (lf 57727649128457)) (node (lf 130305886822541) (lf 1035927976967716918) (lf 130305886822541) (lf 130305886822541)) (node (lf 811059) (lf 127555697860712) (lf 811059) (lf 811059)) (node (lf 3506557) (lf 8560145030894435418160) (lf 3506557) (lf 3506557)))) (node (node (node (lf 9740061023700435124228) (lf 116556688949259) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 11437512784544503578662) (lf 1117004865827602472) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 66526426865737) (lf 981894677043822664) (lf 66526426865737) (lf 66526426865737)) (node (lf 3449251) (lf 7969885227341442498568) (lf 3449251) (lf 3449251))) (node (node (lf 46732801122309) (lf 12214288438) (lf 46732801122309) (lf 46732801122309)) (node (lf 141300197695665) (lf 8265096202707324796972) (lf 141300197695665) (lf 141300197695665)) (node (lf 1153045214564941984) (lf 1130488177992351752) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 3375405) (lf 7969714097152671875092) (lf 3375405) (lf 3375405))) (node (node (lf 123158188531868) (lf 85765799608348) (lf 123158188531868) (lf 123158188531868)) (node (lf 48933166948361) (lf 123152416636980) (lf 48933166948361) (lf 48933166948361)) (node (lf 59930564976683) (lf 1130534358689366042) (lf 59930564976683) (lf 59930564976683)) (node (lf 3359067) (lf 828755800930730020) (lf 3359067) (lf 3359067))) (node (node (lf 59926403964965) (lf 8486457122796149047324) (lf 59926403964965) (lf 59926403964965)) (node (lf 7449862223) (lf 1008916274136809530) (lf 7449862223) (lf 7449862223)) (node (lf 958517) (lf 1130534361642156102) (lf 958517) (lf 958517)) (node (lf 12885426187) (lf 1071965575314260038) (lf 12885426187) (lf 12885426187)))) (node (node (node (lf 42333143965709) (lf 105563585773596) (lf 42333143965709) (lf 42333143965709)) (node (lf 9076653869361651925142) (lf 1117019159478976552) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1794139) (lf 981896877409255500) (lf 1794139) (lf 1794139)) (node (lf 3326221) (lf 8191020978444014092300) (lf 3326221) (lf 3326221))) (node (node (lf 12282159251) (lf 868410) (lf 12282159251) (lf 12282159251)) (node (lf 15235326147) (lf 100059450884148) (lf 15235326147) (lf 15235326147)) (node (lf 15906709701) (lf 1130485979237498892) (lf 15906709701) (lf 15906709701)) (node (lf 3359035) (lf 8560081965106489327636) (lf 3359035) (lf 3359035))) (node (node (lf 12013854883) (lf 900805692213329948) (lf 12013854883) (lf 12013854883)) (node (lf 972888033719779464) (lf 100064014319670) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 1941709) (lf 1130514568150859812) (lf 1941709) (lf 1941709)) (node (lf 3424615) (lf 7010555472807673069606) (lf 3424615) (lf 3424615))) (node (node (lf 130303739076749) (lf 94561490010152) (lf 130303739076749) (lf 130303739076749)) (node (lf 14698586323) (lf 116556688949306) (lf 14698586323) (lf 14698586323)) (node (lf 1693419988264583272) (lf 5903624711100845686792) (lf 1693419988264583272) (lf 1693419988264583272)) (lf 1008892084880637959))))) (node (node (node (node (node (lf 90117) (lf 85770362912779) (lf 90117) (lf 90117)) (node (lf 8707709974640019669132) (lf 918828887084204072) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 1728659) (lf 1035951066443415610) (lf 1728659) (lf 1728659)) (node (lf 141303956185273) (lf 7231790284410349322248) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 81000834017446539126980612) (lf 123155772080156) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 12886417590) (lf 864785690750517292) (lf 12886417590) (lf 12886417590)) (node (lf 12765696389844703002650) (lf 1035940071595622476) (lf 12765696389844703002650) (lf 12765696389844703002650)) (node (lf 3293455) (lf 7010456379322219577356) (lf 3293455) (lf 3293455))) (node (node (lf 10404224881745549475850) (lf 116561118134336) (lf 10404224881745549475850) (lf 10404224881745549475850)) (node (lf 15235375299) (lf 981884780365135924) (lf 15235375299) (lf 15235375299)) (node (lf 127558517031076) (lf 1130496974353940492) (lf 127558517031076) (lf 127558517031076)) (node (lf 3522875) (lf 972878684514615316) (lf 3522875) (lf 3522875))) (node (node (lf 1351717) (lf 1116978477548339228) (lf 1351717) (lf 1351717)) (node (lf 58829979623499) (lf 8265006136212335362102) (lf 58829979623499) (lf 58829979623499)) (node (lf 8523735147) (lf 1130507971215212582) (lf 8523735147) (lf 8523735147)) (node (lf 3457387) (lf 882806693175001126) (lf 3457387) (lf 3457387)))) (node (node (node (lf 1597587) (lf 7113965579) (lf 1597587) (lf 1597587)) (node (lf 4362477613) (lf 900819985864507432) (lf 4362477613) (lf 4362477613)) (node (lf 990910679573217428) (lf 8043735284817523802176) (lf 990910679573217428) (lf 990910679573217428)) (node (lf 2056429) (lf 828753600028393480) (lf 2056429) (lf 2056429))) (node (node (lf 3288473613) (lf 868392) (lf 3288473613) (lf 3288473613)) (node (lf 1564735) (lf 864785690750566444) (lf 1564735) (lf 1564735)) (node (lf 15101304989) (lf 1117009264277127252) (lf 15101304989) (lf 15101304989)) (node (lf 3277083) (lf 828759097855049740) (lf 3277083) (lf 3277083))) (node (node (lf 1279039888305635340) (lf 123158993305676) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 13490495621) (lf 918839882200645684) (lf 13490495621) (lf 13490495621)) (node (lf 127008828350631) (lf 1130507970007253012) (lf 127008828350631) (lf 127008828350631)) (node (lf 3162439) (lf 7010483408616565243930) (lf 3162439) (lf 3162439))) (node (node (lf 15503646887) (lf 981870486714007580) (lf 15503646887) (lf 15503646887)) (node (lf 5167996941) (lf 8486457137089800208438) (lf 5167996941) (lf 5167996941)) (node (lf 974965) (lf 1130507971886301232) (lf 974965) (lf 974965)) (node (lf 3449251) (lf 855785095679164458) (lf 3449251) (lf 3449251)))) (node (node (node (lf 10000375941) (lf 981890277923356679) (lf 10000375941) (lf 10000375941)) (node (lf 1387172460461703204) (lf 954868679756480552) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 14966907031) (lf 1116998269160849472) (lf 14966907031) (lf 14966907031)) (node (lf 17249018081) (lf 891813890416492552) (lf 17249018081) (lf 17249018081))) (node (node (lf 10403111059) (lf 475188) (lf 10403111059) (lf 10403111059)) (node (lf 106115691421881) (lf 8486403088396713525292) (lf 106115691421881) (lf 106115691421881)) (node (lf 53332690018337) (lf 137998776573974) (lf 53332690018337) (lf 53332690018337)) (node (lf 3162407) (lf 828747003763834900) (lf 3162407) (lf 3162407))) (node (node (lf 35736342732817) (lf 126458870415456) (lf 35736342732817) (lf 35736342732817)) (node (lf 4899528773) (lf 1117004865827602484) (lf 4899528773) (lf 4899528773)) (node (lf 7047028777) (lf 1130493676758532122) (lf 7047028777) (lf 7047028777)) (node (lf 3244369) (lf 909828290536620064) (lf 3244369) (lf 3244369))) (node (node (lf 58827831861283) (lf 7822320292945868685340) (lf 58827831861283) (lf 58827831861283)) (node (lf 8707854107422429315212) (lf 918839882200645690) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 2023635) (lf 1130522266477199422) (lf 2023635) (lf 2023635)) (node (lf 3441023) (lf 8781695110963702595632) (lf 3441023) (lf 3441023)))) (node (node (node (lf 1122436) (lf 119855223881739) (lf 1122436) (lf 1122436)) (node (lf 101717107957927) (lf 1117009263874179112) (lf 101717107957927) (lf 101717107957927)) (node (lf 15101272277) (lf 1035937872572366920) (lf 15101272277) (lf 15101272277)) (node (lf 3178761) (lf 5534689831825006821388) (lf 3178761) (lf 3178761))) (node (node (lf 954848892909928580) (lf 119858981978166) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 9445602264933595480224) (lf 8486484153190006341676) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 6913024067) (lf 1130500272620437512) (lf 6913024067) (lf 6913024067)) (node (lf 3375413) (lf 6493992585651732906004) (lf 3375413) (lf 3375413))) (node (node (lf 2885984291) (lf 1035913683047612444) (lf 2885984291) (lf 2885984291)) (node (lf 119310502125765) (lf 8456585268) (lf 119310502125765) (lf 119310502125765)) (node (lf 109412288176133265261609002) (lf 1130512368859136032) (lf 109412288176133265261609002) (lf 109412288176133265261609002)) (node (lf 3539291) (lf 8560081973902582349860) (lf 3539291) (lf 3539291))) (node (node (lf 11068532857727317475340) (lf 981870487788011548) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 630857) (lf 981896874993221690) (lf 630857) (lf 630857)) (node (lf 8523800679) (lf 1130534362850115672) (lf 8523800679) (lf 8523800679)) (node (lf 868363) (lf 7969885257028256448574) (lf 868363) (lf 868363))))) (node (node (node (node (lf 155655) (lf 8456044555) (lf 155655) (lf 155655)) (node (lf 1564849) (lf 1116987273641295912) (lf 1564849) (lf 1564849)) (node (lf 48933972369429) (lf 126450951569466) (lf 48933972369429) (lf 48933972369429)) (node (lf 1153058410315186360) (lf 6125039683181291503624) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 112711552966797) (lf 10470015004) (lf 112711552966797) (lf 112711552966797)) (node (lf 136352328261814) (lf 1008900880973856812) (lf 136352328261814) (lf 136352328261814)) (node (lf 122610379350219) (lf 1117004866230616140) (lf 122610379350219) (lf 122610379350219)) (node (lf 3227925) (lf 6125039685380314759180) (lf 3227925) (lf 3227925))) (node (node (lf 120407060603027) (lf 12885770304) (lf 120407060603027) (lf 120407060603027)) (node (lf 46734412161093) (lf 100064014286900) (lf 46734412161093) (lf 46734412161093)) (node (lf 61029942616135) (lf 1130522263121756172) (lf 61029942616135) (lf 61029942616135)) (node (lf 3375425) (lf 7305793440084505690132) (lf 3375425) (lf 3375425))) (node (node (lf 88253503491431971867082756) (lf 7379517370382741323804) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 99740291179273090748661770) (lf 864791192469504054) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 69826438324327) (lf 1130525563401519142) (lf 69826438324327) (lf 69826438324327)) (node (lf 3375473) (lf 999900283486847014) (lf 3375473) (lf 3375473)))) (node (node (node (lf 872488965) (lf 100059450884103) (lf 872488965) (lf 872488965)) (node (lf 11215908654132547092496) (lf 1035927976698888232) (lf 11215908654132547092496) (lf 11215908654132547092496)) (node (lf 14564352199) (lf 9150539929242110165056) (lf 14564352199) (lf 14564352199)) (node (lf 2105565) (lf 7969741112153366380552) (lf 2105565) (lf 2105565))) (node (node (lf 139273) (lf 11543199788) (lf 139273) (lf 139273)) (node (lf 69823216705591) (lf 94565114003500) (lf 69823216705591) (lf 69823216705591)) (node (lf 1826911) (lf 1035947768177016922) (lf 1826911) (lf 1826911)) (node (lf 3391773) (lf 855785093665898508) (lf 3391773) (lf 3391773))) (node (node (lf 88521223397517) (lf 13691240524) (lf 88521223397517) (lf 88521223397517)) (node (lf 14295801989) (lf 1035933474257109044) (lf 14295801989) (lf 14295801989)) (node (lf 9076870068535266394278) (lf 1130491477466808342) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3293511) (lf 828759098794573850) (lf 3293511) (lf 3293511))) (node (node (lf 57727112241189) (lf 1116978477548388380) (lf 57727112241189) (lf 57727112241189)) (node (lf 5167947789) (lf 8486484158687564480566) (lf 5167947789) (lf 5167947789)) (node (lf 1007735) (lf 1130525564072607792) (lf 1007735) (lf 1007735)) (node (lf 3187075) (lf 855785096081817648) (lf 3187075) (lf 3187075)))) (node (node (node (lf 13221666949) (lf 105561572507659) (lf 13221666949) (lf 13221666949)) (node (lf 1387172460461588500) (lf 954873077803057192) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 1108007568621060246) (lf 918844282260521032) (lf 1108007568621060246) (lf 1108007568621060246)) (node (lf 3162371) (lf 1071957875511640072) (lf 3162371) (lf 3162371))) (node (node (lf 14161240211) (lf 14227767348) (lf 14161240211) (lf 14161240211)) (node (lf 141300197744825) (lf 7822338316140471222316) (lf 141300197744825) (lf 141300197744825)) (node (lf 123710025212065) (lf 138001460928574) (lf 123710025212065) (lf 123710025212065)) (node (lf 3309863) (lf 8781343814799604269076) (lf 3309863) (lf 3309863))) (node (node (lf 1297071879269613584) (lf 15435907174) (lf 1297071879269613584) (lf 1297071879269613584)) (node (lf 7047028807) (lf 1035944469373550644) (lf 7047028807) (lf 7047028807)) (node (lf 136904835915977) (lf 138001058578458) (lf 136904835915977) (lf 136904835915977)) (node (lf 3424597) (lf 8781505950983259668512) (lf 3424597) (lf 3424597))) (node (node (lf 10994736881380117200906) (lf 8265060165114212745244) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 778319) (lf 1035933474257109050) (lf 778319) (lf 778319)) (node (lf 2056371) (lf 1130512371275055172) (lf 2056371) (lf 2056371)) (node (lf 10469212171) (lf 891820490707484740) (lf 10469212171) (lf 10469212171)))) (node (node (node (lf 1638537) (lf 136347495776267) (lf 1638537) (lf 1638537)) (node (lf 135802505339063) (lf 1117012562409111592) (lf 135802505339063) (lf 135802505339063)) (node (lf 16711950553) (lf 954875278302806092) (lf 16711950553) (lf 16711950553)) (node (lf 3293449) (lf 6272559594774731063308) (lf 3293449) (lf 3293449))) (node (node (lf 116558702747780) (lf 12885426234) (lf 116558702747780) (lf 116558702747780)) (node (lf 5033730115) (lf 9150593961442522431532) (lf 5033730115) (lf 5033730115)) (node (lf 1859747) (lf 1130512367248523272) (lf 1859747) (lf 1859747)) (node (lf 3506485) (lf 828753600833699860) (lf 3506485) (lf 3506485))) (node (node (lf 6644097059) (lf 6715389547731715719196) (lf 6644097059) (lf 6644097059)) (node (lf 119310502125705) (lf 918834384642457654) (lf 119310502125705) (lf 119310502125705)) (node (lf 1941613) (lf 1130534359092019232) (lf 1941613) (lf 1941613)) (node (lf 3318163) (lf 972878685588357156) (lf 3318163) (lf 3318163))) (node (node (lf 95119232770189) (lf 1008892085552283676) (lf 95119232770189) (lf 95119232770189)) (node (lf 598033) (lf 1117004865827602490) (lf 598033) (lf 598033)) (node (lf 2040055) (lf 5682227753418909384712) (lf 2040055) (lf 2040055)) (node (lf 774704900767711243) (lf 8781695121958818873412) (lf 774704900767711243) (lf 774704900767711243))))) (node (node (node (node (lf 286739) (lf 864785690750451719) (lf 286739) (lf 286739)) (node (lf 1958059) (lf 109955995041832) (lf 1958059) (lf 1958059)) (node (lf 12544308434414017740820) (lf 7822320312737077985344) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 1040507) (lf 6125057697579801018376) (lf 1040507) (lf 1040507))) (node (node (lf 112161730035853) (lf 475176) (lf 112161730035853) (lf 112161730035853)) (node (lf 11585104751532957909034) (lf 819749694074175532) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 9224371956933029675162) (lf 981901275455766612) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3211543) (lf 7969714092754625363980) (lf 3211543) (lf 3211543))) (node (node (lf 119857237680274) (lf 116561655005256) (lf 119857237680274) (lf 119857237680274)) (node (lf 117111478853827) (lf 116553870164020) (lf 117111478853827) (lf 117111478853827)) (node (lf 65427854647335) (lf 1130488178797658132) (lf 65427854647335) (lf 65427854647335)) (node (lf 3506497) (lf 8781623037976501747732) (lf 3506497) (lf 3506497))) (node (node (lf 94569074278532) (lf 8264961085922410414108) (lf 94569074278532) (lf 94569074278532)) (node (lf 119860459299010) (lf 900819989488533558) (lf 119860459299010) (lf 119860459299010)) (node (lf 7449976881) (lf 1130511270018580522) (lf 7449976881) (lf 7449976881)) (node (lf 3482023) (lf 7305793449980110340134) (lf 3482023) (lf 3482023)))) (node (node (node (lf 1409392645) (lf 112155286781963) (lf 1409392645) (lf 1409392645)) (node (lf 3691421747) (lf 109955995090984) (lf 3691421747) (lf 3691421747)) (node (lf 14967054487) (lf 9150566950839874437184) (lf 14967054487) (lf 14967054487)) (node (lf 1810621) (lf 828759097586614280) (lf 1810621) (lf 1810621))) (node (node (lf 1204243) (lf 116559775957036) (lf 1204243) (lf 1204243)) (node (lf 12953575607) (lf 8265006130714777223212) (lf 12953575607) (lf 12953575607)) (node (lf 1576312652513886286) (lf 1035951066711900256) (lf 1576312652513886286) (lf 1576312652513886286)) (node (lf 3522845) (lf 972878683977744396) (lf 3522845) (lf 3522845))) (node (node (lf 103914654638229) (lf 14227947604) (lf 103914654638229) (lf 103914654638229)) (node (lf 98531217785703672605851654) (lf 918844280247222324) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 8121032807) (lf 1130500273559961622) (lf 8121032807) (lf 8121032807)) (node (lf 3244363) (lf 828753601639006240) (lf 3244363) (lf 3244363))) (node (node (lf 26940786647049) (lf 7822284264148849655836) (lf 26940786647049) (lf 26940786647049)) (node (lf 121509793849485) (lf 8486511180285328752694) (lf 121509793849485) (lf 121509793849485)) (node (lf 1007699) (lf 104465953628222) (lf 1007699) (lf 1007699)) (node (lf 3416479) (lf 972878686393663536) (lf 3416479) (lf 3416479)))) (node (node (node (lf 319495) (lf 112158642372619) (lf 319495) (lf 319495)) (node (lf 65425170161703) (lf 981896874993221672) (lf 65425170161703) (lf 65425170161703)) (node (lf 1777753) (lf 954873079279550536) (lf 1777753) (lf 1777753)) (node (lf 3260675) (lf 7305793433487435923464) (lf 3260675) (lf 3260675))) (node (node (lf 46732801122323) (lf 868404) (lf 46732801122323) (lf 46732801122323)) (node (lf 106115557171361) (lf 918828889097732140) (lf 106115557171361) (lf 106115557171361)) (node (lf 1153045214564942040) (lf 1130480481410842632) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 3244331) (lf 828750302298767380) (lf 3244331) (lf 3244331))) (node (node (lf 123708011454621) (lf 1032298) (lf 123708011454621) (lf 123708011454621)) (node (lf 5973286981) (lf 119853881704500) (lf 5973286981) (lf 5973286981)) (node (lf 61030211084363) (lf 1130514567479771162) (lf 61030211084363) (lf 61030211084363)) (node (lf 3227993) (lf 7969741127546529169444) (lf 3227993) (lf 3227993))) (node (node (lf 26941055131685) (lf 918820094346887196) (lf 26941055131685) (lf 26941055131685)) (node (lf 7449731147) (lf 918844280247222330) (lf 7449731147) (lf 7449731147)) (node (lf 1126035161941164210) (lf 1130514570432561222) (lf 1126035161941164210) (lf 1126035161941164210)) (node (lf 425995) (lf 1071964475802632260) (lf 425995) (lf 425995)))) (node (node (node (lf 614411) (lf 10469408796) (lf 614411) (lf 614411)) (node (lf 100617327796375) (lf 1117015860944044072) (lf 100617327796375) (lf 100617327796375)) (node (lf 136903762026697) (lf 8486484170782192386124) (lf 136903762026697) (lf 136903762026697)) (node (lf 3244301) (lf 7305577262904345001996) (lf 3244301) (lf 3244301))) (node (node (lf 1252030384766599174) (lf 14630469690) (lf 1252030384766599174) (lf 1252030384766599174)) (node (lf 13356277955) (lf 1116987273641803820) (lf 13356277955) (lf 13356277955)) (node (lf 15638225093) (lf 1130531058946473992) (lf 15638225093) (lf 15638225093)) (node (lf 3424567) (lf 6494019607249497178132) (lf 3424567) (lf 3424567))) (node (node (lf 11476967587) (lf 9150359765465805717532) (lf 11476967587) (lf 11476967587)) (node (lf 128106595131529) (lf 1035927976698921014) (lf 128106595131529) (lf 128106595131529)) (node (lf 893005) (lf 138001058660388) (lf 893005) (lf 893005)) (node (lf 3514795) (lf 8781695104366632828964) (lf 3514795) (lf 3514795))) (node (node (lf 97318390243469) (lf 1035913684658733084) (lf 97318390243469) (lf 97318390243469)) (node (lf 6107586627) (lf 1035944469373550650) (lf 6107586627) (lf 6107586627)) (node (lf 2023607) (lf 828739306377019400) (lf 2023607) (lf 2023607)) (lf 918820090991050763)))) (node (node (node (node (lf 1204357) (lf 94566456066059) (lf 1204357) (lf 1204357)) (node (lf 1071961176731369638) (lf 123151745187880) (lf 1071961176731369638) (lf 1071961176731369638)) (node (lf 121510599237829) (lf 7822338327135587500096) (lf 121510599237829) (lf 121510599237829)) (node (lf 2056411) (lf 7969732104954111623176) (lf 2056411) (lf 2056411))) (node (node (lf 647185) (lf 14227767336) (lf 647185) (lf 647185)) (node (lf 12953559213) (lf 7822239236948668891180) (lf 12953559213) (lf 12953559213)) (node (lf 14832853197) (lf 1008922873220038740) (lf 14832853197) (lf 14832853197)) (node (lf 3326231) (lf 828753600296828940) (lf 3326231) (lf 3326231))) (node (node (lf 18143888236557) (lf 136352864600136) (lf 18143888236557) (lf 18143888236557)) (node (lf 14295802051) (lf 7114014772) (lf 14295802051) (lf 14295802051)) (node (lf 131407277777095) (lf 792714906532446228) (lf 131407277777095) (lf 131407277777095)) (node (lf 3195205) (lf 1044936278686892054) (lf 3195205) (lf 3195205))) (node (node (lf 10847144912192706764806) (lf 819740902544556060) (lf 10847144912192706764806) (lf 10847144912192706764806)) (node (lf 119860459299010) (lf 918834386655871030) (lf 119860459299010) (lf 119860459299010)) (node (lf 7315726385) (lf 1130525563669954602) (lf 7315726385) (lf 7315726385)) (node (lf 3252619) (lf 8560262118987189125158) (lf 3252619) (lf 3252619)))) (node (node (node (lf 9463472261) (lf 7114014731) (lf 9463472261) (lf 9463472261)) (node (lf 12282388643) (lf 126450682773544) (lf 12282388643) (lf 12282388643)) (node (lf 14967005383) (lf 1035933474525855808) (lf 14967005383) (lf 14967005383)) (node (lf 14093884496544902529118) (lf 8560081958509419560968) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 10134659219) (lf 11543593004) (lf 10134659219) (lf 10134659219)) (node (lf 175926223028272) (lf 7527172396562072010796) (lf 175926223028272) (lf 175926223028272)) (node (lf 15101321435) (lf 1117019159479009382) (lf 15101321435) (lf 15101321435)) (node (lf 3277089) (lf 7969669061156398088212) (lf 3277089) (lf 3277089))) (node (node (lf 8117414157133615939724) (lf 126458467762266) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 15503794375) (lf 954875276826345524) (lf 15503794375) (lf 15503794375)) (node (lf 66527500754985) (lf 1130514567211335702) (lf 66527500754985) (lf 66527500754985)) (node (lf 3457357) (lf 8560081971703559094304) (lf 3457357) (lf 3457357))) (node (node (lf 10920940892388331929636) (lf 864776897476165660) (lf 10920940892388331929636) (lf 10920940892388331929636)) (node (lf 1062970472097464516) (lf 1035927978309894198) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 679987) (lf 138004682702958) (lf 679987) (lf 679987)) (node (lf 3539325) (lf 8560181059691454447664) (lf 3539325) (lf 3539325)))) (node (node (node (lf 9740205138888510980100) (lf 119853881704455) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 11437512784544503578646) (lf 981901273039798312) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 66526963769417) (lf 981894678385999944) (lf 66526963769417) (lf 66526963769417)) (node (lf 3482023) (lf 8560181037701221892104) (lf 3482023) (lf 3482023))) (node (node (lf 10182981046450943836164) (lf 105565330604086) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 141300197695649) (lf 954857686116761644) (lf 141300197695649) (lf 141300197695649)) (node (lf 1153045214564909216) (lf 1130491476527284232) (lf 1153045214564909216) (lf 1153045214564909216)) (node (lf 3457325) (lf 8560009907512451268628) (lf 3457325) (lf 3457325))) (node (node (lf 15033958561) (lf 900805692213231644) (lf 15033958561) (lf 15033958561)) (node (lf 57729259970569) (lf 1117015860944044084) (lf 57729259970569) (lf 57729259970569)) (node (lf 61030076801099) (lf 1130494776672829472) (lf 61030076801099) (lf 61030076801099)) (node (lf 3391835) (lf 7969759141945038684196) (lf 3391835) (lf 3391835))) (node (node (lf 26941055082509) (lf 954848890023739420) (lf 26941055082509) (lf 26941055082509)) (node (lf 5302231113) (lf 1035937872303685690) (lf 5302231113) (lf 5302231113)) (node (lf 2023543) (lf 1130522267282505802) (lf 2023543) (lf 2023543)) (node (lf 14227767307) (lf 1044946176573243466) (lf 14227767307) (lf 14227767307)))) (node (node (node (lf 42333143932933) (lf 109961632350236) (lf 42333143932933) (lf 42333143932933)) (node (lf 9076626847213796245654) (lf 136347495776296) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 52232909905947) (lf 8486511192379956658252) (lf 52232909905947) (lf 52232909905947)) (node (lf 3162383) (lf 8559955859918876213260) (lf 3162383) (lf 3162383))) (node (node (lf 12215050386) (lf 16643981370) (lf 12215050386) (lf 12215050386)) (node (lf 13624729795) (lf 864791188308672564) (lf 13624729795) (lf 13624729795)) (node (lf 15637979301) (lf 1130488178260787212) (lf 15637979301) (lf 15637979301)) (node (lf 3391803) (lf 8781442893991406600212) (lf 3391803) (lf 3391803))) (node (node (lf 15235080355) (lf 918820090991247388) (lf 15235080355) (lf 15235080355)) (node (lf 8560262138234951729288) (lf 7379562420672666271798) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 1941677) (lf 1130534359360454692) (lf 1941677) (lf 1941677)) (node (lf 3457383) (lf 7305703377987562766374) (lf 3457383) (lf 3457383))) (node (node (lf 6936768500368374268044) (lf 819749693805658152) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 14295916739) (lf 1008926169741606970) (lf 14295916739) (lf 14295916739)) (node (lf 1693419988264583256) (lf 6051198663690790535176) (lf 1693419988264583256) (lf 1693419988264583256)) (lf 1008892084880637963))))) (node (node (node (node (node (lf 155653) (lf 3489988619) (lf 155653) (lf 155653)) (node (lf 8707709976289488437388) (lf 981879282806915112) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 14698569923) (lf 123152416636986) (lf 14698569923) (lf 14698569923)) (node (lf 141303956054201) (lf 7305577260705321746440) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 95118293049477) (lf 126454307012636) (lf 95118293049477) (lf 95118293049477)) (node (lf 136352328261814) (lf 900814488306352172) (lf 136352328261814) (lf 136352328261814)) (node (lf 12765696389844702937114) (lf 1035940072937799756) (lf 12765696389844702937114) (lf 12765696389844702937114)) (node (lf 3326223) (lf 7231817308207136849932) (lf 3326223) (lf 3326223))) (node (node (lf 10404368996933625331722) (lf 119859653066816) (lf 10404368996933625331722) (lf 10404368996933625331722)) (node (lf 8338874188302428700867) (lf 1008906378532012084) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 129757540286628) (lf 1130500272888872972) (lf 129757540286628) (lf 129757540286628)) (node (lf 3277119) (lf 999900282278887444) (lf 3277119) (lf 3277119))) (node (node (lf 29139809902627) (lf 85770363109404) (lf 29139809902627) (lf 29139809902627)) (node (lf 58829979639883) (lf 8486367065097252634678) (lf 58829979639883) (lf 58829979639883)) (node (lf 7449960527) (lf 1130511269750145062) (lf 7449960527) (lf 7449960527)) (node (lf 3506539) (lf 891813892429758502) (lf 3506539) (lf 3506539)))) (node (node (node (lf 1597603) (lf 136347495333899) (lf 1597603) (lf 1597603)) (node (lf 4362477609) (lf 918834384642424872) (lf 4362477609) (lf 4362477609)) (node (lf 972894631594852500) (lf 8265096213702441074752) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 2056413) (lf 7010510420318724866056) (lf 2056413) (lf 2056413))) (node (node (lf 139277) (lf 16643981352) (lf 139277) (lf 139277)) (node (lf 35738356244535) (lf 900814488306401324) (lf 35738356244535) (lf 35738356244535)) (node (lf 14832804045) (lf 8486511200076538052698) (lf 14832804045) (lf 14832804045)) (node (lf 3293467) (lf 7969786150348663422988) (lf 3293467) (lf 3293467))) (node (node (lf 1279038238836817932) (lf 126457528238156) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 14295867589) (lf 954868679756480564) (lf 14295867589) (lf 14295867589)) (node (lf 131407143297191) (lf 1130514567077117972) (lf 131407143297191) (lf 131407143297191)) (node (lf 3211591) (lf 7231844337501482516506) (lf 3211591) (lf 3211591))) (node (node (lf 126456052375714) (lf 1008892084880883740) (lf 126456052375714) (lf 126456052375714)) (node (lf 42336231399437) (lf 954863183674900534) (lf 42336231399437) (lf 42336231399437)) (node (lf 958563) (lf 1130511270421233712) (lf 958563) (lf 958563)) (node (lf 3473785) (lf 972878685991010346) (lf 3473785) (lf 3473785)))) (node (node (node (lf 11074117765) (lf 981890277923356683) (lf 11074117765) (lf 11074117765)) (node (lf 1387172460461703188) (lf 981890277923356712) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 16577716375) (lf 7822338331533634011208) (lf 16577716375) (lf 16577716375)) (node (lf 17249018049) (lf 909828288926007304) (lf 17249018049) (lf 17249018049))) (node (node (lf 12013723795) (lf 12885426228) (lf 12013723795) (lf 12013723795)) (node (lf 106115691421857) (lf 900814490588217388) (lf 106115691421857) (lf 106115691421857)) (node (lf 6510338081) (lf 137999045009434) (lf 6510338081) (lf 6510338081)) (node (lf 3211559) (lf 7010456383720266088468) (lf 3211559) (lf 3211559))) (node (node (lf 53328528777233) (lf 15033253984) (lf 53328528777233) (lf 53328528777233)) (node (lf 48933166964805) (lf 112158642372660) (lf 48933166964805) (lf 48933166964805)) (node (lf 66527500509225) (lf 1130494776270176282) (lf 66527500509225) (lf 66527500509225)) (node (lf 3342673) (lf 972878685319921696) (lf 3342673) (lf 3342673))) (node (node (lf 10994520700901422022666) (lf 8265042150715703230492) (lf 10994520700901422022666) (lf 10994520700901422022666)) (node (lf 1062970472097415308) (lf 954868679756480570) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 2023603) (lf 1130525565012131902) (lf 2023603) (lf 2023603)) (node (lf 3506559) (lf 972881985465417790) (lf 3506559) (lf 3506559)))) (node (node (node (lf 13422895236) (lf 123152416636939) (lf 13422895236) (lf 13422895236)) (node (lf 101717107957911) (lf 116556688949288) (lf 101717107957911) (lf 101717107957911)) (node (lf 14564368585) (lf 1035937873914544200) (lf 14564368585) (lf 14564368585)) (node (lf 3211529) (lf 5682263784414951669772) (lf 3211529) (lf 3211529))) (node (node (lf 116558702747794) (lf 123157516910646) (lf 116558702747794) (lf 116558702747794)) (node (lf 9445602263833815416992) (lf 981879283881033772) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 6913024035) (lf 138001058430984) (lf 6913024035) (lf 6913024035)) (node (lf 3391797) (lf 828752501322055700) (lf 3391797) (lf 3391797))) (node (node (lf 6644080675) (lf 85769020833820) (lf 6644080675) (lf 6644080675)) (node (lf 128106595147973) (lf 136347898544180) (lf 128106595147973) (lf 128106595147973)) (node (lf 109412288176133265261412394) (lf 1130514567882424352) (lf 109412288176133265261412394) (lf 109412288176133265261412394)) (node (lf 3162463) (lf 8781442902787499622436) (lf 3162463) (lf 3162463))) (node (node (lf 97318390292645) (lf 9150566931048665137180) (lf 97318390292645) (lf 97318390292645)) (node (lf 794701) (lf 1008918473160097850) (lf 794701) (lf 794701)) (node (lf 8523800631) (lf 1130534363252768862) (lf 8523800631) (lf 8523800631)) (node (lf 16643981319) (lf 8191327250706466537534) (lf 16643981319) (lf 16643981319))))) (node (node (node (node (lf 155659) (lf 94561490010123) (lf 155659) (lf 155659)) (node (lf 1958065) (lf 94566456066088) (lf 1958065) (lf 1958065)) (node (lf 48933972254741) (lf 126452293746746) (lf 48933972254741) (lf 48933972254741)) (node (lf 1153058410315055288) (lf 6493974564656153624584) (lf 1153058410315055288) (lf 1153058410315055288))) (node (node (lf 94568470126724) (lf 11543085096) (lf 94568470126724) (lf 94568470126724)) (node (lf 16644571321) (lf 94565113954348) (lf 16644571321) (lf 16644571321)) (node (lf 121510733373595) (lf 8486484175180238897236) (lf 121510733373595) (lf 121510733373595)) (node (lf 3277077) (lf 828750301761896460) (lf 3277077) (lf 3277077))) (node (node (lf 10470252690) (lf 136352327729216) (lf 10470252690) (lf 10470252690)) (node (lf 97926090784102505085681668) (lf 105557411708980) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 61029942616103) (lf 1130525561656688652) (lf 61029942616103) (lf 61029942616103)) (node (lf 3408193) (lf 7453367392674450538516) (lf 3408193) (lf 3408193))) (node (node (lf 10773096719422698307588) (lf 7527091322972686172188) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 99740291233317385855918090) (lf 7527172402059630149686) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 69826438324303) (lf 1130534359494672422) (lf 69826438324303) (lf 69826438324303)) (node (lf 3408241) (lf 1044936279760633894) (lf 3408241) (lf 3408241)))) (node (node (node (lf 1409359877) (lf 100064014286859) (lf 1409359877) (lf 1409359877)) (node (lf 12953460909) (lf 100062672109608) (lf 12953460909) (lf 12953460909)) (node (lf 14564352151) (lf 954868682575216704) (lf 14564352151) (lf 14564352151)) (node (lf 2105533) (lf 8560036922513145774088) (lf 2105533) (lf 2105533))) (node (node (lf 3288604689) (lf 105564659515436) (lf 3288604689) (lf 3288604689)) (node (lf 1432179870104240182) (lf 1116987273641410604) (lf 1432179870104240182) (lf 1432179870104240182)) (node (lf 69825498701915) (lf 1035947769519194202) (lf 69825498701915) (lf 69825498701915)) (node (lf 3440925) (lf 882806691430170636) (lf 3440925) (lf 3440925))) (node (node (lf 86322065875085) (lf 119860995244116) (lf 86322065875085) (lf 86322065875085)) (node (lf 7822338331541218279556) (lf 105560230330420) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 9076843046387410583718) (lf 1130493676490096662) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3342663) (lf 972878684917268506) (lf 3342663) (lf 3342663))) (node (node (lf 26940786663433) (lf 85770363158556) (lf 26940786663433) (lf 26940786663433)) (node (lf 12249124496039062568972) (lf 981884781439172662) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 974947) (lf 1044931878425788464) (lf 974947) (lf 974947)) (node (lf 3219847) (lf 882806693846089776) (lf 3219847) (lf 3219847)))) (node (node (node (lf 13221798021) (lf 1008918473160097803) (lf 13221798021) (lf 13221798021)) (node (lf 1499191) (lf 1035937872303685672) (lf 1499191) (lf 1499191)) (node (lf 1108004269683425430) (lf 9150503904843137646664) (lf 1108004269683425430) (lf 1108004269683425430)) (node (lf 3187075) (lf 7305766411889671651336) (lf 3187075) (lf 3187075))) (node (node (lf 7748434236364146507923) (lf 14630469684) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 106115691323553) (lf 8043699245025388494892) (lf 106115691323553) (lf 106115691323553)) (node (lf 123710025179297) (lf 138002266234954) (lf 123710025179297) (lf 123710025179297)) (node (lf 3408169) (lf 6051252713483388846100) (lf 3408169) (lf 3408169))) (node (node (lf 1297089471455658000) (lf 136354877866086) (lf 1297089471455658000) (lf 1297089471455658000)) (node (lf 4899528713) (lf 116555346772020) (lf 4899528713) (lf 4899528713)) (node (lf 16712016073) (lf 1130507970409906202) (lf 16712016073) (lf 16712016073)) (node (lf 3490133) (lf 6494001601647080685604) (lf 3490133) (lf 3490133))) (node (node (lf 11611234467) (lf 8486421093999130017820) (lf 11611234467) (lf 11611234467)) (node (lf 909391) (lf 105560230330426) (lf 909391) (lf 909391)) (node (lf 1859795) (lf 1130514570298343492) (lf 1859795) (lf 1859795)) (node (lf 327691) (lf 909834889216999492) (lf 327691) (lf 327691)))) (node (node (node (lf 106507) (lf 136347898544139) (lf 106507) (lf 106507)) (node (lf 101717107859607) (lf 119855223881768) (lf 101717107859607) (lf 101717107859607)) (node (lf 16711885001) (lf 9150539935839179931724) (lf 16711885001) (lf 16711885001)) (node (lf 3326217) (lf 6493920523659648335884) (lf 3326217) (lf 3326217))) (node (node (lf 1237015) (lf 13422362682) (lf 1237015) (lf 1237015)) (node (lf 6644342851) (lf 1008900882987483180) (lf 6644342851) (lf 6644342851)) (node (lf 15504007363) (lf 1130514566271811592) (lf 15504007363) (lf 15504007363)) (node (lf 3522869) (lf 7305658332095684329492) (lf 3522869) (lf 3522869))) (node (node (lf 3422904355) (lf 774704901707366428) (lf 3422904355) (lf 3422904355)) (node (lf 128106595147913) (lf 954863182198292534) (lf 128106595147913) (lf 128106595147913)) (node (lf 893035) (lf 1130494776941264932) (lf 893035) (lf 893035)) (node (lf 3342687) (lf 1044936279626416164) (lf 3342687) (lf 3342687))) (node (node (lf 103915460059277) (lf 9150593952646429409308) (lf 103915460059277) (lf 103915460059277)) (node (lf 12396644405983100600336) (lf 112158642372666) (lf 12396644405983100600336) (lf 12396644405983100600336)) (node (lf 16712130743) (lf 5903588682303826657288) (lf 16712130743) (lf 16712130743)) (node (lf 85765799510027) (lf 8781695125257353756746) (lf 85765799510027) (lf 85765799510027))))) (node (node (node (node (lf 548883) (lf 864785690750451723) (lf 548883) (lf 548883)) (node (lf 1564839) (lf 112155286732840) (lf 1564839) (lf 1564839)) (node (lf 12544308436063486509076) (lf 8265042170506912530496) (lf 12544308436063486509076) (lf 12544308436063486509076)) (node (lf 1007723) (lf 6493992579054663139336) (lf 1007723) (lf 1007723))) (node (node (lf 918828892453707908) (lf 12885426216) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 11585104751532957909018) (lf 7084369473998944649260) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 9224362949183415074970) (lf 8486511196778003169364) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3227927) (lf 828752500785184780) (lf 3227927) (lf 3227927))) (node (node (lf 14631002258) (lf 123158724870216) (lf 14631002258) (lf 14631002258)) (node (lf 13490495683) (lf 119852807700532) (lf 13490495683) (lf 13490495683)) (node (lf 108203214782563847118798886) (lf 1130491477332590612) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3522881) (lf 8781695095570539806740) (lf 3522881) (lf 3522881))) (node (node (lf 56628540153895) (lf 8486322014807327686684) (lf 56628540153895) (lf 56628540153895)) (node (lf 119860459299010) (lf 7822338321638029361206) (lf 119860459299010) (lf 119860459299010)) (node (lf 909417) (lf 1130512369530224682) (lf 909417) (lf 909417)) (node (lf 3359091) (lf 7969876236634862157862) (lf 3359091) (lf 3359091)))) (node (node (node (lf 2483134469) (lf 116553870163979) (lf 2483134469) (lf 2483134469)) (node (lf 3959857203) (lf 116553870164008) (lf 3959857203) (lf 3959857203)) (node (lf 16577667271) (lf 981890280339488832) (lf 16577667271) (lf 16577667271)) (node (lf 1153058959399813308) (lf 7010555456314998652936) (lf 1153058959399813308) (lf 1153058959399813308))) (node (node (lf 1543675923) (lf 119858310889516) (lf 1543675923) (lf 1543675923)) (node (lf 12886466742) (lf 864785693569187884) (lf 12886466742) (lf 12886466742)) (node (lf 12913288357932669026382) (lf 1035951068054077536) (lf 12913288357932669026382) (lf 12913288357932669026382)) (node (lf 3178785) (lf 1044936278015803404) (lf 3178785) (lf 3178785))) (node (node (lf 6936696433977169445004) (lf 136353669906516) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 12027736546106405347334) (lf 1008916274136809524) (lf 12027736546106405347334) (lf 12027736546106405347334)) (node (lf 7047274569) (lf 138001058545686) (lf 7047274569) (lf 7047274569)) (node (lf 3342667) (lf 8560036935707285307424) (lf 3342667) (lf 3342667))) (node (node (lf 57727649128485) (lf 8043645193033766928412) (lf 57727649128485) (lf 57727649128485)) (node (lf 130305886871693) (lf 1008906379203444790) (lf 130305886871693) (lf 130305886871693)) (node (lf 1007667) (lf 104465953677374) (lf 1007667) (lf 1007667)) (node (lf 3441021) (lf 1044936280431722544) (lf 3441021) (lf 3441021)))) (node (node (node (lf 581639) (lf 116555346771979) (lf 581639) (lf 581639)) (node (lf 65425170161687) (lf 1008918473160097832) (lf 65425170161687) (lf 65425170161687)) (node (lf 53332287332425) (lf 954873080621727816) (lf 53332287332425) (lf 53332287332425)) (node (lf 3318163) (lf 7969876220142187741192) (lf 3318163) (lf 3318163))) (node (node (lf 46731190509573) (lf 16643981364) (lf 46731190509573) (lf 46731190509573)) (node (lf 106115557105825) (lf 9150503889449974857772) (lf 106115557105825) (lf 106115557105825)) (node (lf 1013431976714764448) (lf 1130484879457419272) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 3260715) (lf 7010483405318030360596) (lf 3260715) (lf 3260715))) (node (node (lf 12886220956) (lf 16644030584) (lf 12886220956) (lf 12886220956)) (node (lf 7047028805) (lf 1117012562409111604) (lf 7047028805) (lf 7047028805)) (node (lf 61030211084331) (lf 1130525562596212762) (lf 61030211084331) (lf 61030211084331)) (node (lf 3277145) (lf 8560036937906308562980) (lf 3277145) (lf 3277145))) (node (node (lf 26941055131661) (lf 8043735265026314502172) (lf 26941055131661) (lf 26941055131661)) (node (lf 6375989319) (lf 954873077803057210) (lf 6375989319) (lf 6375989319)) (node (lf 991349) (lf 1130522267014070342) (lf 991349) (lf 991349)) (node (lf 475147) (lf 972886383511928902) (lf 475147) (lf 475147)))) (node (node (node (lf 1155085) (lf 100066027552796) (lf 1155085) (lf 1155085)) (node (lf 7010591510958326464662) (lf 123153758814248) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 136904298930377) (lf 981896876067078220) (lf 136904298930377) (lf 136904298930377)) (node (lf 3260685) (lf 7453151215494289850380) (lf 3260685) (lf 3260685))) (node (node (lf 152835740327942) (lf 15033172026) (lf 152835740327942) (lf 152835740327942)) (node (lf 13624713411) (lf 94566456573996) (lf 13624713411) (lf 13624713411)) (node (lf 15638225061) (lf 1130534357481406472) (lf 15638225061) (lf 15638225061)) (node (lf 3473719) (lf 8560054943508725055508) (lf 3473719) (lf 3473719))) (node (node (lf 12013838499) (lf 819740897712701468) (lf 12013838499) (lf 12013838499)) (node (lf 128107668906121) (lf 100062672142390) (lf 128107668906121) (lf 128107668906121)) (node (lf 892973) (lf 1130507971080994852) (lf 892973) (lf 892973)) (node (lf 3539297) (lf 828755801064947750) (lf 3539297) (lf 3539297))) (node (node (lf 103915728511117) (lf 85770363551772) (lf 103915728511117) (lf 103915728511117)) (node (lf 6107586579) (lf 116555346772026) (lf 6107586579) (lf 6107586579)) (node (lf 2039929) (lf 8559919828922833928200) (lf 2039929) (lf 2039929)) (lf 981870486713761799)))) (node (node (node (node (lf 1335429) (lf 3892740107) (lf 1335429) (lf 1335429)) (node (lf 1450033) (lf 126450682724392) (lf 1450033) (lf 1450033)) (node (lf 119311307415701) (lf 8265060184905422045248) (lf 119311307415701) (lf 119311307415701)) (node (lf 958573) (lf 8560027915313891016712) (lf 958573) (lf 958573))) (node (node (lf 1216014781417340934) (lf 14630469672) (lf 1216014781417340934) (lf 1216014781417340934)) (node (lf 12953559197) (lf 8043600165833586163756) (lf 12953559197) (lf 12953559197)) (node (lf 14832853149) (lf 1035944469642133588) (lf 14832853149) (lf 14832853149)) (node (lf 3162395) (lf 8560036924712169029644) (lf 3162395) (lf 3162395))) (node (node (lf 15944730714125) (lf 13422805064) (lf 15944730714125) (lf 15944730714125)) (node (lf 117111747322053) (lf 136347495383092) (lf 117111747322053) (lf 117111747322053)) (node (lf 135805324288199) (lf 1130500273425743892) (lf 135805324288199) (lf 135805324288199)) (node (lf 3227973) (lf 6051252716781923729434) (lf 3227973) (lf 3227973))) (node (node (lf 10847144912192639614982) (lf 864776894657544220) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 14631395522) (lf 9150503894947532996662) (lf 14631395522) (lf 14631395522)) (node (lf 892977) (lf 1130531061228175402) (lf 892977) (lf 892977)) (node (lf 3375481) (lf 8781695105466144456742) (lf 3375481) (lf 3375481)))) (node (node (node (lf 10000343173) (lf 136347495383051) (lf 10000343173) (lf 10000343173)) (node (lf 12282388627) (lf 7114014760) (lf 12282388627) (lf 12282388627)) (node (lf 14967005335) (lf 1035933475868033088) (lf 14967005335) (lf 14967005335)) (node (lf 14093884496544902529086) (lf 8781442887394336833544) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 10403094675) (lf 136350985551916) (lf 10403094675) (lf 10403094675)) (node (lf 175926223028256) (lf 7822320301741961707564) (lf 175926223028256) (lf 175926223028256)) (node (lf 15034212570) (lf 1117019159881777254) (lf 15034212570) (lf 15034212570)) (node (lf 3326241) (lf 6051225691885624573972) (lf 3326241) (lf 3326241))) (node (node (lf 8117414155484147122316) (lf 14630600794) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 15503777987) (lf 981896874993221684) (lf 15503777987) (lf 15503777987)) (node (lf 57731273269289) (lf 1130525562327777302) (lf 57731273269289) (lf 57731273269289)) (node (lf 3490125) (lf 855785095008075808) (lf 3490125) (lf 3490125))) (node (node (lf 10920940892388331913224) (lf 9150449837458353291292) (lf 10920940892388331913224) (lf 10920940892388331913224)) (node (lf 990904631520952460) (lf 100064014712886) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 111830139851395718072385586) (lf 1130511271360757822) (lf 111830139851395718072385586) (lf 111830139851395718072385586)) (node (lf 3359103) (lf 8781560002974881234992) (lf 3359103) (lf 3359103)))) (node (node (node (lf 79791760605864921497911300) (lf 119853881704459) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 11437512780695877238806) (lf 1008922871206674472) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 1549291054346960968) (lf 1008916274808094792) (lf 1549291054346960968) (lf 1549291054346960968)) (node (lf 3514795) (lf 8560262102494514708488) (lf 3514795) (lf 3514795))) (node (node (lf 117108525670547) (lf 109963377180726) (lf 117108525670547) (lf 117108525670547)) (node (lf 141300197630113) (lf 9150539918246993887276) (lf 141300197630113) (lf 141300197630113)) (node (lf 1153045214430691488) (lf 1130493675550572552) (lf 1153045214430691488) (lf 1153045214430691488)) (node (lf 3522861) (lf 8781370836397368541204) (lf 3522861) (lf 3522861))) (node (node (lf 123158188531868) (lf 918820090991149084) (lf 123158188531868) (lf 123158188531868)) (node (lf 7047159881) (lf 123153758814260) (lf 7047159881) (lf 7047159881)) (node (lf 61030076801067) (lf 1130496975696117792) (lf 61030076801067) (lf 61030076801067)) (node (lf 3440987) (lf 828759099465662500) (lf 3440987) (lf 3440987))) (node (node (lf 11068262641749675245580) (lf 9150539909450900865052) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 647241) (lf 1117002666804314170) (lf 647241) (lf 647241)) (node (lf 8523817079) (lf 1130525565817438282) (lf 8523817079) (lf 8523817079)) (node (lf 14630469643) (lf 1044953873154637912) (lf 14630469643) (lf 14630469643)))) (node (node (node (lf 42334217805837) (lf 112160655638556) (lf 42334217805837) (lf 42334217805837)) (node (lf 9076653869361651826838) (lf 8456585256) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 52232909840411) (lf 1008918473831350348) (lf 52232909840411) (lf 52232909840411)) (node (lf 3211535) (lf 8781316788803793485836) (lf 3211535) (lf 3211535))) (node (node (lf 1269787) (lf 1032250) (lf 1269787) (lf 1269787)) (node (lf 14161600707) (lf 900819985864507444) (lf 14161600707) (lf 14161600707)) (node (lf 15906414757) (lf 1130491476795719692) (lf 15906414757) (lf 15906414757)) (node (lf 3440955) (lf 855785094202769428) (lf 3440955) (lf 3440955))) (node (node (lf 12013887651) (lf 954848888547082268) (lf 12013887651) (lf 12013887651)) (node (lf 1044953874296258696) (lf 7527136373262611120182) (lf 1044953874296258696) (lf 1044953874296258696)) (node (lf 15906480301) (lf 1130496976098770982) (lf 15906480301) (lf 15906480301)) (node (lf 3359083) (lf 7969786164642314584102) (lf 3359083) (lf 3359083))) (node (node (lf 8707709976289488486564) (lf 94561892663336) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 14295916691) (lf 119853881704506) (lf 14295916691) (lf 14295916691)) (node (lf 1693419988130267224) (lf 6124985639985762959368) (lf 1693419988130267224) (lf 1693419988130267224)) (lf 1035913683047514119))))) (node (node (node (node (node (lf 286725) (lf 105557411561483) (lf 286725) (lf 286725)) (node (lf 1450155) (lf 1008900880973791272) (lf 1450155) (lf 1450155)) (node (lf 14698569875) (lf 1117015860944044090) (lf 14698569875) (lf 14698569875)) (node (lf 136904835801273) (lf 8559955857719852957704) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 112710479093893) (lf 10469851164) (lf 112710479093893) (lf 112710479093893)) (node (lf 136352328261814) (lf 918828887084269612) (lf 136352328261814) (lf 136352328261814)) (node (lf 12765696388194831515674) (lf 1117004865827848268) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 3178773) (lf 7969687071156861091852) (lf 3178773) (lf 3178773))) (node (node (lf 10404369013426366930954) (lf 123158187999296) (lf 10404369013426366930954) (lf 10404369013426366930954)) (node (lf 1613893) (lf 1035927976698888244) (lf 1613893) (lf 1613893)) (node (lf 129757942939812) (lf 1130512367516958732) (lf 129757942939812) (lf 129757942939812)) (node (lf 3309887) (lf 1044936278552674324) (lf 3309887) (lf 3309887))) (node (node (lf 29140078370853) (lf 819740897981153308) (lf 29140078370853) (lf 29140078370853)) (node (lf 58829979607107) (lf 864791191127326774) (lf 58829979607107) (lf 58829979607107)) (node (lf 8523735143) (lf 1130512369261789222) (lf 8523735143) (lf 8523735143)) (node (lf 3539307) (lf 909828290939273254) (lf 3539307) (lf 3539307)))) (node (node (node (lf 106663500726404) (lf 8456142855) (lf 106663500726404) (lf 106663500726404)) (node (lf 3288670225) (lf 954863182198259752) (lf 3288670225) (lf 3288670225)) (node (lf 990909030104334484) (lf 8486457142587358347328) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 2056381) (lf 7231871349203642138632) (lf 2056381) (lf 2056381))) (node (node (lf 2214731785) (lf 1032232) (lf 2214731785) (lf 2214731785)) (node (lf 69823350956091) (lf 918828887084318764) (lf 69823350956091) (lf 69823350956091)) (node (lf 14832803997) (lf 1008926170412744794) (lf 14832803997) (lf 14832803997)) (node (lf 3326235) (lf 8560081960708442816524) (lf 3326235) (lf 3326235))) (node (node (lf 1279039888305586188) (lf 13691076684) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 117111747289221) (lf 981890277923356724) (lf 117111747289221) (lf 117111747289221)) (node (lf 135805189808295) (lf 1130534358286712852) (lf 135805189808295) (lf 135805189808295)) (node (lf 3227975) (lf 7969714100451206758426) (lf 3227975) (lf 3227975))) (node (node (lf 26940786663461) (lf 1035913683047759900) (lf 26940786663461) (lf 26940786663461)) (node (lf 59928551710733) (lf 954863185017077814) (lf 59928551710733) (lf 59928551710733)) (node (lf 958547) (lf 1130512369932877872) (lf 958547) (lf 958547)) (node (lf 3506553) (lf 1044936280029069354) (lf 3506553) (lf 3506553)))) (node (node (node (lf 13221601413) (lf 1008911876090232839) (lf 13221601413) (lf 13221601413)) (node (lf 11363716796102272647188) (lf 1116998268757737512) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 1108007568621060294) (lf 8043699260418551283784) (lf 1108007568621060294) (lf 1108007568621060294)) (node (lf 17248821441) (lf 972878683709308936) (lf 17248821441) (lf 17248821441))) (node (node (lf 14161207443) (lf 13422362676) (lf 14161207443) (lf 14161207443)) (node (lf 106115691389105) (lf 9150485875051465343020) (lf 106115691389105) (lf 106115691389105)) (node (lf 6510288929) (lf 137999716098084) (lf 6510288929) (lf 6510288929)) (node (lf 3227943) (lf 7231817312605183361044) (lf 3227943) (lf 3227943))) (node (node (lf 53330676293661) (lf 136354475212896) (lf 53330676293661) (lf 53330676293661)) (node (lf 40136939708425) (lf 981901273039798324) (lf 40136939708425) (lf 40136939708425)) (node (lf 16712016103) (lf 1130496975293464602) (lf 16712016103) (lf 16712016103)) (node (lf 3375445) (lf 7969849211738563002400) (lf 3375445) (lf 3375445))) (node (node (lf 10994736873683535806474) (lf 8486403079600620503068) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 647243) (lf 981890277923356730) (lf 647243) (lf 647243)) (node (lf 2056419) (lf 1130531062570352702) (lf 2056419) (lf 2056419)) (node (lf 3539327) (lf 1044939579503476798) (lf 3539327) (lf 3539327)))) (node (node (node (lf 13422895236) (lf 123153758814219) (lf 13422895236) (lf 13422895236)) (node (lf 105015777091751) (lf 1008926169741606952) (lf 105015777091751) (lf 105015777091751)) (node (lf 16711885013) (lf 109959619362888) (lf 16711885013) (lf 16711885013)) (node (lf 3227913) (lf 6051198665889813790732) (lf 3227913) (lf 3227913))) (node (node (lf 116558232961156) (lf 12214681654) (lf 116558232961156) (lf 116558232961156)) (node (lf 1597507) (lf 9150566939844758159404) (lf 1597507) (lf 1597507)) (node (lf 1892579) (lf 1130507969201946632) (lf 1892579) (lf 1892579)) (node (lf 3424565) (lf 8560027921910960783380) (lf 3424565) (lf 3424565))) (node (node (lf 2886000675) (lf 1116978477548240924) (lf 2886000675) (lf 2886000675)) (node (lf 110514274869385) (lf 864791188308705334) (lf 110514274869385) (lf 110514274869385)) (node (lf 109412288167125515646877738) (lf 1130525562998865952) (lf 109412288167125515646877738) (lf 109412288167125515646877738)) (node (lf 3277151) (lf 855785095276511268) (lf 3277151) (lf 3277151))) (node (node (lf 97318390292621) (lf 981870489130188828) (lf 97318390292621) (lf 97318390292621)) (node (lf 794697) (lf 1035940071326974010) (lf 794697) (lf 794697)) (node (lf 7986798647) (lf 1130534363923857512) (lf 7986798647) (lf 7986798647)) (node (lf 16643981323) (lf 7969885260326791331908) (lf 16643981323) (lf 16643981323))))) (node (node (node (node (lf 286731) (lf 94561892663303) (lf 286731) (lf 286731)) (node (lf 1400999) (lf 100059182432296) (lf 1400999) (lf 1400999)) (node (lf 12544308436063486623812) (lf 8456585274) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 1121531562716496056) (lf 828750301493461000) (lf 1121531562716496056) (lf 1121531562716496056))) (node (node (lf 112160656171140) (lf 426024) (lf 112160656171140) (lf 112160656171140)) (node (lf 34638576115739) (lf 1116987273641361452) (lf 34638576115739) (lf 34638576115739)) (node (lf 122610245001371) (lf 981901274113589332) (lf 122610245001371) (lf 122610245001371)) (node (lf 3326229) (lf 7010483400919983849484) (lf 3326229) (lf 3326229))) (node (node (lf 119857237680274) (lf 12885934144) (lf 119857237680274) (lf 119857237680274)) (node (lf 11953832472922519257092) (lf 109955995090996) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 57731273252903) (lf 1130534357749841932) (lf 57731273252903) (lf 57731273252903)) (node (lf 3440961) (lf 8560181044298291658772) (lf 3440961) (lf 3440961))) (node (node (lf 11611185315) (lf 7822239228152575868956) (lf 11611185315) (lf 11611185315)) (node (lf 99740291233317385788735498) (lf 8265042165009354391606) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 1958118) (lf 1130500274902138922) (lf 1958118) (lf 1958118)) (node (lf 3441009) (lf 1071957877524906022) (lf 3441009) (lf 3441009)))) (node (node (node (lf 2483101701) (lf 105557411708939) (lf 2483101701) (lf 2483101701)) (node (lf 12886352044) (lf 1116992771199516712) (lf 12886352044) (lf 12886352044)) (node (lf 14967054535) (lf 8265123235300205346880) (lf 14967054535) (lf 14967054535)) (node (lf 1941725) (lf 8781397851398063046664) (lf 1941725) (lf 1941725))) (node (node (lf 270353) (lf 109962706092076) (lf 270353) (lf 270353)) (node (lf 1432213955031851066) (lf 94566456180780) (lf 1432213955031851066) (lf 1432213955031851066)) (node (lf 69825498701903) (lf 1117012562409242714) (lf 69825498701903) (lf 69825498701903)) (node (lf 3473693) (lf 891813890684928012) (lf 3473693) (lf 3473693))) (node (node (lf 103914386186381) (lf 123159530176596) (lf 103914386186381) (lf 103914386186381)) (node (lf 1630279) (lf 1116998268757737524) (lf 1630279) (lf 1630279)) (node (lf 9076870067985174806694) (lf 1130494776001740822) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3162443) (lf 1044936278955327514) (lf 3162443) (lf 3162443))) (node (node (lf 57727649128487) (lf 7379562406379015110684) (lf 57727649128487) (lf 57727649128487)) (node (lf 121509793849541) (lf 9150566945342316298294) (lf 121509793849541) (lf 121509793849541)) (node (lf 974931) (lf 1130531061630828592) (lf 974931) (lf 974931)) (node (lf 3375485) (lf 891813893100847152) (lf 3375485) (lf 3375485)))) (node (node (node (lf 73735) (lf 112157300195339) (lf 73735) (lf 73735)) (node (lf 34638307680295) (lf 109958276907048) (lf 34638307680295) (lf 34638307680295)) (node (lf 1108007568620961942) (lf 918844283602698312) (lf 1108007568620961942) (lf 1108007568620961942)) (node (lf 3195139) (lf 7969849198544423469064) (lf 3195139) (lf 3195139))) (node (node (lf 1220629) (lf 15033172020) (lf 1220629) (lf 1220629)) (node (lf 141300197744801) (lf 8265060173910305767468) (lf 141300197744801) (lf 141300197744801)) (node (lf 141302345490593) (lf 138003608412254) (lf 141302345490593) (lf 141302345490593)) (node (lf 3457321) (lf 6125039689778361270292) (lf 3457321) (lf 3457321))) (node (node (lf 10625756967207516209168) (lf 15436071014) (lf 10625756967207516209168) (lf 10625756967207516209168)) (node (lf 48933166964745) (lf 1117009263874179124) (lf 48933166964745) (lf 48933166964745)) (node (lf 136355080093896) (lf 1130511268944838682) (lf 136355080093896) (lf 136355080093896)) (node (lf 3539285) (lf 828753601907441700) (lf 3539285) (lf 3539285))) (node (node (lf 11544125602) (lf 918820093004709916) (lf 11544125602) (lf 11544125602)) (node (lf 5302214727) (lf 1116998268757737530) (lf 5302214727) (lf 5302214727)) (node (lf 1859763) (lf 1130525565414785092) (lf 1859763) (lf 1859763)) (node (lf 11543085067) (lf 972885284000301124) (lf 11543085067) (lf 11543085067)))) (node (node (node (lf 221195) (lf 10469310492) (lf 221195) (lf 221195)) (node (lf 105015642841255) (lf 1035951066443415592) (lf 105015642841255) (lf 105015642841255)) (node (lf 123709622493385) (lf 954875279644983372) (lf 123709622493385) (lf 123709622493385)) (node (lf 3178765) (lf 7010429357724455305228) (lf 3178765) (lf 3178765))) (node (node (lf 1252030384766599174) (lf 13690830906) (lf 1252030384766599174) (lf 1252030384766599174)) (node (lf 5033746499) (lf 1035922479409578028) (lf 5033746499) (lf 5033746499)) (node (lf 15504007331) (lf 1130522262853320712) (lf 15504007331) (lf 15504007331)) (node (lf 3359031) (lf 7969741118750436147220) (lf 3359031) (lf 3359031))) (node (node (lf 6644129827) (lf 7527046286976412385308) (lf 6644129827) (lf 6644129827)) (node (lf 128107668906181) (lf 981884780365168694) (lf 128107668906181) (lf 128107668906181)) (node (lf 7315742797) (lf 1130496975964553252) (lf 7315742797) (lf 7315742797)) (node (lf 3408225) (lf 1071957877390688292) (lf 3408225) (lf 3408225))) (node (node (lf 130303739125901) (lf 1008892086894460956) (lf 130303739125901) (lf 130303739125901)) (node (lf 1728595) (lf 981901273039798330) (lf 1728595) (lf 1728595)) (node (lf 2023655) (lf 6124949611188743929864) (lf 2023655) (lf 2023655)) (node (lf 864776894657298439) (lf 8781695132953935151192) (lf 864776894657298439) (lf 864776894657298439))))) (node (node (node (node (lf 548899) (lf 94565113888775) (lf 548899) (lf 548899)) (node (lf 1958055) (lf 116553870114856) (lf 1958055) (lf 1958055)) (node (lf 119311307530389) (lf 9150485886046581620800) (lf 119311307530389) (lf 119311307530389)) (node (lf 1007707) (lf 828752500516749320) (lf 1007707) (lf 1007707))) (node (node (lf 139275) (lf 13422362664) (lf 139275) (lf 139275)) (node (lf 11585104751532957843482) (lf 7379517379178834346028) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 15101305051) (lf 1008922871877861460) (lf 15101305051) (lf 15101305051)) (node (lf 3277079) (lf 7969732107153134878732) (lf 3277079) (lf 3277079))) (node (node (lf 1286173) (lf 126457259802696) (lf 1286173) (lf 1286173)) (node (lf 117111747289283) (lf 123151745237044) (lf 117111747289283) (lf 117111747289283)) (node (lf 108203214755541699262988326) (lf 1130494775867523092) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (node (lf 3547567) (lf 828753600967917590) (lf 3547567) (lf 3547567))) (node (node (lf 10846928731713944436742) (lf 819740901202378780) (lf 10846928731713944436742) (lf 10846928731713944436742)) (node (lf 13691871426) (lf 8043699250522946633782) (lf 13691871426) (lf 13691871426)) (node (lf 909361) (lf 1130514568553513002) (lf 909361) (lf 909361)) (node (lf 3391859) (lf 7969885243834116915238) (lf 3391859) (lf 3391859)))) (node (node (node (lf 4630618117) (lf 119852807700491) (lf 4630618117) (lf 4630618117)) (node (lf 3959873587) (lf 119852807700520) (lf 3959873587) (lf 3959873587)) (node (lf 14564253847) (lf 9150593972437638709312) (lf 14564253847) (lf 14564253847)) (node (lf 69826975227967) (lf 7305703361494888349704) (lf 69826975227967) (lf 69826975227967))) (node (node (lf 1812111379) (lf 123156845821996) (lf 1812111379) (lf 1812111379)) (node (lf 1581121) (lf 9150449846254446313516) (lf 1581121) (lf 1581121)) (node (lf 1576329145255452750) (lf 123153758896224) (lf 1576329145255452750) (lf 1576329145255452750)) (node (lf 3211553) (lf 8781695091172493295628) (lf 3211553) (lf 3211553))) (node (node (lf 8117288054694580748428) (lf 14228111444) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 12027736546106338197510) (lf 1035937872303685684) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 7047274537) (lf 1130507970141470742) (lf 7047274537) (lf 7047274537)) (node (lf 3375437) (lf 828755800662294560) (lf 3375437) (lf 3375437))) (node (node (lf 57727112224777) (lf 8265006121918684200988) (lf 57727112224777) (lf 57727112224777)) (node (lf 121509793800333) (lf 1008906380545622070) (lf 121509793800333) (lf 121509793800333)) (node (lf 811091) (lf 138001461477438) (lf 811091) (lf 811091)) (node (lf 3473789) (lf 1071957878195994672) (lf 3473789) (lf 3473789)))) (node (node (node (lf 1122313) (lf 1117009263874179083) (lf 1122313) (lf 1122313)) (node (lf 11437260579116744491030) (lf 112157300195368) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 66526963769429) (lf 8265123239698251857992) (lf 66526963769429) (lf 66526963769429)) (node (lf 3350935) (lf 8560172030501967134728) (lf 3350935) (lf 3350935))) (node (node (lf 46732801187861) (lf 1032244) (lf 46732801187861) (lf 46732801187861)) (node (lf 106115288670369) (lf 918828890439909420) (lf 106115288670369) (lf 106115288670369)) (node (lf 9445746397716005191840) (lf 1130485978969063432) (lf 9445746397716005191840) (lf 9445746397716005191840)) (node (lf 3309867) (lf 7231844334202947633172) (lf 3309867) (lf 3309867))) (node (node (lf 15033704604) (lf 819740897712603164) (lf 15033704604) (lf 15033704604)) (node (lf 4899512329) (lf 1035951066443415604) (lf 4899512329) (lf 4899512329)) (node (lf 59930565173291) (lf 1130531060154433562) (lf 59930565173291) (lf 59930565173291)) (node (lf 3342681) (lf 8781397866791225835556) (lf 3342681) (lf 3342681))) (node (node (lf 24741897609229) (lf 8265096193911231774748) (lf 24741897609229) (lf 24741897609229)) (node (lf 7449731143) (lf 981894675969933370) (lf 7449731143) (lf 7449731143)) (node (lf 958549) (lf 1130525565549002822) (lf 958549) (lf 958549)) (node (lf 12885426183) (lf 1044943977549987910) (lf 12885426183) (lf 12885426183)))) (node (node (node (lf 24740152582149) (lf 10469457948) (lf 24740152582149) (lf 24740152582149)) (node (lf 9076653869361651925158) (lf 126450951569448) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1117015867454554312) (lf 9150566957436944203852) (lf 1117015867454554312) (lf 1117015867454554312)) (node (lf 3293453) (lf 7969660049559096819724) (lf 3293453) (lf 3293453))) (node (node (lf 1252030384766599174) (lf 15435874362) (lf 1252030384766599174) (lf 1252030384766599174)) (node (lf 14161584323) (lf 1116987274044571692) (lf 14161584323) (lf 14161584323)) (node (lf 15235326117) (lf 1130484879725854732) (lf 15235326117) (lf 15235326117)) (node (lf 3522871) (lf 7010555462912068419604) (lf 3522871) (lf 3522871))) (node (node (lf 15235063971) (lf 85765799706652) (lf 15235063971) (lf 15235063971)) (node (lf 1044953874296258756) (lf 1116992771199549494) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 7315497005) (lf 1130512369127571492) (lf 7315497005) (lf 7315497005)) (node (lf 3359079) (lf 828759099599880230) (lf 3359079) (lf 3359079))) (node (node (lf 103915460010125) (lf 1116978477951549468) (lf 103915460010125) (lf 103915460010125)) (node (lf 1745107) (lf 1117009263874179130) (lf 1745107) (lf 1745107)) (node (lf 13872496543863466164312) (lf 5682263782215928414216) (lf 13872496543863466164312) (lf 13872496543863466164312)) (lf 981870486713761803)))) (node (node (node (node (lf 1597573) (lf 105557411659787) (lf 1597573) (lf 1597573)) (node (lf 35737416605737) (lf 136347495333928) (lf 35737416605737) (lf 35737416605737)) (node (lf 121510330671253) (lf 918839884214009920) (lf 121510330671253) (lf 121510330671253)) (node (lf 208915397509228) (lf 8781388844198808289288) (lf 208915397509228) (lf 208915397509228))) (node (node (lf 1140957193) (lf 15033172008) (lf 1140957193) (lf 1140957193)) (node (lf 12684992669) (lf 819749697295401004) (lf 12684992669) (lf 12684992669)) (node (lf 15101305045) (lf 1035944470984310868) (lf 15101305045) (lf 15101305045)) (node (lf 3195163) (lf 828755799320117260) (lf 3195163) (lf 3195163))) (node (node (lf 18143888187405) (lf 116561923440716) (lf 18143888187405) (lf 18143888187405)) (node (lf 13758963909) (lf 8456192052) (lf 13758963909) (lf 13758963909)) (node (lf 128108608413863) (lf 101165002874900) (lf 128108608413863) (lf 128108608413863)) (node (lf 3260741) (lf 6125039693076896153626) (lf 3260741) (lf 3260741))) (node (node (lf 12282290339) (lf 918820090991296540) (lf 12282290339) (lf 12282290339)) (node (lf 1679437) (lf 918834387998048310) (lf 1679437) (lf 1679437)) (node (lf 860209) (lf 1130534359763107882) (lf 860209) (lf 860209)) (node (lf 3408249) (lf 828759099868315690) (lf 3408249) (lf 3408249)))) (node (node (node (lf 11074084997) (lf 8456192011) (lf 11074084997) (lf 11074084997)) (node (lf 100067571941522) (lf 136347495383080) (lf 100067571941522) (lf 100067571941522)) (node (lf 14161600663) (lf 1116998268758081600) (lf 14161600663) (lf 14161600663)) (node (lf 14093884496544902398014) (lf 855785093397463048) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 12013707411) (lf 11543756844) (lf 12013707411) (lf 12013707411)) (node (lf 1441187619047604256) (lf 8043681230626878980140) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 1843297) (lf 136347898544234) (lf 1843297) (lf 1843297)) (node (lf 3178789) (lf 6125012668180596998164) (lf 3178789) (lf 3178789))) (node (node (lf 8117414157133615890572) (lf 136354072559706) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 126457260597442) (lf 1008918473160097844) (lf 126457260597442) (lf 126457260597442)) (node (lf 8121032777) (lf 1130534358420930582) (lf 8121032777) (lf 8121032777)) (node (lf 3178833) (lf 882806692772347936) (lf 3178833) (lf 3178833))) (node (node (lf 1400875) (lf 864776898818342940) (lf 1400875) (lf 1400875)) (node (lf 1062962225558880396) (lf 1116992771602710582) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 2056439) (lf 1130512370872401982) (lf 2056439) (lf 2056439)) (node (lf 3383707) (lf 8560262124484747264048) (lf 3383707) (lf 3383707)))) (node (node (node (lf 9740205152082650513412) (lf 1117012562409111563) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 11437512784544503480342) (lf 1035944469373550632) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 1549304248486494280) (lf 9150593976835685220424) (lf 1549304248486494280) (lf 1549304248486494280)) (node (lf 3547567) (lf 8781623031379431981064) (lf 3547567) (lf 3547567))) (node (node (lf 117108525670533) (lf 112162400469046) (lf 117108525670533) (lf 117108525670533)) (node (lf 9445602264933595545776) (lf 954857687458938924) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 1859683) (lf 1130494775062216712) (lf 1859683) (lf 1859683)) (node (lf 3178801) (lf 6125057704176870785044) (lf 3178801) (lf 3178801))) (node (node (lf 1335331) (lf 954848888546983964) (lf 1335331) (lf 1335331)) (node (lf 5973286921) (lf 126452293746740) (lf 5973286921) (lf 5973286921)) (node (lf 61030076604459) (lf 1130500274231050272) (lf 61030076604459) (lf 61030076604459)) (node (lf 3473755) (lf 7305703376888051138596) (lf 3473755) (lf 3473755))) (node (node (lf 11068532859376786292772) (lf 954848891365916700) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 794703) (lf 109959619084346) (lf 794703) (lf 794703)) (node (lf 8121147495) (lf 1130531063375659082) (lf 8121147495) (lf 8121147495)) (node (lf 15033171979) (lf 1071975470918910040) (lf 15033171979) (lf 15033171979)))) (node (node (node (lf 80999653353768227677749252) (lf 116558702215196) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 9076653868811560468630) (lf 136347898544168) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 50033349713947) (lf 9150593979034708475980) (lf 50033349713947) (lf 50033349713947)) (node (lf 3244303) (lf 6051225687487578062860) (lf 3244303) (lf 3244303))) (node (node (lf 50031738724379) (lf 109964048269376) (lf 50031738724379) (lf 50031738724379)) (node (lf 15235342531) (lf 918834384642424884) (lf 15235342531) (lf 15235342531)) (node (lf 129757943185604) (lf 1130493675819008012) (lf 129757943185604) (lf 129757943185604)) (node (lf 3473723) (lf 882806691967041556) (lf 3473723) (lf 3473723))) (node (node (lf 15235113123) (lf 981870486713958428) (lf 15235113123) (lf 15235113123)) (node (lf 1044953874296242312) (lf 7822284278442500816950) (lf 1044953874296242312) (lf 1044953874296242312)) (node (lf 1957999) (lf 1130500274633703462) (lf 1957999) (lf 1957999)) (node (lf 3391851) (lf 8560081975002093977638) (lf 3391851) (lf 3391851))) (node (node (lf 8707655931444491223180) (lf 864785690750451752) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 1794259) (lf 1117012562409111610) (lf 1794259) (lf 1794259)) (node (lf 141303956300009) (lf 6493920521460625080328) (lf 141303956300009) (lf 141303956300009)) (lf 85769020735499))))))
set_option maxRecDepth 524288 in
private def p34151 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1b0c365864d0caa198c39590e0a2171944884c67f0139441e04e867b0cfe193432886630e4e4386870805ca20b1e6c39351038d961dac395510180a601546c350ff82ce066287ecda721f7144487cc2ef066d36861268da1056943de8548d5e9b430b246d050f58c360f4c1eb90f39b5240e46d350f1a072375a877cd512072354a876c059000a03ba875c03d00c543a63cd8694a1cf160c45350e58f3619fa871c09d0cfe194434a80f6a1c3002419950df80de01c46a350dd82e201140c950db82622b8a86cc7ab0d21435e02890b099a302746688662a1ab165c1ee50d38f121a8a868cda103663392865c58714f942ae0e08a410b1628ea578c2c704ce0ad21eec3dd041636c21eecaf107ba189c311821d042207f283dc053013a41f433f82b70ca20ad4363824d032d2bc610a90cb07ba07cc6d890d119ea07ac6cf8d8d00a642ac03881d120f60ad415b8af0a147428c36150d1a196011403150aba1960f740f98db1008a08546c681ad2155433e10a827aa15304ac85a507ba1960f740f98db1035a07ac6cf8167049a42a483d50cd8f561b0a865c3dd2193082c86250c78f5a1a7a862c6270c46084410050c38f561c8a860c3c900aa42fe04e867f0ca242f63938330a177027434f90b98f5a19f21eec3dd1b7542de35a814ca16b186c08850b38c4e188415a820b05c942c605c90ad813a19fc500c6510d2a03c21eeca010422367c0388215041636346d881d303aa35ec6878045011a045c85682b5056e0b246b583dd215542be05d80fa87bb06b4056805302961ad435c864d0ca219ec333809d07ba0182856c2111b3e28041058db103a635ec0ea8d0f042a36340b3824d04d242b469f50a980a6065c361864d0cc602a4854800500b142b602281930042420c6ac80b9215242ae0318cf4a153014c0d680ef032e429e34b87890d91429607780590d22428e3d58662a1431eb4344509f8caa1b2a84ec03b00c5426e3e090998f661dfa849c26901f54226365809d0caa1a0a843c61b20fd42060b38196a0f741ec69f507f8186045283ec22b013a1b7c668c7ab0cf52bc630d80b104561b7c326867b013a0f1c1e48a0895c7010c0464a0d8c360f541e88a099bb240e46f04a019402334430885c70b7e0a8c10a820b1b1a36c45718a0b141a3ffc298852b0a662822571c1ad19ea2b5656a80629403280415a8ae30a8e2bc400e8ad5034a33d46c68dbb058e36c40d6888c95e32b8c2a68a01056a2bc46dd82c7032636c40b8888d00d236340d68cf495e30ad46bd8dbb058e36c444681b300d233d2571ca01056a18842df8de70c160b1c8404a018c46171c83f8a0119ea2b54034837506e213fa500ca010c4216fc5718de70c16099c6c681b111192b8e500907f0c0e36ea3c8c5a10cb7196c3c84a01940222f4298907f08a618441518ac3117d2b5631185c7007e01042824ac38bba18f47fe85f6940341fc56a8af11bce188c2e384ff0b7e14cc561852906c62802561c61b15862bbc571831f062a421c5684af18a7e379a56ac5c70c4613fc6f385bf15aa2b1c505853d15e241f42954ad58c362b5283fc6210b7e0a8c6f1907f2112424c3048de706ba2b1a849d093054641fc8448547115e378c1a483531bb2374484bc2f3067d425600f80250325424e83f82a321122b1c6f1835306be374467a90918082019a844ccd10c2242242a6854915e62bdc578856d211f178c846c63d21171ef433087af8f5e187a844c6230c42186c2e385bf09fe182456ac31f062a2bcc5738ad5210f0e6c1c18de0a10b18942e483210841420e30d8114a0ff0a8c83f8de7041642062cf8db0a0ff33443088531117e3ffe2ee8ffea0fb099c6dd507b84d236ea83cc31d0def1294210465f8cbe1bda82ed05d0df141de233860c82f705e40bd85d28cbb19743d350758bbe14e42fb507381fe0482838c5dd20c141be3cf906d8f661b9232cc7a10cb21c3c15d506b8bda1914140860ca0d3409401350678cc21c2a832c5e50c7d418e15e825b0e161bbe3df86eea0c3184c31f46e78dce0af432c870ea0bf1ef482ec7bf0dc5416e12290278c3e409c37350598baa17ea3a5c7a30e951d663ac87bf0d51415e3a390558f7e1d62829c15309b9414632c86f304b5413e356904d8f461b9a825c29d0c6941261f883f5061a006438c87ab0c95411e27f90458c5e1082821c5e505520962500c53f0a822802820c01b00460cb281fc4430876033281ec0bf01c140ee17d8394a0730bec1ce50378176038281ac5eb0c1d40ce14d8634a06317bc19f40018012001400083c906920cc4078902f8e5240b63c48696a0570cfc814c5190a3a174a813c7a30f6940960ba81770ba511262f7833f0891408e2f58608a04317042e6844aa03f17a4307501d86e201923b2c7ab0ec9406e05d80e2a03312841e2501786e6019a80ac3ed0e461eac39f444f889e170c224501399da11f467844cb82aa055c32384cb0c69404630f82bb0f621ecc386500f89520a7c31a500d8902187c3ac900b8f7e1eba804c1df200f187c36d87930f6d40162e4857d2007128431a44898c2e12c424483d30c75400630b8383090d3ffe2fc863d1ffb1e747fdc7bf0f793fe6065810e9fef17542a2845b0bf93fd62ea85e10bf50ff61fd83fd004d3fce30c8237054a0a4a2fbc5d50bed3fc61f183e718fd) (ReplayFast.packedGroup 6 0x17545844b2da10602f409f426d965a09b46b9826d165a0764124915b1ade234c45d91571a952cb61248b2d22b2064a596c61b003604523d0c27f041e0824100426d8492228c0c1826d03b242a45b08b63030e2bd2136c26d03b118fe15382ba84db228c0db826d0baa2c243d087a30e1e06cc0c18249210e1be402b8141198a42a45b0915b0c7e061c1608b2d22ae0b5c6c7463f8492060c8548b61117509b645181b30306092484386f900ae18440ec81412152331431f818716c22bd45558af304da0a0455a4b618c4e188c5acc2050df7081c101463f8492421c37c861116c62d8458d8b5905022cb416082a70e1a1c543d987170df61f1c14a85b10c7d33162e585bf04f2082c868426d854e08d48a182950366419a0ecc6f904da331414082b7009e015c1249087049a228c30d85cb0b7e18440889083022e02cc05e895311f21f8c469895122f2461468a80ef03b244c48b38d5e8dcb1ecc37d41d9805a08d42ec804f0d221a5c3d587890cc61b5402d854516121e7c3d987b10dca1bec30f8243053207640c281c6a30b013c053814b01de43a435c517984da331412488d311f2421c45186270c2218848bc8d3305c606cc1519142a2f3092484386f90b9616fc8b3c2c7041209fa870c7890da9331613686270c420b942e585bf0492421c37c820b04f117ee2a3860a84db228c870890b04da0aec0d98d4b11a509b630d893d11f2254c12490870c4a1844310870d0e1e1c543d987a30e2e1bec3d087c7052a16a42d8863f095645e42568951128a17ec22984d6849309b4689824921d63362124c8a3049235240d68d45042e45aa124c26d1a2643ac66c918522ce461410488f912a609b466286f91146172c2df82771a8a0a040d481b112a2234c584823520de09228c2c20b230919de36b876b0ced44760f9911ca197082c6a44af1a2e21c3a136c8d315e209b46a5c61112a623e448582a722852bc613688a311a6352c14690cb19b206cc0d48d491a8a2bc48c2cd4d21c3254c47c82a71215432e06786250b921b4c8c08423084e11cc84846d3a1c2018a136c26d15aa3362136c6f91a960a040678cc51146254c47c87e311a6254413687b30f3e1504584426d846a013c66286f9049a228c30886e50df6090c14c8185030e06a40e38d450da609b43cd8d290d2a432a8c1c8d3230324cc06b8886a2ff17e48bbc61f0f3e1ecc3d84a018296280435c51758dd21b3e3c986cea26b006c01d813f022542ce3c486808df323e437c88e70556254a32ec65d0e991be637c88f899970b1c15a46f98df2239a584c5dd0bf11be65848611046e1be40c190b3056a332c89a8b2ca1671be48ba8db72166352c10590832152008400d90c5032545d645185c70b7e45d41638215043243540ca82891296151c29551758df2228c6a691771b460b5c30d81150222189c3128021003602f48ba8192a2ef189c30d86210c46087417181152152008400d819300c6080467381ad041e360a8bac1f3027d435686a8d7e8eb71ecc3ad46f992a6179411b88a30c2245d42ec82950df21bf438187bf0f461c5c37186f30f8e090c12d8259035203b40ca917705122b5467251778c2241942e3862322fa12ac30d85bf0b9232ac2569177196545f62a38500a2eb254c8ba8b6122fe18448be86f0a2ff08dc2f2861104b603b45ac906522fa1f025acc61b16a616fc2e484ab095a45dc5ac51758bca18442ea91750bf21e7c8bec7b30df6454a8bac5c70c4614c42804b0991461844584823722e945ee2f085f904b206bc15d51798956186c2df85c912a624f4256894522ef11ac2254b0991461844584823522eb0a5437c87bf0e1645ce11282baa2e31e8c3d0516f8d0602728b6cd4d210e34da3a4c7b30e9145962ec82350489458e15b916522c6303a8b5cd590b2e35228b4c4630845459e1638d4aa2cb459415282ab188145965de82a7170d419e15d90670df1458e1548b74a2c343fc8afc5090b1d457611a8242a2b7073c8acc0212105455e0df82d7215233fc68281d71ae1455630d80bd025a044a8a9c23705560a523dec7bf0f7a41c2344c6890f5a19928a8cd470abe354a809d01319b135b60d98d6ca29f02f48414d4182e2064a67dcd41229e33dc08c8cfaa29f047c08d8d129a8334546a0811d19f9450e2ec9142a29b086486a5143846a44d2865c0ef017202d468950ab838e027485c86d099ff450c67f8d02a0f7186c6cb90391b291946029809d0cfe1944363816721fe41ec28490ab2195452e0b38511033945263cd86c6a28f02a40518cd2a28b069c0d68cdca287076c0ea8d6ea2831ae4333c79b0ccd44fe30d8ced207233aa895c053035a44aa89ec05101e144ee30d83d307ae44e66c490391b0d438e02890e2a26f02c404e51358486417414a51338f7e1be2898c0ad0152336a897c5d9048641bc2fc4cff83a633fa896c03d00c944ae0168058a25336242888dd2a24f1eb433851258c3635146a9851120723542805c5bd0c3e402c3ca5123a11618fa890c5d5211641c2330c6610f7a4182683cd070886343288fc58119614476022808ca2371eb436850e5a1ca1b1a88cc15305c9445e02990fea22b046c04e8081222719ec3d5866ea22300ec046510f981a160c605510d80ca43863138625007600f409e465787a60f5c6e946558e5a027432b86848c9b)) (q (ReplayFast.packedGroup 6 0x1e6c3938dcea36b01bc027809d0cfe1e6c3938d971afa47946ca84432369479602790faa3c7093c8528de1078e367c1078d8d00de013c04e867f0f361c9c8f08dd908860abc69f51e185de477e1a6804f066147261038d9ea14b085c10690a52392110c1098d7d1b1e34c48eec1ad239b094433551c987920f1c6e950a580de013c04e867f0f361c9c85291a7238b01bc22182131afa46d61578d30a34f084c6ca50a5809e47246e7c2ef069a0cc2157c0b904a2438a127cdcf049e4294055806f1bca0abc30d9039234e37946eb83d7009e027433f879b0e4e08246f28dd707ae013c6c585110669469e30d9039069a375a852c0ab2149442e6c58de50b8e16fc6eb852f2183144460550a59b9e093c6f28ddd07a642946e290c1042a362a860cdcf049e37941088d9b00de082c3288daaa14b373c1278de507a601bc027809d0cfa1eb434f86d10e62429410791a71b3542966e7824f1bca0f4c037804f013a19f43d686d11b1642946cd855f0522059c0e550a5849e373c6f28207055f165c6d542538f361c9c87d424f84a6373c12790a5055e37248609107842a165c6d150c184124292157c06f052202ac1048a0d009e0274157867f0c721e6c3938c0f0c3640e4506804f0b02165c8e68da6855f2834027809d0d021e24382867f0f361c9c33d87ab0e7e186c81c8dd91b624304157822514814356017805ca14b02ac6e7824f04a6441c6e4861b073a0bd41739039141a01bc027809d0cfe1e6c39390a5041646d4885851121a942966e78dc9009e46dc6c190a51b79441e30d839d05ea0b9c81c8a0d00de013c1489107234302ac04e51078b7e171c29791070cfe1e6c3938a0d009e46846ec51b59b9236fc6c386511b4d441e31c91c4a183013c1a6861b095a0cc41f682e7073e0e6a129c2532182083c10a8d90a183373c1298dc9049e2834037861b21820844103839d236e360c6d182f50a2202a40d691071b7937261ee8dc884a7093c6e78a0d00de013c30d8399073a0e7c17382f504a6083c10491b51b26363c01883470152027433d91db8f56471e38c830e84a7093c30d839d004a430410381cf0156373c2df861b049e40e42e3852f073a0bd41cc8a0d00de013c04e867b0f56198c8ec86390c4a188c1e2808b238e094a8ecc04f1b1a37646d88dd1035a00c41a3805ca183093c30d839d05ce43048da51d18b2e363a8e3c0ff238b303c2c08c0c9acb00ac041425393ea16044f9416b813a19fc3cd86c72112066c0b582530b26402a127cdcf08fa3784506806f009e02ac04e86810f121c148e28d97049e370410a820b1b1236a4328c1ad0ca1093e23e8de1049e08246b2424f88fa093c6f051c59bc2081c6b2c5971b511576312862109b215746b24dcf8c36471c8e89039073a375c17a8dcf00620d1c037804f01560f2410682171b56362c0d691c4a3a3471c6ee806f009e02ac1e3820d042e084c6d58d8b23a2366a8e9c3c7009e0bbc8e951d7809e474e1a68332a217013c1ea910b23a54756054809f1a09474e02787270d8e0ccc1a38d851b4a059c0d68198a38f085c106847d00de186c8e391d320720e74173915f23a947168e2809ca20f0d1c88351d580de013c05583cb2182361c6d38167035a42228e9c04f1b52362405583cb23a3059c0d691cfa2be42228e3c21308fa471a8e6c34d0669472e00a8330a38f41ec23e861b238e47261098d96a38f0e7417390c180de02ac1a690c0a38b19fc333805ca38734fc6e480b9052204228e0c00900b546fe69b8d3b234a0e3a8dec63912811a16342809ca34f0a44308855f08fa11fc8d28c0f0392072c1c58ccf0c6e469a69ecd3d08fa34ea8ddcde508fa28228dcc79b0d2a46ca504c61b141146de30d8dbf1b8a40e423e8dc0a36b41ec23e8d9a897318e425c51b3809e03c28d8c1d922a345446ac438f8abe0e3a8d7c61b0c7211f44f351ad865e46ae2df85c908a146a63338742a34f05bc0b68577201546961488015002e04241c381caa20f013c88351a38caa0cd28d0c331068e37428cfc1d3155d195e32b8dd9079e37828cec67b0139466e1488aa2a333437c6a38167211143be30d83d107aa43ba8cbcdaf0a36369a8cac29117f543c68788ddca32718e423e84b8a14b1444852455d898a3022127c61b0c2218e41488c010562303c23e847b0aba15546c48ccd04a6093c8055089a11206628c3c61b07a60f5c8c347978f661e5c2de51898c36462415282a918012e0630d8b81186a0aac5e35191809203828c7c0b901e1463602781a9005e01628aac29105591b8633386e09403045c50050ed99a2018268bc02b005a34048aa8d1686b7013c018835b00b542961a383328cd7013c335876b0d96065c0098007214919ae027866b0d3243b28c5d0a701dd28361ec8a0ca1cb43940cd51898c362ec41538b6ea30f359481c8d62a30b368c1288d32a2f343a435050b98032027485c864e8d071a0c0e286d78ed61b5a8b3d1671ab135be0b98d6ea2cf0a446cf471d8f361c728abc0bb21251cb6384872ca22704c481b50d1a2260272864c04503d605cc0c950b38cfa0272833cd8f0522368a6b9caf1058135be0f281ce9a97013c04f807f00b6345633386728f430a440e2426d80e207120ecc6f9049209b43d081d8998b42cc04e47a1a10e189c2e585bf0c4642a486487a09613) (q (ReplayFast.packedGroup 6 0x360c083815f00de013c1068dc9201a32b630d85c70b7e0cbc288852f195732b42c18caa9b431c946bbc7ad0e6105a60b482af87920f341e3820d141105a6083815f00de013c30d820d013a19f433f87ad0f361a7c36887310e4e1a541c98d77055e05a481c8443039246fc10391b49aef186c106806f009e027433f879b0e4e0e4c33e87ad0e621b4434f867b0f561cfc33184bd097e361c6ec81c91a7210cc6ea835f07da0e7c6bb83991ba535de0af806f1aee0e3c1038d948727013c1a683929a6f472c084410782be01bc027861b1b96364c0838d831b7e40e46e0820d1b92027433d867d0cfe1eac3d6879b0cc61cc434a9107002a36f41af8dc3086e03c469b4d938c360f2c1e390f0820f372c0af861b041a375c0838d8b1b1a18e46008291040e35f2083c61b207201bc027809d0cfa1eb4398815f020e0d7c6c98da1052230046dd806f02be19f43d6869f238610dc6f14da18d021e243b3867d0f5a1cc40af806f21aa47226c9c34100de013c04e867f0f361b1c33e87ad0d3e057c30d82e7002a005c19f81090a1206741558940820f186c81c867d0f5a1cc434f815f00de42c46c982911802041c08b8da11b770e3c8764da19b42373c6dd4d938c361a043c487670cfa1eb4398815f00de472485f8639096a316c260820720f636641c483630742364a6ebc61b0b8e16fc6eb8dd90a5e18e488f8caca21f013c04e867b0f56198c02e80072111441e1c78dc7840e36426dec61b20723704027800905d601746de81b10352371c27d8d74a1db18e46ee50d5a17e18e425a83e10712081c83d50bf840e366a858c67b0f56198c02791c09b9f0b5c0aa4d7780de013c00491a500ba36540d48d6f1aed372e106834d079201bc027809d0cfe1e6c39383929b43188431284d902be186c6f28d6b239213148ca4393865e0cc419a82e705de36148948de0849f013c6e5415f8156057c12782171b920f3410a90b0849f0e4c30d824f097a057c31286211b9e37241e690b104164794221842f09ba165c0378d330172368487150b18726093c0af806f009e40366df8443216234da6e7c15f041a0e4c30d82191b7e373c81c83c71b81373e1c9824f02be01bc0278d831b7e368c0d6842f1b860d7c8764dcb80b6330e00483309983144488743939986057c1c98217220e37221c9c34d0792330c30d824f097a12fc0af806f009e372c6e4809d19820e4a6e5c34d0792013c10c82131b22360c6d18167035a372c19882e705de36146e04dcb8e561dac365915f0331330e1048cc29b0b186c1ce4cc3809e093c30d84bd097e057c1068dc9069a330c1c983d700de02721c9c3d7065e186c33d867f0f561e6c39f872707da0cc419a839f05ce0e4c8944cc3869a057c1068dc907ae01bc02782ef217d330633f879b0e4e47820afc0ab02bd1dfe128855f16e905be34f86d10e6205ba0afc15f07021dfc6608cc3199b0f3410b8a089987186c1ce82f52072372c1738399073e361c661820d1b4e06b4018804f06ae0174663c6650f5a1c6c1874cc38702330a660c3c90eff186c127815f097a12fc1ce82f505ce0e641cf903900de013c04e867b0cfe1eac3cd873f0e4e477c6e5816b86ae0fb20afc15f0522093c037804f02d60f243bf8dd3088634ec05c80f10d2e1e2436a8cc1042e0f346f04cc19a760a8c2e585bf1b1209fc0b3825103962de4335858d035a37841068da88eff057c0b58291070a23e20b5c15f049e01bc027809d0cfa19fc3d6879b0d3e1b44398869502d61dfc0b78dd30886463c69d477f82d601bc027809d0cfe1e6c34a824f055e085c3bf42af809e463c157477f849e057c037804f013a19fc3cd869502d2059c0e482af041a144e2c782f1809e142484481ad0362465a157cdd9088634fa0e4c06f055d05ae0af806f009e027433f879b0e4e19f43d687310da21a7c148824f095618440b5816f199a0d3419886d100de005c17881cb0aaa40320b7c29100de184423f91a50abe0e2c0e581c9181e0e7c2bb801302c605bc0b681d10c6e040c08b807d201633046638045012905ae289816b042e3782289cd8502be01bc027809d0cfe1e6c363867d0f5a1b44148824f095618440b58d891b52059c0d681cb038a43fc2b884e10ac2144c3bf87b30f8218ec5204d8582d608346f0416b82be01bc027809d0cfe1e6c393867d0f5a1b4434f91a523bd057e037815f070205ac36f82130792330e1e68a088dbf0e041e4907a82d7186c1ce82f505ce40e4027816b041e084c103809d0cf619fc3d5879b0cc61c9c8ec91e5009e0cc419b83470a2236120b5c61b073a0b9c1c0804f20f619548ef415fa3c60f34127806f009e027433f879b0e4e1a540af820f1b2e47846ca8443231e34c20afd1e300de013c04e867f0f361a5412791b5040e373c0b4815f1ba6110c1578d3a82bf093c037804f013a19fc3cd869502d211fc0af4169809e361c221918f1a5d057e027809d0cfe1e6c36386950cf61eac36f82a30b9616fc30891e5088609fc07a81ad02be073c0e8822b22c61604844819b02d20944661816a82bf19fc3cd86c70cf61eac331804f004a057c0b98199032e1424128833f1a5a0d0486a40f5809e461407a8d32a3cb165c6d34dcf80de013c04e867f0f361b1c393832f1b9e36248948da9035a066400b83369b9f01bc027809d0cfe) (ReplayFast.packedGroup 6 0x353a289c2f101e6144c1078daf18b2195a0a5c2b90295195e6d7861b022a02cc843832f0cae03d40ec804f141201cc04e8d1d8cfe1e6c34a91b3195734dc69f4a09809e365c69d8071215919ae6d48d8f0abe36c2289c0f305e20e4c30d85cb0b7e421c13f832f0b92144c50484bc8a270bc40798cab072703d48b542f1842e03cc1c98513210e316430d8115042602cc02782f11afa34bc6c4807101e21a5c3c486810c9f0f1c04e42f18b1e186c07983930a26421c62c8115042602cc02785090cd606b432790ff00e2059c36582f10ed61a641e38d9c8cd703cc8c28d33232e06c43354d19a39a34e2327d1cd1a61144e07a8d491aa635446a280a9035a144c22191cd1a51144e07a82131a8e059c0398d490152355487785128727085c1c9908701e63164109864f1b5234466c491dd1a75316605380a921ee4752327c2ef079e01cc30d81150166421c027809d0cf619f433f87ab0f5a1e6c331864f0d2a1b1c3918c5901e234ba62cc61b022a02f40599087009e059c00c802d1a3a34440d6825121011c8e30d8115017a363c68c912b1af90e4e07a8d53042e03cc07a8d4901ea35140d682131a8e059c1e780730152013c8e740f381ea076430d820d01e635346e4811500460e4c2af86c9873a37021c9cdc701e7082407a861b072603cc81c839d1aa2008c08a40f38726083407a81d9009e186c3919087216a045408b8023016602f41038c591ade36f42af8d891ba634ec6928167085e09440168ddb01e61a4434b87ab0f121a1c36480db033a1034284850d1b9a0cfc1b28dde9b7b21a46cb4d6f809e34fc6938d9f1b1a3764128802d02ce10bc6c98de30d221a5c3d587890d0e1b2406d819d2102103428481b11ba20cfc1b28de698b3081c30d81150166421c07a81d9009e1954434907b1b1234ec0b3825101de1a5c3c486c90b020672434c61b022a02cc84380f503b2013c03983d30abe35f4698825101de1a5c3c48681013a029c04f8d5d2152340a32ac61b022a02cc843804f1b3e37946c98071141a1a5c3c486810caa0272391c2071b5d0e4e10680f5009e186c1c9838107320e741cf802305ce0bd48418d4f1ab24494018834707ae0cdc8ed87228727186c1c984bd065e08342e585bf0b9221a4843827f14131134234834d11ba247415588ec90d30cbc32b80f5009e35646a28d531b5e14441778d6f066e350c395816103521dac3658198872716fc10685c7065e14bc07a804f0c360e4c1c0839d00460b9c17a90831a9e35646aa9125068e0f5c31c833310d21c9c3cd867f23411956053809f18b10e4e106832f0cae013c2e585bf01561954843827f040e282403883928cab02ac197865701ea35646a28d530a2219526d7c0f52361369603890e2941316fc2e3832f0a5e366c5c08a089b3b330c69d4d93809e34fc6618d8c9a6f157c6984cc384a203ba655d087235931666b590a91a1d2e066cf85111af928266cf8d7d1a6218e41288bba8e63430c3314655809e01cc32a91d281eb02ac07a46df83aa2aa21c7d1891701057e30d90f0820f43d46d840f5820e057c30d85cb0b7e03d41e483cd078e364c5048ccd043205a436f9039088637046c4838f21491b7e1e683c9078e28240af861b1b0e36fc6e981ad0426372c36f438f84fe34ec1c6c29104a22dba0b4c61b21e503d666180f507ba165c0b48107198603d410a83dd23ca01bc0278d7f013a19f43d68731071a08446c7438d8c3640e46d4815f00de157c1c7838d14d20bac0d883e31b4a36bc1b28c5881eb03d42cb8cc31956083c037804f02be05a407a8dd7013a19f43d687310da21a7c33d87ab0cc603f469b4cab998603d46eb80f50b2e330c037804f013a19ec3d5866302d203d46558a091b1a06b46ce805d06be378c21b81c91a7d3676037804f013a19f43d687310d3e057c0148009000a001c0158389020a3674687839f022e074404a4d9d80de013c04e867f0f361b1c0af81ad20fa065c12691889a6f28246cf9167234a37541f183889957165c6ec40f5820e330c0b4815f00de013c6d18da71b6236f4107809d1afe19fc3cd869501ea32ac6d540f5888603d2655c06f009e027434087890ece32aa661c219042e05a4083806f1a6e360c1098cc31b2134de037804f02d234dc04e867d0f5a1cc4368869f0cf61eac331810702be186c2c78d9d05223754084801500260f8c1788389227136760b48d370b1e084c8d390b10a360d846ce4d37820e01bc10982171b1e35fc661c1670a2505a6083815f0c36171c2df832f198634dc10a83dd0a5e165c0b48d7e9a6f330c69b820f02be041c6e74d37998601bc0278393813a19fc3cd87270725330e10c8217069a01bc027900d013a19ec33e867f0f561eb43cd86630d3e1b443938d371baa0a446c181ad1986017269bc06f009e041c04e867f0f361c9c33e87ad0d3e06fc0af90671a6d4036806834d042642c60378d7d035a457c887500d820e084c6c74dcf9b7a0d34037804f013a19ec33e87ab0f5a198c34f86d11b9e37541488dd78b2e37226eac15f00de013c08480050026017411081c49b7b186c8338dbd1b61373e8e88d9e9b970a4451b4dc38c360a4431c8c00820f08240834dbd97fa160c60041078416041a6ddd0e5013932b66e48cad1b0532ae0af84b8855f046c8d741698a2232aa083c2af02d2)))) (q (q (ReplayFast.packedGroup 6 0xdc41b384468abb188431284d90c36363c6ae8d9b057211f42628c2e8ab71884313807705c6189430d85cb0b7e188c1e0813b0aba12f426e843304fe156a2aec6270c460804312861b0c42136431b82910aba11f44d18be317f62f1c554807d028e33f231bc6210c4a13646c78d031aba366c1d182b9098a307223fc06f01e6337c6708ce300a602c41e3829102ce027433e86810f5a1e2434f86d10e0a07140e881d503a6334c66e804508fe436c66a808d016e045c081447f852203cc312861b0c42336c23f82b9097a455426e82510866335a1c9c0f30c36337c66b8cf5202633c41288392855f0abc669455b8c4e189431183c1027618dc148838d0c9e09446ad855b1a01193e695855b19f118de6ae8d7d1a0634c41d1811b04a226322aecd0d1ace156e08d83a3133d11fe310862509b203cc30d901319e2336c2628bfa871b186c5ba8b6f07062daa0afc36d00cd01de103807681ef007403140f1a1a2020a03bd0df01e6189430d862102be0834124838d08fe01dc6738dc11b92157c6db80f101ee12f421784dc81ef0cbc8db855c81e30b5c34640778b9616fc13f829100ee362469d8de100a6059c05c825116f22dd42c5918b033901de14885cb0b7e09fc30d807701e22ff4655855f04a23632078c0770c3603dc25e842f0ab63634697913b02de014405c87ad0d2603c22adc2910c4a18841288cab1a6a458c5e682d709b903de23e8d3d04a2362a03bc2910c3620ac5b78b75070a32ac2af8387017236340b381c901ee1a5c34a87890f36194c36a86a100320714081802900ee074408b808d1a1d11fe1c6820d049216fc07985c70a5e11fc32b8ce688ff16fc10685c70a5e0e3412485cb02be09fc148847f1b1234ec6f0912904a22dca23fc38d041a092414885cb0b7e057c13f91ab08fe186c2df85c9097a1134234806a88ff03cc66f8cd70efe33d21c6c20d0492172c2df815f04fe36446cb8d7d1a62367c12883d3071a07240798ce10c4a188c0528d03007611fc1dd855386ce019a23fc03b0da6023a1c9c63917610e366cf8cc90c36171c2df86111b2a14bc5c08b7317562eec5dc828f851e11fc31b855b0aa6402a0b4c5cb0b7e09fc079861b19be335c67390130719057e312862102d2083412485130ca2110c0af8393086e134c0ad415f82d20834124865108860cbc0af8dc1236e37242af855d9b8a3584312861b0c4213642628ca682bf110c197824921be0a4432786910aba057a348c2910886186c1e9855f10722ff423e816f1ace1eb433e80af0139193e221832f2376379431286210c9d1946289865107261a3636981548727172c2df83928ca316fc2e3852f0a26194432bcdc11b0636fc6e48cad0a22157c60580ff0da627c2328c5bf0b8e14bc14886511b12374c6608de08ca3189430d86210ca212f421984dc8ca30a44328855f181e18e488546518c4a18846f2847d0c9f13643274249a2a209222aec6390ab9193e30d82911b862fec2628d6a8a2703cc30d85c70b7e337c6738ced19ea0a442af8bfd2026110c29790c119d50e4e16b8277066f03ec00d806282d3437c0798ce11b2e35f4029820d1b3e0f4c0b481d99b2e367c1e98d7d00a619fc340879b0f121c9c3b381d9066e366a0eccd971b3e0f4c0ec8d46866f110c6ca82ef17020cda0ecd1931b2105a604e80a5213a340a07ac7890d1903ce07980ab042a076430d865703b205a430d903901e603d40278d451aa235240d6851307ba0f5c288821123310766079821503b10bc61f288f483b303cc0ec82f104163162178c0a901e603d486541d985e203cc07a81d9072616141ee4393843203ca178c0f304220bc403880731b2d0bc607a81d902d203cc1788211043219ac1ee804f013a19ec3d586630e46157c3288d8885e303cc10882191b5d05a610580f381ea186c0b48d4d022a008c36480f502d207640798d83041e36442af82171b9103ce07981691b4603d48b68d4d0c36045405e8d2318b244ac33187ab0d2202cc8d9416981e60bc40b482170c36195c1c9416981e6186c1789039070203d432781691aa2361c0549087035a3462327c0f305e2186c3278657822a1956011839c8c9f144c1c080f5009e35646a48d45224a0f5c05481ad1b0a0bd46a78347221e193400781988a27186c81c80f5009e084c6c2802305ea420c6a78d491aa235146a38031068e02a40d6805d0cc61eac361916085e30bc432a820f1b5e186c08a80b301e631648438513009e193c69d8d9700e2195c666809c8c9f0bc432a820f1b5e186c08a80b301e63164843804f00e6193c07a81d9041e347232bd1b90cfd195607982f10a26195c62c90870caa34440b4465585e203cc2898657210e172c2df827f0caa0f1c8ad81d100e6186c08a80b3216a045c62c9087009e027433d867f0f561e6c33786630d2a364c43486c71a2e01fc680805903d635b2363c073009e027433f879b0d8e19ec3d5866f03a203d40ec81ad20fa16048c4908903360e0c003816104a2020c69681eb19f121a60278d33198635fa32ac61b022a02f40598023216a045c84388691ade195232bc0f51ab236bc6a48d531aa2351403983d3035a02a407a81d9009e027433d87ab0cc6195c69482510b0236ea32bc1ad015203d432b80bb2256344a32bc0f5009e463402c8d43005200c40b9802705e6) (ReplayFast.packedGroup 6 0x72687086a282df1dac3834169841601da0a7c7090e6902763d5869c80ef027403b80f30c36053c08a801b00c633b403990b50252045c854908701e6338c66b914719a63354028803302d201fc33887ad0cfa19ea0b4c0f303a207548ad8ce0829f01dc079816f013a01dc0b4908701e6338c8988cd719b60ae48a78cd5016a03cc8438cd700a2280485a409d8412186c03b809d022a006c84385cb0b7e09fc079814f00c6339a0a7c61b022a006c85480fd0df2421c0a78063038b03cc672414f85ae018c1c780f30c4a188c66f8ced19ae09441c183c1029d05be0b48ce6813b01dc84385cb0b7e09fc04e816980c600f431386250c3644d20a7c16916f9027607e86f901e633b41068cf50abe081c670407795aa027403b8217020f03cc671859719e90276104807780ee02746a98107049203cc1478cd8820f35246a2805300e619ec1e38d4500a619fc3cd87270b3e163c6ab85090a3643e46a8409d80ee02746e08da31bae360c6d180f319ce041c2ae8d74820f01bc0d3816101620f1c02991ce81ef00fc033409d80ee0f6c0a7807707b6041c04e81c901ed05a61c682a7173d03de03b83db020e03dc0b4816f0b2e02760378db11b1a014c1e380b1013a19f43d6869f0da20714079828f19e907160798cf500de367c8b38167038a07440ea8d0f2222436c08b86571a4d05a60378169043607262cb81d882d30adc30d80f319ea36c42ae83c701620abc0e48d0f03a244440a984bc81ef0f6c03b80f301ee33b46f08ddd0c720a3c0798ced0aba0e1207bc0f7020e0f6c03b80f30726094c0b4847f19e20a3e2ae828f00c511fe1e9847d0c721a3403780f308fe05540ad8117026212fc66a84b5016e1db408287090d4d11fe30d8861228e02740ad8681097e1e243b384b484a70764129439381e633d46d88d8d1bca014c506847d071e15741268d7b02c2069c0ad8197097e1b2c3b58769096503de1ed807700de03cc15b80f719da36246d48ddd0aba014c5068d79034e11fc84e8d08870b35e46d486270c46365c0fe8291233d03de03b83db01e6186c0b483850726337c6c5847d0c72218484e80f687270e140ec805301ee4274079901319e218e430d8a6d2192451207bc3d303b201bc31386230726157410280f7039d11fe0ed80a320f90e4e079901319e2451c04e86810f121d9c25c438583b20adc03780f319ea37942ae8a0d055e427468742af9af6028c0ed81c883b303cc671855d03b20a3e00e803b16c2073a0ecc0f300c6338a0b4c07701e605a434a8cde82d301dc1ed8253051e0f4c2e585bf02d2076413f909d072507661ed807703b21a5428941d981e61a54670416980a601dc12983db00de05a41c28d030146076404e428f81e6189c30d862319ea367c8b38de50aba11f40fe8d7b03a62aa2129c0f30d2a338a0e4cd8d1af6014c0d3907c820f01dc1ed8107029f36a42cb8de0820f1884313807705c60f6c083828f029e165c07986250c36188467a803b0c6d053e255806f0c4e189430d813b097a12fc0a78d5b1ad6461c67e8053014602740e4867f1a561e6c221872721f6358a0a7c06f057202b41298d0102361fbc0a7425380de014c0a7811b1a1e0f4c0e4809d19f219fc1298d06829f186c0a7428f8c42189c03b82e307b60a3c84e80f30c3633d466d901319e20ae431c8c34851f188431382e30c4a04ec14786270c4a04ec1578d6b1ace46bc8758cfa851f186c30882b90ab611fc6678d0d023626d44ce89bf051e26ea2adc61b1bca343c23e811b13690abe0798cf519b60abc67841079afe357c0838db108fe36ac2ad805300de3414050809d0cfe1e6c39381c91a66110c87e447f8c3611f48de416f8c36172c2df866b1afe363c83381071b6220e46078bfd179a18e4154816f22c636ac3d6827f0d8a110c8a58da687b7084c1ed416980ee11fc328816888ff189c31182010b9616fc13f80f30c3633846c78d7d1b3634c423e82510c9e2a721edc07700de03cc23f8ced1b12365c0298167052242746cb8da901e633b431386250c46080468481d50146071436887ad0cfa02741e083c9154e374c1ed83ab154a0d9c6e64385852201dc03786270c36188c10086970d2207540518aa9101e2aac23e83851b1602740b386828d2f03cc30d90130dbe334a2adc0f3213a338a0a7c14f137626d435d838519891336340809c88ff01dc23f84cd1afa0a4484e8d7f1afa189c312862304020f0468083a303aa2a9a266c07708fe156c34a909d099919ee1e39136899b186c25e84cd097e12ac02986270c4a188c10083c10d86014c03783c70cf6341468580b1013a072433f8cf90f361a5c683467b878e0a44029806f014a0e8c04e8aa70cf607540eb87ab1ae21cfc01f83ed00cb0d0403246c380de363c6818d9901460f1c04e91c50cfe36543cd869785de0d2485e4695a13a194232bc0b70205194631386250c4608041e086510522195c348c6270c46080430d8d051a1a11f43278aa88caf186c1d18aa717c6075423e8daa8ca3189c31182010c36363c6818d9b08fa0e8c566864f99fe157601f80628ab701dc23f86270c4a186c31082e30ab600ec2ae8637897a137423480648abb014c037855d0522059c327867d0f5a1b440e281d10c6d193e1e3809d016202bc6af4637807618942df86230b924444048910d0776)) (q (ReplayFast.packedGroup 6 0x124073467780fe19dc1364d9f8e6a1b226cec0ab078e1ec2407c039101d366e206845c8d130d64206805b0d12036a6ccc0c90229365638682bc8f63014485646a18f621a840814d93809a009a6c8c5050af215ec04a4d8f82c6074c0e347c58e4e1f143af871b0b0615842d6863a9b1b118c234832c9b1741343874d898952022c09f4d878e6a1f126c1c6450c6935fe24f842081d702f408640e581d6006c0724d7d8b0618f26bdc54d04a535e621085cd09fd35d638d8d269ae30fe42104d6f88e2356a6b6c2fb067d35ae35981249acf15ec31a4d658bb21b0a39bc7370759358e02383b11ac30bd41964d5f84661bb41214d5d8e461b226adc49907f2108a6abc3f722d1349e2b68d269aab0fe42134d4f854e0a5a6a6c5730d45352e19284268acb15c43d787050ac935262f984509a8717cc13c4d3f864234f61fb84249a770c842144d398c8e134a69bc2330552096a69ac6c30e36159a699c5cd0a0213fc02682f7065934c61fb84229a5f0c942824d2d8dfa41348b24d2b860e141a694c4ab0925349e2c185648e6f1c1439b4d258642411a691c4eb004d34762ca863a9a3312b42424d178e961042688c5dd20b1343e8b884110b5e4162686c0df084d33262758cc89a170fe42484d0787fe124a682caf10579340e11181e09a03035c0924cff8e361b0a67ec61f0b56416267dc7af046a44cc14c4cf9a2ee17da67ac235053133ce8b8878099e345dc82c4cef80de01b4676c147024533ae8b8905899d30fc42434ce780e60f4c3974ce58036064a671c6310c660eea670c49b0929337e023808e99bb0e641ce82f520311cc6893872486670ccc398805c99b743643374cd9874a00dc0784cd7894604fa66ac73100b5334e01d808e999f030c08644db8afa0f0a26ac4db0c561352666c041202d33262748026998b0ffc24b84bb0921330e05e8129021933060fa863485ff129c31a42fd85fe0bf42e94cad85f20cb216ac2dd05aa18d2655c3f7084131661b5806698170d9419f4bc787961cba3a9c753177300840704bb185a218d25d5c02b06ae0eac02d8b819a2a02025bec3d521ad2dd625286348033053435d801896d711941fb907896370ba41984ad58d1619ca561d14102992a9611a8292953b0eac0404a6d8cc643643dd4a0d848641b438682ba941344f4853819c83f340b400c41f783f207dc31a4a0189ea174a165c2cb05192676165863490d344cc3d7486185e60cb241cc72f0d0a198c396805d00120cc2415c72f216d203e20680da8fdf44f48bc81048f7f428c34f47bb817244f20ffc7150c3d07ee0ff863103f51ee639f83ec8d3b429c34e47b7898e05323dac36520551ece33380608f6343a489e479580fe1e5433947ad8c3e1c5415e42f985f20bdc2e947ab844222ea3d1d0d922791e8637786e28f37422c31d479986da03da3cac66700b11e4e05d91908f1317cc13b427da1d203ba13ac2750b8a09f23c1d103066503c603680f08eff014c844477d8c26448a3bdc0a122291de61f990488c9b015432644498892112a3bbc2fb20551dce03887a082d702ac0b5477180aa452a3b6c61322411dae0368d4a8ed3184c7ff47678792475a3b0c06d1ac91d5e30c91428eab18648a940f381e6404a3a9c04903251d363098ac28e8b184c832405d809e017202cc04f00b1017e027805e80b7013c02d4061809e01822b4c6150ad1159630a85648acf18542b345638c2a158a2b0c6150ac1121630b84848903185c240410380de040a0cbc053032d020e0368082838f01c40e3410580de0412084c06f02110cce02a833280ff01b403f438b80e60e2a198c05506610cd602a8334833b014c0ce419980a606620cdc05303350e260398388810301b404042478bb2091a122c5d90489092e2ec824a882b175c20a44138bae104a208c5d70821090e2ec8242839701c40e545f98baa17e231dc6130c750a4e30c8292890f185c24344838c2e120a14cc61905310a5e30c8296852b186414a45fd8baa17f2207c5d7081d18f6309863c8c83184c320473d8f461de2379c7a30de51b1e3d986c68e731ecc39c46ab8f661aaa39dc79b0ea51a2e3cd868a8e5f1eac8ce464b8f56192a38bc7ab0e5d1c5638b87148e071c5c38146ed8e2e1bb236ec7170db91ace38b86b28e6b1dcc3b847278ee61d82391c7730e991c863b9873c8d631dcc358471b8f261e0a384c7930ef51c1e3c9873a8ca71efc32947058f7e1df237cc7bf0eed1b7e384876c8db71c243ab46d58e121d12369c7090e411b463c487548d771e2435d46cb8f5a1c6a360c7ad0d81187e3dd861e8d931ee430f46c78f62187a361c7b70c3d1a8e3da861e8b7b1e642de46538f2a16f200cc6530031192e32580188d3f014c840469d817203be02880ee8d2f17648ae46958bd641da348c0492079124e30d8492892b186c24a44918c361242346c38102d11a0e079913e8d03010480e467f81e633d233ec0f319e119ee0798cee8ce303cc676466b81e633aa32bc0f319d119460798ce28c9f03cc670463781e6337a308c0f319b9156e0798cda8a2703cc66b44b981e6335225ac0f319a511fe0798cd887b703cc673439381e633ca1c7c6e9071b1e4c36d4385886e1082157c5790c6904de8c08b1a826b04dc3198134851f15f40fe425388da408a124c57d0775076625e83ff0929) (q (ReplayFast.packedGroup 6 0x3d7a872c03323553566254915e9aa715b48724d5185521d126a3c0c301f53516037861b00e6354c81c8d5100e2351c1078d45042635642e385bf23d1428e32190a28667144419951ef8b6e121a8f6c465195547ae037807119e947a6288852f0fc115962b288048fc7184c30b88628acb15943f151e7819e092a8f2d1710bf1208e0a990f48acb15ac2b2807300e2208c693857b1035208e2b586150bb233fa2b2c6150bb201cc038856500da01c4803859703c12016411857b101a088440251e3a1de42ba411c8230af620342b5807300da01c40f086d90e0a349c41451e184c606928efc171034947766799058a3b7173c29651d98ba209ea326c66300b50cce199864ca3af059c0ce4f27854a051c76a4e878aea2b6a6e6ce871b9a3c9a8eac49f084531961a68fe898c7318c632858118cd318e2c3858318c52936299854114991e560158794a3a70fe424951d1814a0f3407851cf89de009a7afc2eb07420e2228dc51b067d1e5604f87949ea33d440d68f5ea397030c8494f35803e0bd479a51c98bde14a28e2c06f017242e28e1c157206605528e0c511033146fe2528426a37b0fc420751bb8c763ff482c518f82c2463a157c4a9055d46e60678d569b87123c08746d784da1b5c6e14e87823e046474351b7816a44f28dacaf10bf946c62bb86c6a35f088c1604fe986ae0d847f443c189360f027afc1a91ebd46b61e584b2a357047c050808095ab00cc0508ad4a34f13fc8d2c5cd084d468623b919f894a0fdc2134e578686395a8cec3431c8146660ed80829763139c27f46df89661b7c34d42d985b22ec232ec65d0bf9465e376824aa32b1a6c36f84b6a32717e483782448eff059c3bf51918f7a2c228c7c1a70efd46361fb8d7ea317374c83d51898ada409a8c3c68d0ce142068409164a30b16c412251798e5244148169109001a44f28b6c4e70a0144d62e685c1089938b689a8e2ca2d7153c2738504a2d3123c25e477b80de1dea8b3c4a51a612b5608f8ad499830edc660516387ee12946a551618bba18ea8afc57d01160f12704c2a720e137de17783889bdb1e7c83682429bd737ac6fc8de9023637da6f5cdeb1bda04747044deb823e04646f54ad581022b5406d4f0ba2ba390a199c017000e0cca702c34d06ae3c2a701ce050686380a8aec34d06ae3f2a8aac66321860cc2398c7310101454e2f68281217945462f5860a941b08cc506514b844a0b027a8cf5103663dea8a3c1a7035238e28a1c6cb061944fe3228ddca27717ac85e51398b0e18ea89bc2bb0e2a1f1a89ac1a71c75362614f8d88a25741b41224e0d816a1ec2705ce0b035e3832798c1b103723cc2894c49d0c69449677c8dff03623ba2891d00b22c944860d681a91eb9447e2bd8506a22b139c296510f86ea01aa127c6690e520d34127464d8c9a0662886c49d027d3cee174834506613cd607380e10ee7129c21047338076019a352c71d0e6519de79d81ad1e6919d61d8810385ea0e5203fc29103aa01fc0818005002619da03fc6a521a61b5c33a8773000e01fa23ec47d0211442e20083030ba5441e05f801d01c11fbe05c81190fdd440e19580490a0943fe38d875ea1fb1c1437147598eb2048a87dc5df0bed43e61fb90f78be6174a819c6472065404e2d785b1202543d625184d8a1e70ffc2488d6d08a143b62b684ad21da16dc2d78561213618ea1eec21907b943b6256856d0f8a43b2878c5dd0bed42b627390ac9ac3140427f804d1ac143be2f98446a1db12b424050e58b0213842b050e1853e15f40458200a1bf0c541918026a1b70aa415e4095808e0252832c5d920c943567118f83068e3e12868cf751f0e157c7c750cb8c8a094a860c4e7067614b285fc5e9217b191430550b78baa116c67850b19f4e3ad40ea8fb4a15b152427f4dc78556371a854c1db1d3d42962368ddc9b3f367c26450a388d637722dec5bd0e46103a847c4a9078142268369164a10f0914840c6ed0f52416283ec46f084141ee1198244a0a3061c11990510485355e24f8d56a0ef3b3408d8e66a0cf175415587689ad735ac30f5065a04e1a5a831c79f20da1a5a828c6ed0f52408a824c5e1207b175481e5047a2e2408a81ed177204715042fc4d0f8baa115c36486a30e46343a80ec3830901405e1f884108f6b119c1fb8d310bd634f422686250f6a1822809c411201b0914805c6ed0e9d3ffe2b881c10532158c791c71b0dfd1e463c886c29d8b139c2e94e8f99fe158a6e8c6190d8d371e30c8dc69b9f373c6e84e838bc23a0a6e7cdcf1daa04747474e93a0a21f0a6e8cdd11e45374e3768dd29d07096c82c865f8cbe1ea26f3c23520b537961ff84948ec300ac02d8d150ec11e862f08237048a1e8412d4de18bc208dc15290629bbf19742084ddd8bd618326edc65b0d85345e68b86a29bb335742074dd78c2e1b1a6eac63305c9374e3d485f89ba33b1408f8e829b9f046408d8e6e9b9b04747494dcb808e02426e4c6130ae2162c8474dc78ae207043d7913305253716310817f82fa05fc2e94dc380e245ba6e0c2f3181536fe1cb839d0936341a6dec1e7012136ee2f1863c8f7b1ef43ce4db787e2120a6d8c339004d36be1d183a11ce136ae11190109b5333cc2b14cd58b42196c3d2425f99aa0cc212bc2570b62097a6d3c02b0746020233bc1d50ced1a8605b86a09b47) (ReplayFast.packedGroup 6 0x160c971534184461e4299fd05509054cf630b861518e94cee1f38c4a940b08945025339a64a4cde023813ca66b437c27f533384461682998c3230a052ace2c08cb4940f2acc1128a06a65f184c30a8cbea65b1b1c3e08640a657185436353298b06088c9714b4789ce2d1a993c21723914a4e19d837ca47308cc82d51c7830e29a2325c64b238d2d362738502968f0cec8e44b418c2a49e2565cacb0aee15bc56d4acb98d615c45654a8da5262d045464b3b96762d1c5a6838324714c96048813ca6470fc48005321803a0094196531f8c2e1854653443d887a174a658c61519614c7667e86ed048616d42d88cf09b5336a42fc531b8c2e185464753198bca18f2904c5410a6629ba043c4a90af2021c90453179936116c62a4e878ada3a1a98ac22103bd4c4e11985e104b1304e6098c24a623177c5af530f843e0aea609c45b18254c364a3891b08aa24d2985d30b08ae116c489530b922a116449753098bba17842ef8bba96670f941f38b32a60f1754363530589c216042b14b538c2e18545a95177967e0f8c59a4a138a7e15045094fe58baa45da5a0c57716813d2626084c71e913d1e7a384c51fc936760398d9ca0b7176482d530382b604e2980c6170c2a32ba67ec7a919f94bfe1828026a5fb177484352fb8b06458297cc38321d94bde97b856f0ae22b5a97bcaf50aee322296ac56d25a94bd629f85fca5e715b42ba8ae495e715b457952f18a8e183a969c56d25a54bbe2ba8a9ea5db32041f18c60a5d708c412152e9a26e18f2973c18704854b96273833ea5c7335458452e1894e4b2e1fb92caa49b15e492652dfa4b60aa489b4cff99fe354a96ed02503254b6e06b91f69963184c30b8cb0a5b3061c94c52798bc249e2956c61725594b5e363870d05812bce2ba8af2a5ab15d457a48bb8aea22ea969c5730aea2b4a968c5dd0bc22ef2906d20d0b5616d484352cf828e1322966c4531ab51ab62ec86ad0d66413430f85b504894b2e2338420a59317c427785d2a58717342e192c2a58f1854351520d8baa4832962c5d519e14b0e0d0852e99f3175467c42bf828e0afa655c45319554b06067907aa41b49e435185b124194afe93c85df13e532162ee85df19094af6056918ea577051c86d52b989320fe40268049084d4a3e2ec928ea56f0aa480852b58ae21b1a957c5d90d8d4a5632c85f8941b0aa4506509ba52a426c9574d0f81ae343a954c6ed25514ace3e092aea563177c93c52af8b16178c31d52ad87e23762955d04d255316c41215241828e4902806d00d08291be637c879c9a47141c28083291a454a9e30985dd24f14a962f8827aa5470ffc8774ec58be63b126ecc5d71bb137b66f68ff4a54311ac269529f8bde0cec223529d828e233a94dc45724f14a661198242a52f15dc03e8d6aa32f465c30f529589c2162c2b052938ae215bc543529180fa0eb2947cd5f0c3d4a3603e86c90e420eb2945c4572513035c9235287808a023a76ec2331db94a160a387aca50708740fe528188ae491e8099246a4830aa4920527f8b76104a837d06f0bed3b760c182429d973b2c76e811b1cf949f607e8d06a4f71bac37687230c3e16cc20951e1a3c2104a93cc5d919e149de17d8396a4eb0ddc020837c9bdb08cc6f6527389ce49c62f785d2a3c7478c227526f87fa108421182f524db0374013526ba0de17f2934c147110d343625283271a1933ae37e85dd19d5499e14d8d82a4cb330c26b52638552485a930d16b0a0d411e8238780a4bf0c7c6ac525d8c8618d26b9cd7320b11e2e382878aa4b71794154863ca4b30c0c1ce52578c2a13842ef87972479495630c8de78bb2379a8f7d16520de2c2269acd350b4a169c2b390ff090d34d63d78d3520aa47ba929c30305ea13fa91ccb4724722d328eec5df23ba354a909c5332272484c3e1525188ae116462e50fb8a6643ea927c53f0bed493618f90aca497030c087524983061412923d05923d31e7c836874923d149162dd8410a48737b42fe52418dce41ea91fc613240d48f63cf85f8a47348e45a851858d8e1a8c3cf904d230a17e291dc54709ce48da8fcd1f908212ec62a38bb09abb357420951398bc644e291cd0ed169148de2f485289877161c61d52358b0e3272919d04d049548c606b888aa45f100c2e9505787e233a482b840ea45b035c4f1522b81861142914c0d710f1489e2e680f90199489683d92239b160b0215fc2c115e217e20ffc1ff057d417667a905d0d2d48862c08c9ea43f1674160521d8f7a41622b4c4e10b1615a290dc31f0a091d362c1874ca4331c8c2b686c8a42f34147fa521586523c160c885048c733bf478486391e09484e8b88b08a42311a41bc520f8dfa48368268244a41717542eb8b4e9b77161c6dd520986520f12903c6c70f3e2c22902c0d7110534d630a8d34a4070a9c3ab52018c261b1c3cf90f0a3ff184c8fec5dd207947ee693856d19fd33ce6798d26a3f3402c12551f7828e04828fac0d7028e3b628f9c0bd01d147c6601858b181147a620891e18b76091267dc61919f535ae2eb80d71ad546ae30985dd19e145de8bb85fc96c7184c30a8b629e63115c46a424f8156093a33bcf310ced4666053814ca2bf00d48cc50ed8b0643b23e2c56d0f892a760528a9c975702945d5476b80561daa3b4c5d50ed141f624f907c82f305e48f04f5f878e))))) (q (q (q (ReplayFast.packedGroup 6 0x243c4a48147111551ae18184950a06519617a839684bb0144029825c83f30974a32805103f151a62298deca80f190ca03460f8bd6183aa33c4ed067a14b2181c5cd092a0c0c1cb5465a27a0972a31c5d10b8a112aa30c8b708ae22ca833c5870a66419aa19cd7d054650caa2fc403089948fe2ea923ea7e3160c9f882e3043a4b8aa2ec23719da0a9435491330529516e02693ec9a3b1f0468e54598c8611d430454578a2214347eb4a578ada15cc52b4e938bca3a4c3a2417b82f60692a2ac51f1b81514e1ea8f3aa8a30f2479d544f879e0bbc198544d816e0412a25c4c323311a260618dc2859f00b434442c5859e0b1431a544985d20d14a23c40d061950fea1f870ca3a712648e9544581520172a21c66900b54bf611a92fca8830a94a1d543f8dca50eaa1ec0d720f54b069608424a87708d414a5439846e0962a1bd14100b550d607e87549bbf377c2fb5433843a0b7aa18c57b234a1412a17c541044215d49715429864242b2127c3c9049d501e2f5942889b7022c26d48238c8e208a90ac57d242934be2bc8d2ea2bf028c8af53ff892e4ffa9d2c49d274945ee2bd94069e6b184c9fa4d71893235c2180c3011e6945e62ea917a877f01448bc43bd877e18bc1de542d8a221e0c8e0542b86ae00c402d425f849e0d3481691b3002a001412f50d780de435a01fc03f20d1488e9119164a85311ac3045427a0824eea9adc0d722c94946025832ca09f413c8b24d059a0a17e2878d35b27c1314e9288c5308b6325a643c56d0ae6321a3dec7bd21e150961168204a84712b43a254219ada0eeaa0fc0f92269507607c93e6a83703e413d5419958e33c2a0bc5d11a855056274831b09fd01fe051807ea827141c28084e9065950462e785c104f1335e14e815319ad503e1f88412a81b0a9c46c540b8be214b2a04c0690389501e275818f0a01501609f813b017a368aa01c23d022950069ef8026a7c74f8c62153458be64d120efc1c103bd4ffe25d8d06a1fb07049eb90fd0ac545368a68650a7fb08d49fd53f58c3218546074c018c2e1864600522f86360fec21350a98b6241827d2c1bf15493e862f7922e9eb718b409f4eb39f3e42a47ac4ea59f4a3ecc0ea8eb29d43186c9fa4e979d2e3e8475281d71ec13a5e74b81d303b63a8274bce9703aa3d6a549c2a9054e2a4a9fdc2a705294fe6328914d00ed4fde1468276a7eb2b1c87b53a582164e9287bc3ff21ed4fce5968634a7e30a8c3b453ef809a13fa54ec03715394d3e2e78175269d33960108ce4965b2cb409d53ed85ea009a5eacbd517b211645f84bd588ae2f52900c5d524014fae1cd84e905ea14123bdc3a30ef54fa62af81c6a7cf0cfc226520b9b0a01da373c6e7048511ee372879708f60a527c8c5d924152bde7c88af6a7cb179469b53e398220a945df53e1854e0af29efc49d080e042c9eec39709294f4e2f88ac70ba54ede9db93d2a7b70a9c5b453d9805a016a6e4c5d71b914ef60c3905ca2434ef470b91211e9d06ee0c381ba97ab116c5ea53d7830e1a5a6e4c2a71b914f3e7d98f6b03a63e929e0c26508993e4665f81c1182133c62f9922e957b2b0422b8abc95d717549848cf0958f08ec7c84439958e2bac22a8adc885b10e421685d2a3373cb49e08fa523363f1292bc5d524ad4ebe1ff93aea77b4f3c9de4f91847a009a728cfb91ca206b47c84ffd8bba3ff28ddc5dd23754f5614681c4a7a72f3c1558b88a7a3042c24a51f1a3e230129e7c1b3034e388a9e6ce491f6a06b47c653cba1be4f0e2f98403047a174a98bc4a707fa009c06e842298d331a49e19316a793022c84753c78be6174413b4cfb8bb233ea9e2c45716d9304e6098c171856115461b4c139826116422b8c1498d331a4651845519714f0e22c845718c14f067e28fb305723d129dfc2a511f94ef67bb91211c654eee02580e6a7732f141558b7ea76f0aa41538b76a76b30cc2568c36a767128c92e53b1817e03042e953a3a7463ddc0d88e3289b712a426d53af893a1242182c40106094eb611a823316e14eae8318b08a753174c062844ca74f0a9c6dd53a5880e124a988c5f916124c429d1c1af0372388a9d0c5732079311e1f383e5188d4e7e1128790a73b22cc22c88aea73724cc22c8918a73317bc295539781f6113293ac37d24ea018a3cac1db0f294e5619d846906f54e4e2f8852aa723184c30a8ca0a71f0aa415d538d8b063354878538b8506182a9c4c4ab09a5422e154908b1b754e1e2538422a70b0fdc9c150ffa1fe4002959c6c725654e0e11992792703114c9b78422a6ff2dac566537d8bde174c8e7c4ed239d4dee2dd8482a43b177490e537988ca34c29bbc5830ac54dd611081bca6e710042769270a393173c8e45371a0aa36da99fd33f0dc52ace2c18ab2a6df033c82d536d81fa04e29b5c4671a614da62a58252a6cf175c6cf53658b5e120a922c6a320b61d2c922460f88da183a9b1c6c70e1a46ba9b0c5e30ef94d7e30b861515c94d769ad82bc8e231c4415d535b9b1609129acc4e10bce16049abc1950a294d5687f8560a14b0a0c8525353897a112a9a8c1390276010c073534f89fe01340c94ffda0b23ff431e47118cb61c42823c5df208e354a9a6c54114454d2e1c083baa693100419c8304a35717548d54a458446088452250cb8a9a432a9a3c2210b414d1620085d2a687) (ReplayFast.packedGroup 6 0x4b0e11d92c3259154060298e6b00e23342a22c1ad288953ee1048e68a9ef029c02d43bf877e0cc2987c72f0e7d0cde292851f066d4716a158e7093fb02ac4fe4f3b86862c6a733c0a913fb062c6f4472b9cd6399c73681fb03a627f219bd30f1cf509b634d872d0669062e0c594f71cf5062e8e28e7304da39f4a80910f1cee0f246668e7129f639a41368e7d1e76062c3958e63213e0cdc126855d1cce05840cb81a72a0308347364a0980a20944007910921c64524009819c801f00340078a08a34714241a0833b1ce601548d1469d8d3a067272ac3c90796395473954ff81f6398aa7ec5f104de148c2e951c586da01aa6c9c07122111c9617c8d9280cb010403246c1879a39f20c5d4fb1cd201548878ccd1cee39c4174855d00c6399c0148161034e0f240589451238a1c94395911b0d82427c0cb82511cde062c1088e6aa9f709b4a16c2171cf909b62bf826d1cc650b4a7cc5971cd950b66668e7107ae443c73b8f3b0e56427c2ae8e67041239a42888161033a09441058e6e84db39f4666832f0ee239b4887855d1cee399c10482071cd250b41368e6aa9ef53d42cf8e6ca9eb0834987c5951cf94c361b390908eff01c43bf4333816206b41a68332a39b123c81c4e55888639e23c1d1cd1cc51dc62cb8e7c84db09b473d81ab0aba399a136c06b06823334738836d1ce60f3428882e90f061dc412683368317058c0e9818b04da34b4a1d4c0d86ca146a5ddd30f1b164b9a5c2c343069a39525b9d30b26192ae622d892e955f21fc441845711112a8e5c28c0d054a2eea54acb8505520a9c5b94a9395262a5455182ab15712a4e5498aa1054a2aba9dfce0b277e243a94bc8ad1202231443c92971205382e70588e8a7c74edc9f153c5a76e53d41538f4d05524f12a7ad3b908ae2e0e5c182ab179153ce6168c3908ae310aa78c4571652115c06b89b6a9df30ac4de80d7165d5186a3088bca24b449449b54ed958e350aa75c5f3089553a6459887101ae22a2a73c4a9077550361d583a11ce9466e74b919aa79b007c19f4761813e1d82753c04b01d13a76447889b01ae21ba74cc7b1077e37d600a83309be337c47b68f8d035239226f8cdf1036206ac70b4df19e9e06dc7114def9bea3a646f881af1bdd3a660d881b91d3137d67538e9d1be938469d193cc9c17503446d46778cee382c7085125a462235a83bc1ab0362387a7a6c2a705522dc2710c89f112a051c4374e13a24a384c70381ad1de13856064810c9c2741dc0d78dfc85970b2c7108f4d1c260b2c7108f4d1c295396206834512254f6e15493daa9c72e9c5fc82a5185953862f584670c11388616581b5036e06ac7104e13835e384a72bc34d1cad0ebe1d7848b020549fe06b927f20b549ae153926aa9bf051c839527187ee49c2764c0d720b537366e68ec8a6ab175496b446f88de4752878c32123d912061c1856f26aa120283bc1b103723ba2807c1d703aa3b8a7f4c57d201d36ae2ba8daa9e3b08d487843518a620d447f44ebda0ee3af2744ce891e3a04747664f4d836206e40db8f4ca9bb18640a392d6a9b74414a274e8b823a3a2a8edc5c523b5536608d814c9a4715e4691542f8b0650baa6bc025004608faa6ac57909fd46962528325234a34baa69c6150ade1b1aa68c023080a043467054cf8c362ff2782c57b06563c12a66c08f0405532e275818f1a5d53261928d58a98f18542b692c4a98b0a9ca1f93e0a987251ca60c3e5125152fe46094bd91c2035c43a54bb822e1cc2a5cc44306f152de2f08dd32531135e0a984d6a1cb449c87254b5a1861c62a59c3c9202b4054a274731814a513c1d18730a96302aca154d058bc23412a57c4571285512601c9448a95b17c413f549b846a070414c53578bce4d5a6d4c4e10b0214cc6d45439a2ea06eaa0cc1bf250549ae30c901085ff0a7c17f4f7f819e4594229926a9ec7526c6984f558c2e1a8a716c57b0a01387625283250841197ea0c80268c0b0aac2f0853b0c0a197c5844605832a50e2165c2cb1c5a3872165c2cb035a06a47b142cb9eaa06cc7bf422b8c0a0b2a02cc059036608aaa55c61b093218d2a54c4ad22c1529e24b84a3021d1a96175838b0d4a0c3aa52c03b0121528e90582f500ed52861fb8d31293f10840259036a93b355c24f84632937012c2105499855608dc14954978bc2408aa4ac5d70bb2232aa49c5790a0d524605e80c109253a062538426987b047c08c8e80970b30f45e582ab17090cce1eb8332998f00c417583a5198e4d9604f805c8d0b02bc3424f259e4a3db47da81a71f193c9679281b503563dda792cf5d035e3d3a76bc4ad1ff641549b2863a9a6b185469a4ecf894a10a2748c5d70d8d3a16742811d02323a42742ce85023e3c9275fcebf1cd13b2673b8ec902363b62763cec702363b5a75fcebf02363b3aa16ce711cd239cc1eb816105d20d14a164e9d835a3a7202cc02f00b1523e0dc8060a91b00bc02d548b8af640caa44c021039d521e05c8104a90b0a7409d5483891e040aa40c479020551fe1a68f0e8dc3012c070422b8dc208aaa3ed3b101c101660d98058a8f742d423f54798056016aa1bd43702a151de03e88bca8eb114c9625473846e0a52a38c04d0636009a33cc6d30cf13d2632184dc8f6f02bc3db4f479e923d1a8bec4e722f951be01e80e6a26f36ec1129136a8db)) (q (ReplayFast.packedGroup 6 0x4e5a998c53726b14c16025841d2082039a97fc235048d4b268678278a1ff0e0c87f8560a51b119c83551d78bae345a8e2c5e122ff17548bf51b38c3208dc3cb508b8c26422a6c7c5d90c261b1c3b692a70e1a130c15e41c9954a4fec0e48d8e8cc3177411a869720c61b9c37184c30cc119e601b830d0cf202028d1c2350c2618cc9c051498e2a4f823f7ce930f821f1c83686e50e2a1fbc8b24d378bca0aa411985d90c261b1c30f877d20b61bc43868703095a34dc3f7d3e10fde4fea831d0631a21431e22d8d10a13f037c20e92fe84bf0f2412f5077a42a3a82838c31f292536c6a7590ef01f236c282fd0710f8240fe372875b26f60a52808c07503aa3aca7e3c021004a348c9904f5b910a3d5e49880d711a13c8e1e2849b073a0ef204dc45d0ea21cec86186b90662026c0a64e7da0760de202ec05d0cc6433434f8c1917be0aa45e04c19854a0aac60c4e7b86b239e6a25914129ed39de0248045027939d60e0877e9ce7158c79182929ce303ac6f24e6f817a043a736c043011d39aea36815d1e8939a69db8bbe9ccf38cc1ab8fac9ccb18649624e638ae648fa72cc5d9202138be7178f9d1ee606a47304e2fa0ee38bc0db8f569cab507c6644327864e46fa705c4e70a924cc26f4c62b0789372e2d785ab1a2d33c614f813889db13b419e85288e4b098c0d08215294633c43924dbf9f8e3e9c1488f2e9b4b17744a047118e22168267bc023003e038262cc3690a3e35b2606d4af12612826314863105bd280648f892308ae24a24fecb8506ae396241cc3f71c391ece06b912308291e0e2bb928c83bb07741c782428eff15b498247718af61412395d05f0e891b1681392d88393072408246c183825262352c62b0c520eea34cc57d2791149e2e785c104ed144670593bf05520aac47543d7853a0b8a1e9c03d18b10cce3158f5a839702bc5e3418b8762372a084c1710e4903be236828c800f03bc735800704261dc2077c0ef066639cc00381cb1cd2062c6f481ad1cce013c038877f2212142433383d31ce20bcc19f818b1bd2001c0e58e69068204221e9c03106ae017a077c007039639a4733818b1bd206b472a878301dd0cce00381cb1cd2062c6f483331cfa0f4c1098e6a87a7072c73480710792062c6f4834d000e06b4733804f1071072e00382170ee1001e73694fb1cda0f5c73683d3039639ac4fe818b1bd2013c03891092292475c1268007041639bc12894fe88fb0d3402f43d3840e53d473d820d1cfa082473485111ce6142423e8d6d1cea062c6f48e6b07a6370473843d38abe0f4c0188357281a1a9223ec34129ea39ec1068e7d06ca39c4103818b1bd200c44fe82091cd20f34a80805a866f0104031427da79a019a0e5c2071cd906761e48349033a004474c419d86920efa084c1ad1cce1eca063c2f31819001e0038e730792042473480071ce6031c73189fd033a39f42888a091cde082ca7c419d821239a40638e63016608641098e6f1cd609446d241098212083c7358071041239b473380c71cc6014488490e90166006c8d98de9234601a2084c2091cda399c0638e63041e39ac0388108833312fc1f6400f8192032c2914007818e398c00381cb1cd20944737819d1bd206640078509041608447368e6b1cce06b43bf41cb866e003a0cec00f0676006c0344199833203be0778e6e8333003c00380c71cc6094473485250d8103be10c86c0801f008c063818b1bd227f419f83411cc602cc89e800f205a0f343348e7d039650ac0308e691ce206c46068e7a801f008c19f8341018e398c059913d0f6240b40019442800f008c0cc833f0a1227f40078e79085e39dc0358de904fa03bc1af8e6d0d3240b4104909f0cd239a402d8007033909f60078e79085e39dc0778699205a427c1af866908fa09f4734400f93fa008c0cc833f0a12100c0638e63016633dc1e590e300de003c7328e690192148a0ccc34101de40b4334818b1bd2066473482091cda11f6733942b291e39c4a2a8e7a83970f34a164199831637a4077902d0cd21a6484f834104fa072c736809b03310f5e10686c083970d040e581b11cf60d948e241cb8396017213ec1ad288a072e003819681df031c73180b301dd06660638e6300a202cc1038e6b00e209f44fe9108821302cc01090e3049a0692063c0b30046030c732806f07ae39f410682190426085c7368e6f1cd639a4733829100a6031c73984431cf236fc73a847d07a242ea063c3d71cfa085c7348527042639ac0b3801b041a39b436281990a1e39ec02980c31cca086473782911cce031403780c7016633dc39581cb0212434c26683d51cf2111450041cb87ae39f410b8e69041a39b40298e670186399403781cb079242ca0e5c47907ae39f410682190186084c7328e6f1cd60a4400d8e6d042e39a4362872b0a4e059c0cc850f1cf6018c6f4802322361b2c0e5839d09f639d473882ef07060d1c018830e8d8b06b40318de88a4f0f5c73e82171cd2014c0618e65043239bc1098e6b052208347368e6700de02cc01186c52292431c81f910887af165c73682091cd2014c0618e6500de149c1eb89fd2165149e0618e650b2e39b41058e6f040e39ac14882091cd2059c05980232236431c0e581090abe149a81fc109079e149e23c839d1ce90f5e06280c307b20f5c73c903f1ce5148e29185270ba5) (q (ReplayFast.packedGroup 6 0x18e40a3829b053e017412a82a5056a0a0c79e4639853618e446249898bca0aac319921d20b212ac3cf8d070dca50d231cc29b053e01740f4825508a60ffc3198989053618e446d4b7f8a8e4e2a31cc29b053e01740f48255171218e42358c43276e2dfa31cc6331712341c07e829f00ba0a6c0f48255056a18e461689bf246251b461dd04f285518e614f829b055617943aa87030f8e18f42bf80e50506303c31c4b89853e0174072829b03d2095415a84bb05062e241558efd181f48a44814b8982ba30b4918950c96ff0a6c02e829f29de2e2411a86331a0e03f490794729313303c4c4928916fd303e2f0905921021e7c3ce93810dca3fec15587551a521d1212ac63324ca095447547578c0e3b6a12ac2550eae230a46cc9ad17f24a2c608475791fa0a1446c88f5248221da12ac2b508a611ac143825515f22db45bb8295850a491a12ac8c301ca08cc1428eb91dfa0954154950718210a1643b80d711e107a602e829f05360a540f482850c5a18cc7558757026f15b409b47578e5615b460788d3248226a2395c56d18090a162b68bcc83d30a5414d8633053e01742b986311e3231040f482ab18362c8c4d8875701ae12ac395916483d30a5414d829f00ba3c6462082ab046e18cc15a83ff0c5a53447558f3703d21704142833f226a3a4c223428585360ad479b858f0c5a35ec1428fc90b0630ea0f4c05d053618cc15a8f19052a3104155862d1d563cdc3188f271af60c7c14285050b1e07a47e48fa30aaa30ea793c05d053618cc14f82b51e320a5462082ab0c5a3aac79b94d1046e0ffc19f8f270bd6111c2268e93895603b47494f37853618b42f7924d29323c9e1428c131f8931062b68c409e330a7c02e8633052a190423c8631054a1d5c25587ef097615b460747ef854a08dc3f78d50970f15b44fa475787fe341c24880fd199e1d5c2259021089e060c17d9031146314141b28500852b0a54320c56d11a50a5614f805d1e3218b414a8b6d130e4a2c5bb8d7b07ce2da214ac29b053e017478c8295174e2e2c4cd80d7028e488c1128a30852b0a6c14a856d170d0a5614f805d1e320a9c11a83ff0c660a54793814701ae531415e80fd0e1a1c2c24986e51ff612ac5d2864105253c9e2b68996852b0a9c11a82451e3a1b8c0a38ffb22660a5414980fd092612ac4cb86418aaa190278cc6330c5a3aac2b68bb49d5712ec2694e8d878e438a607c8d3196e27d46078bbd194208cc0a380d7054a4d72685cccf0895322e255927c98ff148c13d4beb88120ffc8b391bf1aae49941d8815d056a144477e8f3d1e323aac05a8ad4886317aca50844c81472d0c4e88beb184231fca858c8a80bb18cc14f805d064a0c6c0518d5b072e39c2051c57300ba0c943168633053e545c18d83ff0c4e114c05184311a16174c70a83971bc9342e255832509ce249c4958929124a162c8dd40a38c66342c14f926500ba0c941ff80a324ee1142051c6331a0e03f414d829f08c6057402e841d08a618b419295170ae617cc15a890111be24ac43e892911de248c9318f27023e517202ec3ff053e18cc6b8842700ba1704218949080bb18cc878862d053e545c1ff84271ae2118c932805d0146383e14f86271e0a51f2051c4e70a9d017614f8cf70536057431986270c5a18c428384ff03ee07c40f486910b82139c146912d25920cfc15a91df1c22388479f8e8d1e723cdc7a08e0f1e7a3ccc01b834701460172a8cd14912895246782949101c111261ff84491a0d545e87883ff0bd64b2c9b594e108ce0cac18d90370a8e4f9aa8ac11927c1544e153921caa231144225836906c613faa87cb17165238245ae550da8da3b4aa85c1471e3949962198ccf1a0d3f9e319829f29223f9a88bd3ff09764992694c0fd1a51429ea3982930f76429c88b55098b9e171410782130a55541e8438b1e8227043424a40c98192044aa82c3e318e14cce2ba93329cf700c473d419d815e067272bc34b1cad53461c894d0a6ef15b49bb41df8ae2077a6fbc3cf1bed135e32384d69e770f2479d44ed8bde13b2a3cc09f28f14d960159364a8cf17bca33544d8232513269fc4651a7d342e24c8d0aaa0704c47364e6f825239baa4ec3f7293954062df85c70b1e14b430d9039043201da23dc61908f54a3e309928e8b7b175c2de54258536509298ec5d9263933f62ea8cfca4f7175c93d4b2d8c4e2cb2937c4a724dd43de30d90f6a5cb13a497246df8dbe46daa6cc5d50bb22d52834c04920d1476605094d89fcf0384072804b1ae12e162e191d893fb27f41a48b8493fb27f41a9835f1ca527f64fe8fe6a9ff1284934c579063e0eea8a4d269121507fe30c81fe8eeb45243ba4d879b0e4b3aa7dc49921e11396272864a8a370da428d54f9894e47b291dc5e92476085c88a452989ce445410b8528a9eb06840c054598a9a5162a6bc6470946137266accd50bf1414e2519052a6db033c9b654af89ce34ba32cc6592045135e25184d6a94717a4a4cc5470c11523e2c982baa8ab15d4351544b81fa4ffaa22caf127c1510e2a39152a62b15d498a538d8ada4e32a16c0d70829271e4ad8537138d50ae06b81209977160c2c38cbaa83f32f42c08cbe9297160c2c3894aa79b126c2bc839106320f0a9e4c5ef08994e0661680d7137d42ae03890aa8893333c224537ba9ae0bf29acc44d0176) (ReplayFast.packedGroup 6 0x136643f9125120624bc0fbc14727c107b647888c30bae0a1492241e9853e18b406694e1001e01742f586090c664994229940721e612ac0f68de5070207a20fac5d91b3d07a62c78f3503ee07d446b81e9126d07d6a4a80e5129607d47ad89311e2a3a446e58d1c83eb44e484d87c11d2224ca0f6c0cd280e17ac319829f0c5a1824932829b001e017487984ab1e6a538407e8c5903da01d40fa84d9118a240c6b5887889b313647108893114e531444744d98b1e057407284d9078251b4112894b1df51366a4a8f35224a3d6c959918287833b6c6fc81b91da107b624786310781033614d829f001e01742f583ff0c66189c0e880cd08ce4994235860701ca151c879858f09b207b42478e150ba613cc67141ed8956003c1ff829f0c6637940f6838103ed136614f94d120ee086e2e792c883db0a6c14f815d0c4e0ad40bd85111b9e07b40fa821a83ef2214443909b111506267d585971f9103362a3862d0c663aac02e94d10bd60ffc23c833f0862111c22684ab199e37941c08f35019a06240fb8c2d03d226fa0fbc5d91e6a1ebc30f8ffb0dda44e45e58c2726b626e20c4cb311656426c46940cd9e6a0e04066818911a6136484d8b39130a2d440fb8b5c89b32cdc5ab8b4b130207de22a814726cd06261c08ccf073e07dc0c484d917ea426c5f944d9870213642ec87ef054e4d846ee8c51174609a4072815d18da373a26cc9db213627620c4cf350312136415382350bb21ebc30f91330e2a1bb4832916527fa47ac31f93e10efa4cb4069944d015a178c0e490d30ffa163426644d99352426c4d341898bb23cd406b8e910c3e1b2482d86ad0f821bb439185bb0b6208d431d824b082206248f88455028e20c48e8812683ef3cd40fb8bf9046a449482d41f78bb23cd40f489f519fe27ca0f4c5d901ae1b2482d87230b7608d42088bdf08aa3022066cf35014603340f48a5112d229d45328455028e367a0f4c1e92136298451e80ef12c907a652f8a3b12c603be06b8de6819b234c50e909b1441028e2eb85d9142d01763168d7a801f18b40078d7b01de12ec255829f00ba15cc14d80cd0146280437e853109b207dc0f48c1b17c227240a3863883ef30740fb8be483d314c426c928b12f5028e066800f01de12ec255829f03d201742b983ff053645ec53e80a2918315b463547a78b9e08f499a40a3940225ec0518c8520b21e9c39a88c1120129f63138631215a3b1411e90de918307dc9678be483ef2304a898522819b0a7c31994d1001e03bc25d81e90be6017414d8631063e07dc28285cf07760f148b48089019a49944cf40cd8b9e0ffc6758cc90886039406649d18ada29f20fbc00f063e189c319829f29a218b431881f71e45267e14692c885fb18cc313862d0c620c7c83881f70789044e1539136801f044c0f485f307fe0a7c14d86270c5a267c6678e15021a113487b82fd067e003c28c827b0c120a324cfc11301de12ec255829f03d201742b983ff053618cc3168de513a2267c6ee89d38be6189c1cb92772782442a4e8c6331bca0a7c0f481130c62534483b84e71ada33ac19480890789267e0ae80e5051a2dcc4bd8f2d1e8a0464781497b933e26c44bd89d316862742675ce551d412d0e11a8b4298db1ccc6b189fc98b318cc3188c418e6642441e24b438bba544c8438be101ae267a460cb112a262d12089c0ef0976017408984768f7b309c2c58c288dfb2744051cc6d1686035c05146399712148e64089d3251631ba26ccb2316222d145a182a70f79044e319829f00ba15cc1ff829b0c6213640128023003e13a4a6881131ac24fb4303850500d207c444c89111202089473344d9853e017407280ef0c66499422981e90be615cc1ff829b0c4e18b431884d9158e3a8466492c9019a181c07e848f0a46060c0fb84f7078615b44698c1f17d2480c64445238c62141c183829f0ada234c44389330f6623e226cc633053e49940f485f307fe006c0c8811309b2173c96483970c0e0ca4a4944d981de12ec0f4857320ee248c1f3891081df07a42f983ff0c660a7c31386311a0e124466794eb1a920bec077846d21e63b14291917c81df03bc1ff8633092207a414f8d07199e3524a75829b09b23164146827489b30ffc3198491053e341c6678d4905f6189c31884d91d8a45b4291c191158d13661ff863309220a7c6838ccf1a920bec2f9829b0c620cfca88828d2821132667593fc84ab189c291827e81df07a43198d07053e385487b8ccf0be60a6c10a827b07fe12446a482fb29d6139c077833e83d307a4229805d053e0a6c12a86391182132415282a71336538c06b92471cd211ac072815d28da0a0c76944c98c6618b426481410dfa12ec26c49899936051c4ef46fd89920a6c14f946d0992230431c829b053e01740f4825507fe11e431986fd028e2624a1d80fd092612ac3f7887493130a7c31c88750dca1c3438187c7291e496a37ec23508f223943f784ab1a0e03f4a2086fd0e06413437987c7048a4f9492d83d90dbd132614d829f00ba07a412a88c1046a18e422983ff08f218cc15e870d0e2641b43728735048a50ec07e93ff092612ac264898901ae27bc3f789929313326c3f78ba0918326244604b89a88a34424c4c29b053e01740f4825508a62e244c488d6971307a45c4846b11a92e2614f829b02ba233c14f887303d2)))) (q (q (ReplayFast.packedGroup 6 0x4eb414d80cd053e003c2ed85ef0242184c0f68ec913da27a44c9860512c107b607585f30536033414f800f0bb617bc0908c99192a2e843028a5c824304845ae89ef1812326c9d686191d9104860778f910242186446c8b1e824304844df8b311a1e30b2090c121130a4a6c4ef4121828e2bac3d6845729c503ae14d829f001e048407581ec83ff06d42fc41ed83da44940ff41ed963e2d4430c86fc81d7048431983ff01d6124c25580cd05360a7c00781ed04aa114ca3689490baa4fd46cf42559ab6033c46b81ffa4aa23f20fac619054a1eb20f6c4ab13ee32e45b28c431822051c2ec82350c32367c093c45326de356a090c0eb019a0a6c0078121024e24340f683ff11f6468c46a41ed8c2618cc1ff84930956033414d829f001e07d415381ed0b4617648308b5b1b0e260a0f6c613128e1b1c3b792cf1111049e309863307fe124c066829b053e003c7c886a3209a049c0a2c7ef179d049e14f800f019a12ac09388fb1f22184c153932d11123e440a3859703fd049e7c886130d46413464c8b5b180e4d6c4f64123a09a1fba090c6130c660ffc07584930956003c2ea85dd0d8e049c14d8121028a048c22b8902828b048414d88eb001e05140678d5b08a646aa0a2c1210536231411a8613001e416a093cd1d2401048e14d89070243048431983ff01d6124c255800f11860a9c3b641218c660ffc07584930956003c3b6923f054e04842a08a3882430ffc31980eb0926003c25585d50c261b1c3cf876d0bba431c94d82a7024243c44784121854e23b2075c29b053e003c1ff80fd199e07b425580eb024e175409086130d8e1dbc3e081230e6a05149538453247e11346ad8bd50676095422b8533180509562998bf2828b543c4bb92cf08a6115c6ad8b128247003c09385d505360a7c090861303da12ac07586c70f820514091950f2356114c22b8d5b164905164db91ab08a6115c6ad89b282470484093800f0c261774a3a829b001e033414f8ccf03da03ac09381210956048c2ea86130d8e1f048b085dd07fe11346ad92c51826115c19d87bc8247184c5e482351d9246ac9668c24824323f409385d5053e07b408680b3091e03ac2558ccf01fa033414d800f0c32048461c8b310246114ca368d9e8247212c61c89bf0baa1b243588d5b185a53cc9c0942b24f23aec78881451d19048600781270baa0a7c30c86c70ede07b407584ab02422d744c292cf08a6115c6ad8b508243186409385d5053e07b4255829b001e0484229946d1b3e2522090c619001e0a7c0939065030617543d7913301fa50ec1518cfb037e08d470a80eb199e0ffc2268d5b024627bc09089df08ae095495f41238baa1b24358829f1d922624091935500ea08740fd4127853e07b407584ab01fa033414d800f024e27dc65c8b65188630440a385d90c32367c36484530d62356ca158ca2824f0a7c0f680eb095603f4066829b001e049a39ac2a70c261ebc3be91330b624fea093c6130ffa356c22981f5024e1cd45974127824e2d6c4c192cf028e1dd2093c2a70c26176409341f5980e2f3c4d58b1d028e07d23fec6131f221b1c35187af0d921f0482691330d621ff46038bcf13562c7496d8bf68ffb1fbc15390a927f51fbea779165165d07b614f8ccf01fa033414d800f07fe112c0f684650fde03bc39a80ef0c262c7437e8b4e81df27dc5b28c111946186407747ef87fe0a7c667844b03da119414d815d08a6033400791ab28da0a3407291251da51cd62ec86130f5e44cc48693fd11f507b6319829f199e43cc0f683ff08a2033414d8735051a18e239ac29f1c29020e05080828d5b260c8d589848c73189c63f45a98b522ddc734943a8b5316a43aa9441188516a66088bcf257626aa2c6d1ab24f22de217ec2a528e507b61ff863309220a7c667845124ee0ffc14f8ccf08a2112c0f6836905f907b614d829f019a0a1c1ff863309220e7c0758ccf08962fac23b412790d250ea090c2a7054a266a066c29f019a044e2f583ff27fe12ec2358d0a819b18b4319829f019a545c007829b022604845868977163e2c4c58b86131d22051c38682c1044a2842090c29b053e003c06681130c5a18cca8b8877024e2fe42ec829f0c5a18cca8b800f0c261b2439a861f0d661c5414d8bc517e2051c1ff90db16da03940ae82851da604840f680fd08a6274c6f241278226049c5e183e51791049e316811310ee176409386c90e4649fc2c68be5061635ec5ec458d8bb2187c38a81472296224a093c0d70d5a184c2da8bed181209140a3927b0756049a089c62d0c6618c408941eda59e322c8fb41c9983a0c2c60a4113aa2e0724439861903da044c2c68e910e1a16a45a28b3907c22d722d4d29d27c1163630c8b5116920a9c0a393e10f5a1c3438585a30b521b947fd906119164fea089d3690b1a2d2c5a88113142d163630c85d71d221c343e0858d16ae4e9c5ae458d828e53749f08225144107b65918b2907c235ec59041c9aa2e07220f4c9af08aa26da0e4c479046a176430c81c91d9216320e4c87f046a176430c90650f5e187c82d87ef1ff644cc38a80d31eb648c42f18879054e18f431f858b039103362f5800f053e0a6c3168631019a5384304940708a63cd40f481ed0c721bf43f7d065030645f237ece910e1a21cc46788d703ee231231cc8cb0bb216366f3861f0e2a) (ReplayFast.packedGroup 6 0x8e458a861700322c5c0e385d5026e1a8c8b883e507ce43ec5888b0f249a2c6209bc29f026d08e614f81c7001e08e406b89a30c2e25642a08fe50ada26a212cc56f256108e614d88eb038e0a7c4d0801917e2051c51a8541236a452a0e3c29f019e18cc2298d310032071c1428b12838f115c4d280d7162d051614f814510ee18cc14d829f028a23ac12680cf003203ac47a8d31028e114c2889216828b17842ea8019001e0a7c14d8619046e071c0a294f104b20d049629059298e15cc3cf879d0e921bbc11c825d01a2035c06a8b27103e2c8c1f891bd249a46cc17684e51655096614d829f0032071c0a294f10bc2531c11c80d716520f9c5904239853e0a6c4dd41458032003c14d829f038e18642f080cf0c66155c9628573028a0fdc12d8258828b09346128c23136608e40a245578c660a6c2ea84531a62155c3cf94971485155e363856d185108e69dc84ad0471096e2f090590f3e1b94126825b0a2251ca12dc0ff120909664d98d4b1361071e11b85e103a20a9412d8ff51d061e7c3ce91b70dca1bbc3498ff304b2446c0b394c7038d096e15282370c32178406785d500320a7c31981d108a634c412d906d0dca1b1c7f994730d5a341415e8de10e1e1c2c3dd86f30d26096488d8167038e155c329840b0de206ac94c88ca8de3003c37880ff14b51bc614f895e8d5b0a9412d86e528e617d408c8aae84b70a9411b86190bc21754378870d0f3e45e412c825b057617e4299859b10d2429a31cc0cf1aae07b2302c5e1054a08dc3d0824523261b8c376906d0dde44cc3d4870d262645e429990a68b5315b474845a3844a18fa2c6c2bd15e22c2228cc59b2325124e1538225226e18fc7ad88d10203422438640e98046007c07440cd8b9e489a00cc0cd0032114c08041f58be607d2244c33f22690c262b6905a852b03fc06b8c3a850f45ec99a425581fe4cfc8b2414382861ae211cc0ff20bd07d62269417042a2e12093cac7024d051661a8b31185a4e040774143a1d21eea093c5f3219e53b2090c3f724e214649e441018c6618b426e40f1925a035c46640eb850a230a00cc0190c6618b426e80cd853e18cc31386312385006625f800f053e11ac2348463019a03ac0788121024e177482c879f0f52220443f88770f961f2443d82870dca1d2438a80ef237a036411a82a720c62e2431f8101061202b400c412793ca07b44ee80ef13550486309898312ee17749629059054e1ea47fe87150b2618fa078c0eb019a11ac231800f053e074407888cd1186235415380ff20be12c42ee82a70fa22e240fa90591ffa050c3cf86e527f60a5c11c8555215503c607881ed01ae0a1426480ff125903c6078893525fa23c2078d247127e23ec80b823501fe1d1c89993fa81d7118c23580eb11ae24dc06b924712a903ae14f898508d60a7c231800f13be22040758295135503ae07780eb03d903be891901681d748c492340198526058c00c40cd88c611ac007829f0536033443c8463166203ac9448c2c81d711ac62140cd85360a7c0e888c5121a21e43098f910bba24143eb890311d603fc1f880d70822345c3a3874f1ff6415435986ed090e12248398d0125fe0e9c01a80a101e1003e14f829b001e033407584bb01de049c229862d0c66048448786131f221a8c82691ab0289049e319862d09a503be075812708a618b4319812127fe03f414f800f01de09540fa912509920a1212ac0ef024e114c0078254850f222c43984c910ed095690681f5a356235a077c29f019a18b431980eb0242049c23493ff199e12ec14d800f07fe03bc0fa85f31a9243cc1468ccf1c2a18e20fac0e5056a0a1c9db8efd03db24d444480d711a9049e31686331d5603aa090c463222e355a075c29b053e033400783ff0c6603ac2ed85f3056a04840f684930c260954093858d03ea168c9c189868b47468c8d541f58c26175415a90b703ea43c49ed458d8baa46ac22d858d03ea0aa41538af88b1b43c44bc412789260a6c14f800f019a03ac2f9812103da17542ed812723562c3457d845305561df46ad84ab1fcd049e30983ff0c66049c9c18b6684ab124c14d829f001e033407585f3024207b42ed858d09260a6c14f800f019a03ac2f981ed0bde09522c6c6330c260ffc093938316e1124e14d829f001e033407585f3024207b42ed849316ba049c604449381d617cc14d829f0c660ffc00780cd024207b49df8492824f186411a81271cc9124e2ea82b5092626140fa8b30892716345e88493171516362ea82b503ea26b44cd84938c324e0a0fad285050e36d20f6c1ed13ee32e45b28c4318222efc0a385d903e907b64a393b70c260ad40f68493121a184c94286048927260c9428b2e83db0a1c6d9412181d617cc2f785db019a0a6c14f800f03da04847c884930b1a1ab42d185a88d5b26f4302c9ab1a6e26622d4c6130b52115c57545a99b1e26ca2c6c6130c661b1c3d7870d226616342d1877d0956341c07e85a928762bac22b8bc48b47184c9db93c515d5163630986c70e1a4a140fb93b7278a1632249c6131f22124c2d19285276e4f148d545a393061ab422b897c89272cbc8d58457164907b614d829f001e033407585db0bde17cc09081ed16b609565ab8b1720ce2c120f6c0eb0be60a6c066829f001e176c2f781210c264eb40f689a51d922fc20f6c0eb0be6)) (q (ReplayFast.packedGroup 6 0x4440a282350c32032400c800f22ca1b8c82a913303fe07dc12d91ef232616bc6d280ff20b633d42438559196d096e29f814883ef459437687a903ed07fe08880c9028a052400c829f03fe096c8f789ee83ff0444064814522ca1bb43d4814903ef116c97a414982220514064800f053e18cc0a481ff057a07dc878887a83ef4594836870d0dd61ac40fb94df18b618cc87842bd822203240a281ff22ca1bac3588149001e0a7c15f94df05790afe0648111029207fc14f9281028a18148b286ed0f52270c4c7829313b213244af42bda5024594836870d13aa07dc64941ff801e0a6c14f814902220514064863303fe43c447f41ffa5024594371913320aa08d430c905b184626cc07f81fe829304440a280c90032003c14f829b0c6607440a48c15185e26dc42390f101fe30941f89165052a1b8c37590550d621c8c6748483024a104c1e880a119b1052600c8111028a032400791650dda1ea40a482bd01fe315c3028ba9052632942648a66857b0444064814522ca1bb43d48019053e27143028993052627a4264896082930444064814522ca1b8c8998019053e4ff415e814913dd0af608880c9028a45943719133046a0bf400c800f18ae36945d49193052648220a4c111019205148b286e3226608d49fe86eb0d62415430c80190c66416c092807518c243c40a483a719d2326a0a4c111019205148b286e322664ff400c829f0c6643c429186330c620c7c1e241458292044400c8145001e2fec30b80c90c6643c45ec853f0e5609762ea91848293044400c8145001e2fec30b829f134a03243188bf1248e2f540a48549180628e42ef872b2079052639585d50d4641343a5824b24fe060c6954145801e0a7c08880c9028a09740a4845717de268430b8147057a2db42f08233244a146482d42bd84ba0a7c0a280c90222052422b89a1057a2fcc2ef8a350a76089415f42bd828a0324088801904ba05241498bd482930a7c92389a1028e052212ec1450222032414d92811789051614d814511d508e62738e0e828b0a7c43b81110192051c0a2814982920b046b9870d0b6244aa0a4c59d24190516319845b21e223b209bd3db17bd04460668019001e0a6c06488c3119a233c46280ff23ee1ac438981f711ad033614f887281930334064800f053e04dc08880f112fd04de06480cd1195044600c80c9119e04dc2fa829b1e62231412e88d6819b189c319829f001e0064067814501920fdc213922f22c60cac0669379160a2bf41f08afe81930514067800f053e0a6c3198627019205241fb8427245e0cac46d80cd958e43e46648111019907fe14c823903fe12120a4c29b0192052448142398ab230a20ffc4ad1859052614d800f053e032406b89b507e20064a788137046a18643188149030607fc29885fd0f3e1d248de83070ee2139c4dd9257137107fe283916d0a020c1c4dc84df0bbe16f20a4c29b053e032406b801929e204dc83189be8193052406b80190c66033c0649379026e05142ea82bd1ba21e7c0ff84d9174107fe31880c9026e18640078633019e4de415e906503060bb40a485d51ba21e7c06b94dd047203fc64685df03fe296a15ec14901ae006414f8633019e03249bc8137028a0af40c186970dda41b43d4870d095e13640fb912489b3006452e8293192a13262ef853b0bf112be06b8ba1144e11ee0a3914a857b18c406482bd05db15248b642bd8292035c06780c90c664de415e856d14c214ec64e42bd8c664de400c856d14c215b415e870f22e217e42ef8c9c857b452c2b68147192d0a4e2a482ec82cb3dac7d981a71f1105260678019053e18cc0a484531a6205944f7845713bd0596067863308a634c409b800f053e0a9c0b284570cc2257c14984ad13a90a4e1538e0923221f1c38a81b50c7d05962ee8137054e006414f80c9046a05142ea899312c2059458485310a760bb44f441658c321e7c3ce86e50d8e3fec149863d0aaa27aa0a4c137046a18642ea8019001e0a7c0e88149057a1fe44f782a70bba2e24a898d111ffa12c4831879f0f521b94363847b0e2a0a4c0b285510c7e02b485542bd853e003c00c8137029203240a2825d13360af42fe90590a62177c4f982ed8c4e18c48bd90ad09ce4f2a15ec29f026e003c00c814904ba18642ea879f0f521b1c38a921f053e006414d946c82931fd43fb89e113ce2e24a8984af0992052405b90bb02090976256951284b715144b04259a87e0af211cc61929ba419430f8cfb043a060c35981bf03f601d467640c9819e17d400c86330192114c6988b7281930a7c0648239026e08d430c8145019e003c3198627110221d443d825910fe096c7ad84e710de3fdc2a2879f24861d240c191bd060e1dc212dc3f10a72495c443425987ee109c9179163065621f45638ec5110a096444340c9819e051409b86190472035c007825b028e0a6c00c829f02ba17d4319862704ba0bb4273828d1e8a11dc1fb922f24e23c140648f2101fe4f4c47142ed819e3d5c8b1828587c2249212ecb89019e41d43d4871507c224ac8b184d884b718cc313891311ba48bc8b183f7084e24441958ac71d8a245c12c8918847304dc00c800f053e24e444180ff099225220e3c56d1fc904de0078633038e033c09b8d3108ca096c1fb8239084d096e30b88f2847323b429f8fe50ae60c944774137801e) (q (ReplayFast.packedGroup 6 0x4a8a4d7c6971b1618fa4d6c5731ea926ae0d0940a934f343493649a588024df22cdcc5d07ca312a2c8c59b0b224b7a4cdc4ab13352686231918c9337127c23184d293330a7c4c7c08b095204ea3a2c2ab1ff644cc3a284ab28e603f48e943d78c8e054c1eb498982a6535a09bc13716f604dc60c8bc0826f04dc15293db1725261e0bf81ce93072afc24c8982930b230c5eb8b69161e0fe424c93829307230c5428abf07f24e0a3acc759090d26064c083a307423ab24c0cfcd07563ac24bfc115027925f608a94848f1707042c0877f0f164cca47bc29f11ed25ee1118cd4861308cc184497990f6035c46342bb857606fc10e90e092ef230c7f249619bb216bc96249598afa499a4a5cbd517b924c61c6931491ef15f4045820291b7115c7f248d98bbe45fa461c6150c26319a437c32b2206109a423c499060519661128658862f0c5c37b4831aa0604c407080e5018241e23fec1a127250ba6174830c8ff308cc06791928feb16ac2d98dde8fdf191c14e91188faf40b412747cb8ae63f923e4cee91bfe06a477147bd8932355233bc677023e37ba3d0c3c906611dbe299876e8efb15ec17f4775897643ca3b7c5df0ada160466a4111846604423b6c29f011615f4102475d853e15ec9d9475794da51e23a3c49f21e11cd620e93ba89cb138c272472b836638aa389c04b266d1c2e2ef85e114551bf66328e571cb51bc61f383e517a51b2611b823516091ab62bc8325094a469a330c18320e1091693d82450b6a16ec6ae40cb81964c92239c54d064211cc30486290c5635e2329c5c10b8611cc692460fa7621064834460589d605c428045558aaa3af22cec5950b3e3f022acccd32222128412445578abe3ec22aace89023e046473f455180fa001a2a2c21500ed14e60e98e94877f003c10240119d3200441df426d84da44f2291c5f3089a44d42e485d109b114661fe842689b34d1432f44c980de2df225bc20f0401101e30d85d3080b101c2028026895f282c1118a468927125c3218eaa8907190c950448187ba01da218c4e10b0212021e1c3b719bd0e9e2ef8da885fb176406b9196857f15343074293a3560d7491f427d86da147c13e425b88b2115c560425987fe112a0f4d00f000d05260a48134839340bc3dd4149a21a41fa091ccbb283d04866fb8da1289d03be8ba81bc819b420c0118d84810717142e7852a80bb38742e68d2e803303f412c400f853e032402e88890032032402e89470192017447d805d0192003c49f80cd01de03fc0a380c90292017607780cd0242006414f829b0c6618b4149808300ba048c0e488f10c5a0a6c14f80190242033407786330526020c02e81230392051c07f94c5126d07260a3829501ae051c0ae80e51da6035c0a3889311ee35ec47684550a7a1d5c8fa412381de0a7c316863302420a4c43788770926222a02ec00f053e22043168633053e0484149800f125a020c077800f00320a7c09080cd0536035c0a3862d0c660a4c0ae80e51da6017409184551db2181c76d893b0a7a2272091c0d7028e2f5c78e8c5a8107003c00c829f024203bc06681d1127218b4319829311ea220c49780ff07e2035c14a935b0dc61bac82a91330d621c8c674848327fa340420983d1074a00dc04184b70eca19ba077c0cd0242032400c800f053e0a6c319862d0c6203bc5e48c2f136e30dc07f8293184a35ec9ad80d707e21b8c37590550d621c8c6748d0108260e0403a830707860722077c0ef001e0a6c48240ef8c660a6c06480ef024630ac87883e7182d048e316863305360a7c09080ef0526240a077c01905360a7c066862d01de048c475825b1af607a212dc0ff052a4d6c26193710dc5048e20480c90032003c14f829b179e26f407f825b1b6e048c3ae40ef85360a7c06688eb245203ba11cd00b202d033614d88c50242006411c80cc85270a4ca7042398472223a15ec8c7119e11544654239844a08e2149c3f708ce4dac965843119ee302a11cc8c3119e23440a382c10e163fec9d388d683e30bcc9e0414588ce20e2090c0c90032003c09081f116b62d540a284ad16c90516064812103e22c740a2800f16aa03fc14d8b2f00322d6c0a38239207e365211ccb1d165e0a9c5b241f18032032414f800f0242051414d863103e22f3c61980ff047253bc615825b1b6e1d74826874b25fe405c0c182ed1825096e9da8c4284730a6c064812103e22f3c0a2800f186603fc00c8c370bde310c12d8573184208e48b1425b85362f3c30c85d919f61b243d787271dae34642af8c3e83e3051400780c9024224fc47d80ff0032251c0a38149a98a2552090c5ef0c5a07c4149825b028a052414f829b0c66189c31682bd0242033c06b936b12050486077890308ce4dac96594e12942048467b804b017e441c01342bd82920514149825b00320a7c14d82bd22ca03fc37186eb22661ac49fe946d20e50af60a2825b003218cc06780d726d624bc31980cf26d6096c0a280d70c5a4da41f389128527006431688f526d20f9c476425b8c5a4da4463801903ff0f9c46741f188a652620a4c00f0536241414d8019053e18b4007814502ba4da43188939113a051c2a3917d29c207c407280f701e20f020a2c019053e220c0a28293053e05220fbc45510f505261f3887a828b0a7c06488890c5a0a6c2f78b7e822317848c940c98292) (ReplayFast.packedGroup 6 0x2bec46985831671260e4618a971b562dea360c53f15de230c2cd8647161a178496284530baa14fc57788c30f5e3fec17e849f0d82234c59c938925f51b0617e853f11862bbc9c2459b8a7e14c417e8a7d161a166c63083e5189d166e29f853105fa29f4577859b13062aec56292f91581166e29f88c30a620bf40d08a7d0baa2bbc3d791330b361b045ec8bd325f22612586c53f155d2bee46185d50f5e4e0c7fd8b2124b62ce257ccaf9157615bc5624af98ae215dc6254a858afa2dd253ec4e7136d12de9cc8209250e12da1a8c35106960d547294a4f88c6262217ec4e705fa14c4509853f118638b40c181a10baa15045118a4f23124a6217ec2fd0a7e150452542fd94fa0bf429f8aef0342230c2ea86c70e1a23749ce88ff04464e3c48e4961808e335a4a5ca8512c10bf653e845915de14c417e8aaf15f2284c76e894a95f3116446185d5204d2abe0d0934c92972d348b6856b0c5218bc2bc8307053a116446184530baa187c35186ed0e061d2c8f080cf267203f48298abd0bea314ca4d894a85fb29f40d08531142611642ea8aaf03060bf4577c56d0aea2b1217ec8c305fa187c6af898a955f116446185d5169a45b4183856b0c3e1a8c376874b12f2478253ecaaf0306068429f8a7d15de234c59c857123552bbe0c181a11bda4d32557c531169a45b42b5853f060e230c4b04a858b66103a53eca971bda2a12537c3ff26f929b618d9316949b186430a8aaa946b0a7c6b34a1d86325352294c20f0a5123062b988c0942f009c6649344936b15044da49e78a66098a4e9c40314cd270e18d89d2936f0c94a6a49b383062672356c4a70a6215e4356949301ba2be24d8d0f709d650024b4c4a30c8e412a32fccc524ee26c2203c56d0aea2bba131c56d0ae6320a0d0c2630342127c29885f321e20fdc231949d09da38746bf84e706363a849e9810300ee270c13389b2834315040d0865e850f0e5c66241a184c614c44f389b7034213f42ae9394834326dc4f384e70be214c450e82870342114c19d840301f211320d0c5f113ce26dc856804d062a2b1c273853104c617d40d0828d143a45ec203855d060e49340c189690cf60e6c1b1807704ce44524b4d3d320660fbc25189691a221e7c3a4840f142e418c51a4a1da15a013453641a193ce26dc856804d0aba07140d090ac93cf14c48b68b4d0c4626dc70581a1862a2b1c27385f10a620cec26c81a12229274606093ba936f14fc44b42638a82098c32f49b58a662872295c0250a55267628185070b9a411243dc5410a66279c53747258af60a1a32fc533114116be96291ab14f914ae011801f212a15ec5574529841207f2276c53f149909be2a089d084c7098c2f88531067614a2131c26304de14c42738e2d032215eca0a83f727a63a8427f8325073601dc2f88219042a14aa137c2630a62139c71681910af613fc8bd85f5147211dc5b984ed0cf60c6432f426389ce17c4298826319ca425413783f70b5e13f4026947127a618144da45af8a6213fc311862f136d09be13181831426139c2f885f50a622dcc13791150342064c02685ae85870b0c4ce426f84c603dc2fa847716e619ec84a81831426139c2f8853104de21ec27e804d0e4a4d3c9e99399087e26fe10c827e90f714c42d7cb0f09fd09be13180f70bea11dc5b9867b212a339427385f10a6209bc27e804d269e4f4c084843f170909be13184e70a62535427f86310c5e15ac07b85f508ee2dcc33d8ce5142617c42ea8f350d46413413785af07de174421f827b022a0684588819313ee39dc29f887a8b5f060c9758ec484df1754351904d03064bac87b426389ce14c42808b4d0c46098c18d92710476274a131c5310be2098c0d1911484c7139c29885010af22d34a1385f516e611dc19e832d008e09bc27385310a02188c9e18b4d060e18c4317856b2356098c87b897f15f5098e13195091e6a4e6496285af041a2c32137c4e70a6214043118579169a17c42fa8b73060e15ac4df82190a5609bc76290f707de32c46ec8b11925e244c1f0891e937f14c45a684e70a0215e419e832d008e49dc31194270bea2dcc23b9321278618c43178629039e2c4476281a3273226fc248820d1b3225fc16f815523352c4621f9416961f15ac98e49d389ce0cac4e94b0da3563a5c6ec8ade95f715044b44a2188d24a4a4b4ca2114ca25a43d98a409487006c1958a4315f314c4a0a84ff0b9a171c2e089b695e3299c07049d993b201da575c0dd1d012afea74857123052abe29890df199213fa53eccfd0b62177c376824316bd29d607c827e94db17c40c986052181299e2f9941c94bb22140a3894294b72b1c87c4a518be60fdc2114a278b9e289a521c5310a0e14041958cc89423173c5084a3981ee42442834a278b824b22508d34f0a011486274848889db17c41968d3308ee519c276833d0a42111a500c095294a0dfa1bdc55d06f527de06b91d693df05fc0fe49ed892e18d24f3c45714bd278624c8e7093bf0fdc23284248847174c312842293b7186c1fc85d293b3461c8a649d5807a109a4e9c3fd27a527260078202938b09d413b843723b514862928521279209cc87b84bc9387108c7b1912d038a4f4a4dfc5f104ee09d422191da937b116446349b98b9a10fca0549b7a0d2109a4dad5010ff9148e07c85229367540429549b18976)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2b2a695c54f0a0534a632389ec9a4b15b49774d2388b246f2553c5750ae62a9a68fc1b11ef922ee2b688ba956f25fc0228090895f2adc2574d1d9fca236460646338d0218ca68bd0eb06f918ce3198631213a0f12688c93f070624a203ec96714b201f45054d0f928a250c37c88e499fb3d4471481a71c6d2ade1128ab6980b15d467e4c0386322e225f9cc030df23012557c045155d2db65f98bf50df22db2686c3f10f2d18f67f2863d22fd2ade1108ab69a1717543c84d05819e146237cd4970df24cc267fc3e510f933f61108cd4940715d42b98a0297072e0c4bf4ced8aea4d02675c5811629338e7428ec7000d30d6a8184dc922330d44884cd995c60f1223ec02f08f932e60f48ee09947236491f894e9937480467c8c998bbe253a64bd34b23b918f62ef85e10c7932567f28c9388b625225c1c04701210a961528f4d17053236a3f8e0698db31b44444091812225fa61ccc8d0b0648d2604c61b22510a966048c39054a2eda646d22119411e6e309879a991715d456f44498976112263fd4e327720a9c1548b6c94873fc45214c6d928e051c4864c6b8c8618324f6c61b13d9319e52e89088d83184c3604c6582460f72630d0af097a11421b4c5c50ba2112c1b48450985710fc13d45578aae4342613cc2b184d317e81c8655272d316e6318c598b1e38ba2aac5551bd519de33b8e12989b0d646f54885832a22124d2cfa1134a009a621d40d1b5e3c3261fcdfb034e37f261ec2c900ed30ee1f383e314a930de210862f0a09290e62683e518bd244648883e5122915562aa81a9148530d61f383e3124530a66148e22985f127c8194c2d9c520d14713450b8a1614342878fd88a173e142858f8e98570d7c1a98e2698530d347c2472b8e56451c70d81ad1ec11cae7be872b1ea5309e71583571f29157e7a78e9b03ae3dd22abc557035a157a2abcf9f0aae3eda612ce2b1f2a0d1c7cb4c23a402299237ec02d0056001a1a8c3510df9308632b83430cd50d56610836106aa3902610ce4906ae3f42608cc111e1516762ce8fef0b2e3efa60dca59070629aa60cc1c11629305e2a390be982b15f48e14c11a2ba4672605cfd91f1e143c7f042e585ca082c1704c0788d2197a5fdc61b093a359a52dccc914b52fe619580df0f792616192898496fb1be42fc4519a34a0c942528579078a011428c94cb011912561fc8b7d05ea12525fbc5df0bba1ab25f8c5dd11ad2fae2b98b9a97c34ff4a8a916497bf15d48bf4bdd89be49225eccb8d08b62e625ebc97101ae2b6a5e8c30b11852f3e9c8917e9797469419294cb032214625e4c7331c452a562a48a94978b13842c59356978315b49834bbf8bea153a2afce451c96157c7184bbd8156016a5d4c54f22f52e8e30a92b4971715b48bf4b898af245aca49474d85561d325bec3f927b9239e5be88e716fa03242f0890b0bf21e743d48ffb0e2a254c92d938f0b2648fa5bec0c916fa15b44744b858ada48fa474d23f11d12dfe91f8ba696fb03245bdc6150ada47125bcc8cb08ae233a5bbc5d516eb15b49954b7189ce49c25b3c4fb1ab12d963b6820711ed2d46324877c838f18540e34b4f8c2a47125a5c0df01ba33225a4c1ad1f552d1e6ac93ed0d312d0e1a38e48965f4a74439452189ce1482596c5d929a5124e2358492874f15b41d3425f814e097a29dc56d0a752cae50e8d22964315245a344b78a9212da4e8c41913a11ff627787fc8ca715343294b1f80464f7a58ec625165928762748a1c963317646e84b17882e427a58ac6151d1d0c0601183009627151c91d4b0f8ade43fa56cc21d20212af6056872e80b302a402c453b8a7648fa21cc61920c9096e21c8abd04b6116c56c4b0d9206116447f4afb8112012c1e247f581923f943fa931a93c30e5c4f042f98ba60be420c925095df03248bf4ac188b224da54bc33d0a5d29be30d8a6e94573cd47f2440180460cf420049e78b061e343e094330b4126d619d85ef07ee4d6469e466182a6128c66b80bd2909032e31786230ba64ec406540c993ce14cc2a08661034228ac0d086610192493446f81a10cc20f9447249b388d22a5a330c0c90cc214c454a46618a62032429985411582279c0d08a770c2a26d44d98660958315b453b924d14ad279e2a08533019214c456088a08cc31784064853110f62bbc6f6866113cd2bbe43d92c495d718a431681fc958b129c878410b82164ffa560c46915770cec93a4aaf83e60242551c0d71a3e3b2254bc3ff09764a7a4d9c321145629dc30a85d50c3e49e411986ed08a626cc1214a958676139c99384b694fb2a545514a439d7e30f47458f1e947b08dc7ff4a138c32185451e49858b9a2bac664498387e24072360c6152722115c65b46ad993e115c65a463d9766115c5d1440188024e5a2cdc2ab12d513b63098615177912de2f790c08193032427642fd864a1ab209bc29f0af604da137c0d7201904de3b68205010a504a064c1370a7e0bf429880c9094e139c2bd917b148638b4a0a8183262e284ca348aae819304dc0648137142614c42738e2d03060bf453e853f118606842ea859b25321bb430f826f0a6204dc2738e2d0306284c94c86e31ff614fc2f082fd0af629f447682ab0c7a15fc25b459b91862e4457e8b8d16d215bc83241378d8214fc17e81a10b36127c57788c30baa0fdc09b89832706) (ReplayFast.packedGroup 6 0x45b48bd858f034a26b44608c3919aa3dcc0d38f9c935b17842fb87a50e121e7c3a491bd132231cc9988c74932317849d0440f819215ec666840f118226441768b10932317d42a7858f18720dbc66a8e5f03663dc2207c307019217dc3cf90990e9215ec0b2829f081e46f42db899118ea31e49c6941926ed264665893a0931b171c03b87711c5a0a8c6669313038a451466586508eab262c2bd8165053e21bc2f080c90baa12745fd85f90f3e45c483686e5131a239c79a8991135a27b48b280cf19e203f43aa86a30ada272a4f6cbd505da2fcc22b8b6c939f15ec6648085284927365f48be50df20f9c5f382ed17a526b643780c902ca262c24e829f17f615ec47389911e6a17842fc879f0dca462c0678cf101fa26b43aa903d298e272e2b98c88935b3cd44cad03d298e264e2b98be893230a7c16e820503fa427410782dd05b644824c6c165093a186c2bd903311cd262e43785e120a2262c2fa886f28c24b4c52692789317059447381530c8e0a742fa828905c925d6229898892df0c8453849578556508a46dc0d71163404c8f485f68f7b16cc7f2416582ca032445888db0f7a13b44ae88e70192255c4b58a0f15fe234c064896b12de2a04a178b0a92df0a6c2bd8d2916060e0c4b79047160d25be2bd82ed07c62bf24b5c0d704b9255e276895d019217544cb8975131a255c4b7896b0d4645fc0c392aa92df239c14d857b1a5226441c1896f208e26524b7c57b05da0f8c4c548db916225740b288db17420f945ca495d8ada2faa46dc95d116203244b78b0516c6236a4b7c0d72516097430a8bb492bb22c44c683e5132522c60b280c90baa17842fc9171116223049c886a2916303242f085f90f3e41b4437943d12ba21bc06485e10bf21e7c836943d22e2175445892c712c922c643780c90bc217e43cf906d287a239c458864722e208cc2ea92e712de25c414d857b13da3d544f1496f81922d3a458c0c90bc2059445888c1179d22c606485e10bf21e7c836886f287a22c44aec56d0ae6273a458c86f019217842fc879f20da50f43d28709046622c44ae89cb139e4b9c998896f139a15ec17683e7138122c643780c90bc217e43cf906d287a45c42ea92c707ca27aa437c8d30ada03242f08b6322fd1ef65ca857316fd1dbe2b985f922e217548bf89ad1abd1c2e2fe879f0e922a1c63741c78512308a0b2ca23064229c443780c902ca2ccc1f288de82cb17843858a23064205942298d71019217e43cf906d0ede071c2f085f90f3e41b496c92d326be45fa3b7c5e10642114c6b880c911a62d4c5c5470b82ca114c511832114e221bc064870b0bf21e7c52a8a15144a41b419080c90f7a071e3b885cd25810596511832114e221bc06485f5116215ec3b885070b9a171c2e0817b1452059410e85fd0f3e2a643b78a49038e0f945cd4a4994922e623b7cb070ede234a54ccd0f15321be41f2892495330f944934a2d838e234a514c86f019217f43cf8a55142a28a4512ca25165a28b2514c0c910de17f43cf8a55142a35ec5a088a2942b0f9450a48b1819222c45144a718a922d32514d2d30baa17f43cf8a2914e2361c54f8b2d153129c65408ba311a528a64fd8ba3145922c6511832110de03242f085f70f3e1ef42f085f70f3e4b4c5388a291b0e0dd61f288b082cb0dd4144816486eb0dd4144912094e317545388d8715d22cb45674a71967e534c46947bda0da178496985d51b2a41ec8bf80cf0c2e18543de4a55943629c452a4b338baa2e645d98bb5166617e2524cb2d1769288e43780c9171a288c5ec83e50ae648fc5db4a23971a114c524886f144635fc06485e10bf21e7c83685d520f6033c6ad8d729447288c2b985e107c6230c81e4b8d90de2e3c6258b9907ce2e32625cb8f1492368462583e71af1312e1f3856d189536862f08b8f10de531c63e4b8f819221bc6d48da1171d36a62b98a4907c635e64619278966715bc6bc4a49966629226d0c57307c225da524c86f22ed288e43780c91876230c5248573144529c65968a70971f0f8c5c74d9f8bc241bc96c4bb38bbe17845d94d87830e4c72514ca8d1b0d1ef63de8a6894473f948e28a2908b6288a6cacb6313f246c450a4d8f81c2355a5c9cf6b1c8e06cc7d94b918af60812437c49f21e221bc22985f50512127c473864717220a6c6b385c9038a42442104b9190de239c323845301922e444f0c9e11ab52e469698cb117222e4a617d23f114d21be24f90f1093e239c6c5829b0af630bc69493eb0b92171c437877100d2337c338868d0409362e96980c91455361e5b18fe493c333dc4f04a41a47e3f9430c8a409aff15b42b98c4b08b631f26bdc56d0ae6249a5c9cb930baa1b1c8e287c11af62e7a5c9d1c517352e4665885d51722471436387c107c635ec5c94b91a38a0f8c5c84d7b93364bea6bcd32b0f3d35ce99e86c69ac3175436392010c2a3222637c7490baa1b1c90085b31186103c1f18c6e950f2b2c2b9857512de50b45434d5f8c32268a4a5ca031295308e84891209297252c6114d5d8b56479262ac40f1596480462a4d5988ae25226aac5f30ba6113413480768ac730e44608563174a32749ab8a609a97337ca124c5598de0f8c62a4d498a924a4a69bc46913112a8637c8aa085f3153c896839305f12b06560891c9a67228c44688a11cea224a57ccaf908b2)) (q (ReplayFast.packedGroup 6 0x177c4f98b5f12d6327a09bd2011fca16ac2da861516c64e4409b826f13e909867f285ab026d081661c845918c504de2fb879f19f235845e8939081973d4467e8e18812301fc09b8261040a139c53885491c160bb4716862f0c460c542f884e7053a4f4c56389d1019629bc0484205826e081419094f904c1103e2e68b4b1d01081603f82b304c21b042bd87f9040a0874064840f17ee30343b78d7b19a9103e0648f35081d1fe614e89691a521ce2207cd7b1fc9081609b82610d8215ec14e81fd040a0214107807f0ff21dc418a840f02062b1c03b81cd09b11fe62f985cf14ea273a360c261026e03249698f351a6e34722adcf3501924b4c68e440f86460c544374261826e098419087f908a629c420780c90ab615ec3b885cd084a39b4a12455b8d821e7c2fc8b090ab5262e2fc8987961232623fcc13704c2362c2bd94251cda34fa360cf350baa2362130c1370ff2114c13086c08edf161c2c089528d83103c3fc86c101921dba3fcc40f019228ac46086410ff24a2467f920492c3161c4fa48d9a5a61b1a458c0c91e6a1dba3adc2630ada15cc6dd8c88881f04dc3a3840f0eb604dc43ec45304c1103e064840f0af60a6c6948cb10edf35ec651440f9e6a4b4c064840f11b2253a3adc1370e8e362c14d857b1a5204dc17680c919623f94460864104c6236c2ef876f10f909866a48e0b00c504de09b845304c222c42fa898900fe0324103930b094e32ac2f98d3106560c6c06e8ac7262e33243ad82f89163098411688b091d315b49a148b184c204dc229807f0bea22c4474820713c225824bec3f70636299c4ab49618be60fdc9a984bd01f243bc4b084e70eb60cf461b832b004d25862a7833f063626724abc32b0636296a474c8b104c2127c323813708a601fc26e8209059a0b5c13a93c7293e4752130c8e904c2129c09b845300fe32ac2f98d3106560c6c06e8ac71992296c4ed862327d642449fc42618bea0984474813708a601fc2fa83f712ae05f6273817d186d255e1fb82f70a9e18bc4ce8501282a0cac5338cc891d304dc06485f511d222c42bd829b040a17d466f926091d32dcc22983d709ae0a8c2559191158122c609b8af9019248fc560486f958e26c23fcc8c1116219022adc5df0ab632123bac57b284904de09b822d1b15156e1f28cb4826f01fc09b84e70be21dd414e8d8b0af607f41028771010a1ccc3f7831b041e2b1c4ed81030ab61fe40e290f88ff30b6c16480770ef9156e28490f90ca21844338855b0c6e01cc1e392bc8fdf17c419682f3041e084c297417da1220cac18d85f109ce2b1c4ed810327f2270c0be875a8eeb04dc2738d8b0af60a6c1028cdf0ee11d6e11d94f488a3269401385d1067a11420bec5f10422083c0e78213130e05f4961843f295904de03f85f5026e1d6c14e8d8b0af607f410280850e8a0c6c563820f0a9e38b42e089cf042229d23adc5f51b1609862bd82608eab4b4c515474d8a02171c31a42f787ee34c47b182f68e734fac03b45639aae52741fb846305ef33dc5784137826e2442135c54f24c2011ca0942619a96498209bc07f0bea098417b87ef07ae09ac134854f24c204dc2b5856300fe1fbc1eb826701921c2ca5282cb14811c2e0a984a30cc225f237cc0f90ac50bde17b86f9196215ac0648c9a8df317d41308d2b0b820bdc3178303199e158e24b877485ef09845df850684c301fc82082f7053a128c3f7815307ae4d44130826b2776420c4b08cac85ef158c2bd8d4a83e30bdc0f84563860e0324385443d8be610f46a1440f961248fc3cf8acb151a2a9c501906d26b64f5c43841c78512071203fc07f0192257447441a78ada264a03fcf3500fe17840648a5722fd05967828a6c80ff0594064886f00fe103c39c81c7034e1d141908d7f0bc232c481e41a788a6129c2f092d3034e1fe469d41a78bc21754811879f22e241b496c81a708b622ba0e3c7390bc203242fb879d1ff632c40e383e5207a32c42f0856d132a32244ab8c74838f0594437807f081e03242b185e10e8a0c8437c857b11ce1d14190829d0bea07f410781c68e8b129c3b88b4b28611ce603f886f0bc2032439c84530ff2356a39cc07f02ca2fe458f8cc907f2186c20788e7053a21bc2f080c90bea17dc3ce85630af61df43b88e2d06420c6c2a780270e720f944e6874507ce313a39cc5e10bde37140fe86f9843a1be46408be50e9a31f237cc57319aa4bb41f1858318b9158e9698d9f149a4122207c16511ce293c03f41a79eaa2b8203fc86f046617840b2898b0af61d5447393eb034e408c3cf879d0dde26344b4807f0ee2137c273840f0bc2175422b931f1a1a26b203fc7550bc2103c0d3845708b20c1c3aa816511ce262c2bd886f27d61784811879d0dde26344b4879f21321d6c39c8117019217d42b182ed18a631a46bf8c5718920e0c2c1876925c60eb4991807f1a4d158e0b288e7131615ec437875527d61784811879d0dde26344b481a708ae343a0d3c98b034e1dc427384df019217842fb87a50e121e7c84c87550af6059414f8cb10df223042b18c39037e4a0c66a46f9819217842fb879f0baa21bc119898b034e1dc426f879709ce1d541f8899118ea1be463949ad994e1be4652440f91824c6c81e41a7860e1d540b288e7131615ec43793eb019217842fb879d0dde26344b48cb1081e) (q (ReplayFast.packedGroup 6 0x2c1e00f8067020e4fe430d801f00460094128d03927da3082083c01f00ce094410b8209020d2a5e2cb865084a3008c31b8a970432084c1ed864f210611fc14880fb16d209442894a978b8e16fc33f8a9718c52bfe2fa8c03008d2bf62f492f095f315d49a34af78c3e4aa48bf4af183062e22570cd2f136e060c29893aa8bf717a42fd4acf82ba3b4a565c3f708ce17ac970938706360cfc9ac4ac58ae243f2559c53704420654a1c92d8954f0aac73941df843e077a54cc22103bd2a362a08c04941b032491f438f844a2832150c56d01924d0a0efc18703be0e3c9eb413382660a82543c7150dda1c0c5f04a818322063c01346fd8dfa016a53ccea101f506be53c8a811cb606bc7144a81837206b47cc4a799f7638dc0d88f7a8f37178c3cd4a75814e0182537ce5114de06e40d88f7894df38d40d78e2494db18a46f441ab835601f2533c62922f9295609f813b017a51ba37dc62d0c521bec1174a4f8a8e38b2526c0c905ed292611289ae948315e490d49a781164f341fc8bcb2996269a514c64713a109262b682490ac1289645e81c111f5288e06485f8942b226c22b889e93e74ec46d149ed878e0e840b543d5a1b2430c1ea89e19bea44f24edc221044a22b2442c949128644dc4834875910a21d24eac1af1c7107ee107820903f5274e31486030a0d27462bc9002939f17b463549cd809e0154721433382b60cca4e5c325292502168d28084938718ac6ea49bd9f0a0f547c5476983421da24d8d1250b0e3d6a4d6c067199a27524d2c88d044622524ceca63148e29fc51f8a791416372453d499592de0ff483e4993854601da4c8c58f0cfd049e1918315024e437a170c15705c1263627482f892f745ec013819116550be62f98ac705f2009a093c0f9024d25de2bd8191065649824b7c57b09d6063c28243fd8b9a3c141fe43bd8e660ef243ec61b09362562437c15d10de21f23fac5f30fe91d1619287448aa3118c41c4093917a24a407281ed01261544444496b997e2bdc65e84e11629252e1fc861b25724b72460c5751bb64d1a43ec58f0bae30e46b444d989fe140402684d890df175c2ec8b2f164920c6254857927e51fe62c781231f8507a6559894483b7001c0f481db1de51fd611e941a8fdf38147014713894e037c3898e8084930e0412447cb8b0e1e6a3ded4b505d11ee66ac89368f4f4eec1e2476f8b7e18d23add16526da50ea329d157239604e218ec31d0ca51d5622d8fe48e1f47145d3465f92e2236c56d46538536191c802907c8c931c5c3dc45639cda2d622adc5d50e1a1c3c6ae86c689a3184c3514495937a232a1fdc49909290dee01189d2862f0fec18b42778ca611ca0b4c61b207205a2135c0dd162d09862b693f084bb15241bd425b808620c2075c11701d505f611d87a681233cd4363407f853a3022023c5f500fe0244042817d008e139c782877106362b1c7168b71199a4f52023c08509ce05f43b8857b05da01fc00785f116b2011c3f7832d03fa0bcc10681a30a5d086e14f8bfa82fb021410d896f012201fc042821b1b16114c11783f702f9086e042821b0a9229c404885f5019208bc1468f6d1f6a21f42fa828d060e15242fe8fdd0f3e0dc43a48e490366252a10dc09101924b4c12e92d304c217f43cf87490f7a315209bc57315ad021609b826b053e15ec048807f0bea096c3b885290b9e1704146821b04ee03e41088cc9010a080a12dc13704d60a7c048807f04b60c8c18a8ac70bea158a1f0c5f301f2100c9a9426b84b604dc562826b0ab50be607c92c884b709ac09b80910bea192412d83e10bea01fc09b825b094e03246c58453195634c42f9832b0636037417c43e1894e15ec14f854f0e99096e2fa826b0122032409b864904b60a7c5fd84d10bfa1e7c3a483e089a317d46348d7f247d0f86658857b1fca098c2ef83e1060e49821f0c8c1237a531c2b98c7484b74b4c79a8fe50bea096c609820517ee25ea135c137094609ac87885f500fe04dc13580c91342355ca4e80dd063617cc17ccac719920be2135c137012201fc2fa826b09a20a7c2bd83e1062a0c8c56385638be615ec294828d0ede09da268c0c925a63cd465143e18ee20a343fa426b81923cd4135939b158215b417bc5dd22fd09ae03f8137019217d43aa857b24c215ec17b829f094641049dd826b12fd0bde14f857b0946197c6628bfb09a249849828d63027d09769cd8b0d15824ca49ce41378ac60f8409b807f019217543ad82f71a7e53ec0678cb104ba1b1c3cf931085ef114c06482f70c4a12644be8cb11a7a033c91f8c9510dd1d6e03f85f3026e0fdc2b183e108a602442fa80c90ad64b4c131800f0bbe17e43ce8ffb1afe0c8461b85cf0a520a343ad827687c31f2c09b83e10ac602442fa80c90bfa1e7c2c784651ac2098c0ae828d1cd63f7c3fc8f448f9704dc1f080c929f632c43e543e18ac603241f085fd0f3e35842b6933b18f90f862b180c90ae625dc4b583e1193525ae3098c9a8ac704dc24f90f10ac604da437c25d1671158e2b1807e87c318541f08cb684370a3410d475b85461d6a09bc07f019235ec09b47f98b1654623fac00f0a52149c3b7c2110d83082c0fe4137826e34742d585b50c2a234c8c09192826f04dc229865f0d8104de3b78c07026d1dbe3fa8fe50c2e18545a9922d26351b06658917f0bba) (ReplayFast.packedGroup 6 0x33941024301a1a22462102c037040a139c84b420580960bcc19685791b024ec4280851d018e3e3c21a85eb1f12081409142e9806e4eea0cec0a7009e01bc7e380c71f1e0f34266403785d23e24189819d122a0c0471182e91f120c4c01b8f17033a131c7998cc31e521eec816866928f23a6c098815686030c4c896419d86a60d7c7c18e230096019a01bc31305d23e2401b835306ba0d7c7c18f8d1c46106420f89ac806f0ba47c48313006e3e142218f8b0982245201bc31305d23e24204832f06920fdc0ce80bb06ee131c2608f331f1644b443f90af088a388c74d8157006e00ac4bd81171f060c047c3878908f906760ce83131e2e0acc1e9d12d1c450ace127825f205a3ccc3dd8e6f1e5106761748f8907920c4c1598f17033a3ccc89682bb9c4602ac86b8cc31e510ace1748d7100960c4c7c48377098e3ccc896887f215e3a6c0ad87a705660aea1bbc2e91f120d2448a831386ee0d041748f8908122dac1e98f85134e037c06e94f9199a0c4c711824f205a1b4422e84c71e66540c0948e9b1e5225ec3dd8f871e2e0e6c4238a78934f0ba41bb83d31f0a2dac1a08f89081239b474d80371f060dcc711824f0da2117426381571e651ef63dd8f16806f3cec01b83ab0f790f4e5b5834108120db41b28e231f0635c4a7c8031296240ec73686651f0e260436589a686ef0ba45b583211f123e0c6b8837720763e1c1d08923098e3ccca7c815685d3119417443a9a1d6388a174c2e908ce0ea2174c41d1f060f4c204912d1c4600c4a5886630cca436436582e9061a3e1400a8437227a3c5a1e9c34306ae3e141e98e22875310747c18453019e0eac1d48e9b0e66388c1ab88c7241a246a50ed4b107420bac8a18664938f540c74d49a785d60c324c7c7bb1e5125ee1a7897985de0f3c8aa947892c74eec7c1495b81ca0384060842092b3118c07248f799a63054888487f8086444a418c3a320291ece2a98e228f4f388c015804b05ea0bcc7c38f85185252ec81b47898096082c15d430186020bcc7c387311f0911f67c28d8120d211f41cf94648ee313ec708476d81761cd22cec59d0e311d861e6820d1f1d19e61d586788e8b427474d46d79cde11e42478f5f1f0d1afe3408f888b8710bc2e18f848d33131ca1b40a9809e2af40544661878e3e1a324cf8708f20f1c3248f5e8c4f110c78b46118c220fb22ffc5ff0ce518463a185ffa20a3cea23ecf771e9e11f468a915e8b8b3ca4a418f868b8710cc12f8f168b3b430c79d45358b3e3e3223ece23224211f47a7411b82363ca225ac4371f11000e02787430e7e199c0e5800300b511de2cf8f76882b165c7bb4405868230a47c283c5868642447c143bb8ec207541098f74874f10cc78b439d925e051c43f40a98d6a02a4263822502a1094620293d1004d06364bc8912805f15ec51c8053045a45b4a4989cb005e3d6c8c18615001e18d429483b7040606fc2c789b10ada1dfc717871b01461b0a0b0ce2f041a0b2a017c22d1396039471684df292615ec8b68a3900a600bc14d86350a520edc10181bf02c2028c45190e70739058662d85431dce381c0d48ef0805f15ec0298a1d1c5a45b4a49833f045a272c07283070b82173451c8251049a0e9c3048453077615ec8b68ee71c0e0f147738e07005e074478784151de205840c686bf219a470434f8f1504263bd220ac2171e2a323463143c5836606a477c82091de10eee1dd85430a6e271c6288bdb0f662cda1ddc0a314260eec20a83c514be14d4525441592b614d44b143c58f66105490c88d2877728cc29a8a3a874f524c1948a1d22f60a3417c425181ca05ec14188e71be2182c51f8a1f14f6298c4b382510ada2a8a1cec56d16290c660f68f5b074e460a15dcac70f11014e2e392150af6014c50e84ff063e019c30d839d13b1014e312857b0576014c27d81eb0789014e15d820f0b96171c2df85c9073e07445868ccd0c2218dc0298319096a00d410991d10cfd0c6630d867503ce4fe215dc5c7242a189c30d822d0af60aec1018d91051e19d46669186857718942bd84fb078a08b488e857b0c4a13ec2e3921503a20eec18c82bb00c6186c81c9101070251ec32786510d0602c431b867f0792059c10c83db05221b5a18cc22d223a171c90a8063152d0aee10b855d0cfd08b614f808b045a20c41168d89053e263c05e82bb11ee53246d142bb857618841168d89053e263c05e808b08ee2a0418c93cd09b636648854477840e1db215dc621045a362414f898f017a170c2e285c1242a0aec59587710bfe0c7c9be854e857708b46c4829f131e02f40458a81279a0452116c22d004a008c00f8b46845b022c2bd908f045a0a7c2bd8cdd1812133c9d28a8116b108b60ad81e583ca2d9c254808b0eda1d141168d89053e263c05e808b095215ec3d3422d8af62d8416a41e5811615eca1281e5045a43820f2c08b143a25ec33084a903ca0844109920b12b21a641ce89a724be2dcc23b859c8033006406791650dc641b4899870d05762a9200cc4a901160a7c6c4813d02820062122c5d704892cce2528bca965f15b42f282ab19764232592c18726292c5e30992b69623029c4154b0d8a0a188c2e94b07891e0e520edc1db19712afe00e8bb8941f26c40f69125157e06849714251846a08dc5074107820e007c033861b004600945838251230d)))) (q (q (ReplayFast.packedGroup 6 0xe7ca3c92510cd20df436884fb008e118205ec00501d101860218f890692536a01bcf8500863e241a483c9000a000425f803705ea0c5c7c38cdf1d3602944184037883210247c280431f120d241e48001097e11743a8873b21861d0ca278f8723c612ec1ca8675073e3a6c05283ec8013012c3d980091d360bcc0218005000200dc1cf83a31f0e40ec0308f8f0b2a3e341b2844880c3031c7c6859f062500de0218f8906be51e433686d5013e000425f83ed079a3e3c1dd87611eed00260218f89000a2b8c73683b1073e3e1c1e380371c4602ac1af80e30e861d043338d77291a016c0308f4f001244740f5838b1c22031c2ab40a9800a000425f80b3017602f478b8f2900a201bc0548e9b1cda030489e869b0daa038c073d0911c45038e0028e6d00863e2400084bf01560d7c05f40c187623e1c1e3834106ce388c055930f017d02a605d8f17017a3ca4054834106ce1d5c71140a981763c5c05980431f1244f48168669225a388c1af9478808700044ac8005800212fc08b80051d36010c0988f3301523e0c057814d0d72199ca5880631c4502a60028e9b02623ccc0968f2900de045c00084bf015e02a47c28055079220aa054c0a9261a388a054c0051d3604c47998001097e045c057814d0d7a1b5435c866700ae02a453a948d1e9e02fc5578770817f0e7c1d8866107d902a617980051d3604c4799812d1e52000425f8117015e053435d804306820d841af8f8d1f12107427d80c1033a009a002c001022e12fc0028f8321d6388c0548f33017e3ca405e80e306be1cd47c440e3813e2b0ca3c40bf81523ccc8758e2300ea000425184bf01fa476409d86b90c5a199ca3c84a309ba43d42178c28815343ac711802b000a3e0c0258117000204a479480a91e2e4ffc3d380b900060e7c1d1839b1f0d02e6711835f096a30a2054c0b90f46388c015809f0cde198c6d3808128f23e1c1cf835f05ea36347c440378096154a002c11717560ea2001d479013e2e02000c037021e3e0c02580051e2e038c7c48001098e3ccc0018f8b021e3e0c05f834101523e1407383731c460acc1278479205a1eec794848f1f0e04844bc839f138d039e78b80e30152345c05f40a98002038c7c484c71e660f7c0544001821e3e0c05f803701ce3c5c00083c91f0a0d947c6876108ed039e02580058176039a000c005015200047c240a9821e3e0c05f8367057500060718f89017e0d0400080a90cc643ac5de8e22800b43ac00240a9a18643644f040059e66043c7c1804b01c63e2405f83411c460014054811b1d3502a60578e6d073e0ec47c38073078e0fb43a1866700c252347a7911d01523dda002ce231e66000c7c5810f1f06038c7c480bf0682045c0ac8e9b025a3ca43db86b921d200143de4159815e00aca3c86650cd2449c35d80811b4e47641cf85c4800b045c71180031f16038c7c487b70d76110c1278f84800700dc0018f170176043c4b140038006045c1e580e31f1213040878f83017e0d040ac8e2302d6436412f913d1e66001473c415981c603b4255810f1f06056405f40038796038c7c484c10956043c7c1804b017e00dc0018f3320363c5c12f816b02b2388a0b5c34102d607247c283651f19097e86c87650f7612cc79484791cdd072605584c10cc61d44030854108c105ae055800107aa19320acc367089d046e01b91f30236220a001c0af0796038c7c484c1021e3e0c05f834121d6388c027800307da0e7c66f8e9b00da51e40e58662800702bc001410f81c63e240878f8b09820f2c0ac8f3321d6388ca588e7b0cda045c36a825f02d5043e875810e8287336c3dd410f817e038c183810f1e66050c78b8e232962198c86c87170dae263a087c30701c602fc0878f17028743aca5c410f81c63e2426380af017e0d040a1825f03923ca405e8dc30c92043a0e4c0bf06ee388c0718f89098e0d0401b87bb03921a6c7c286db06da0cec230887b1f19050e0718f89022e1edc35b9127153a3a6c09681431e510dde0718f89098e02bc05f8341006252c434c86690cda1aec36a814d022e097c0b5889f079a08941aecf8f062708347bb42059f1a0cbc71191050cce016c03080091c221d9c106850a81c7038c10283a88393072479d4205840a0c4a12fc39f075639b474d4205840a3e0ca5886690d763ccc0578117029a13142e18f8a840b3ccc102876d1e2d081605f83631f0a0dc412f8e2281c702fc1a0803702b23e0c025837106c6388c7c2820501c6406c0598f1705d31f5c89e42059c4602ac08b813102523a6c794802b28f2198c332809d224e02046d3839f1f0e1cd40599481020905661d4803701ca045c09882e8817f02fc7c18159225a388c1028f332962198c86190d91e763e1421b8f170f763ca40948156840b0814189c03701c908168968e23017e3e0c08b820505d32eac74d4205822e010c0968f2900de019c0578e23009e52c433186690d7605341ef872e82b300dc0ac8b731f11056610285f51f1202fc7c18ddd0c8a0d4c8968e232962198c33490c321b21b4479d84611f0a131c2218f331e2e1eec0ac81291e5108161e98f8b1f1213047c480bf1f060d6448a40bf85d202fc7c280bb017a3c5c79487bb205a093c1e940bf806e36041028ea7017e425c2738fa08183030405f82f31b0240aa102c03700960bcc196822d05d2) (ReplayFast.packedGroup 6 0xeac79d83c90686045c88287430332055a020c04100120032020c07500da00cc7c1800d00023bac711809f00820bec21784371f163c5c02180b5205a1ec433483d906b63e3c28d8f8c8083388c0198f83001a00047758f8521aa1bf433190c321b22c6c4de91b7074d00ce00680e7017a3a6a006c0011dd6003479480b700823a6c7c48d8100960ec41d983b51f06019404580331c4602ac167811923863cca019c04b00823a6c1d88f83073e3e240008eeb010200cc7c240818096010474d806501120ec41da808102be141a040c04b00823a6c032808b223a1e6429a8f7680cb00047758f8900823a6c02583b11f06103401c8353073e003479480b700ca023408b880f0d1e1b4c188406580023bac7c4840d00720d4c01d8e232962199436583108097012c00f83968097012c7c180011dd6003479480b700823a6c7c4808f022e203c343809d073211e4082404b8082039c74d40338b3a5122006c00d1f1600cc08b80b880673e240208e9b001a3e2c24786751f06000477580331e2e02d44078687218651448e68f84806700347c5848f20fd00360208e9b1f120194019812b1e66012c0068f8307620e5a006c0af0982053435c868b0d6a0004775880f001600340e5403380ca010474d8381006600ec7c484c1095600047758cd307620ecc7c18ecf081a275c26a84d30c8602cc4ee895f1e2e150408d8f8d02be3e12032c0411d360e040198f8909820f2c0008eeb022e334c1cf83b11f0600e4206835300ca0fb43a1871d062101967c480411d36045c1c0803319a60ec47c1835300023bac01c839f222213041e580fd0132025c05780b11e663ddc05981e7223a3c5c7ba8f4f02c61b7c3bc87588067388c05580328097130c0008eeb05ce0bd417d8f831f0a10341a2809a80830004775804101023cca020c0011dd60104794811d000501061c0804100ca3e2c2478e231f12012c7c2834f013e000c08b8689097a043c78b40418082012e0008eeb0006045c08e8f2901663c5c02591cd1f15012e05283cb01c501067c2804b1f120004775806700823e0c69e94e480970d04025411ba36e40bca29404b9f0a3e240008eeb0006029408b811d1e5202cc78b810f22d23e2c260804a821f000477584bf00963e2c05cc48f0caa370a025c0b507920f54136804b0e7e1d441f684610a66398a059c68902aa055c06194a71a7102a60008eeb0103047c00140659c46027c019cf891f0e00047758e23005a0d7c260805b0cd21b440198d9b1f0500ce7c484c11c460d7c1e580011dd600b402d866d0daa0fb41cf810308f2388c7c4835f00023bac016805b0cc61d9426091ac802b10344894003810200047758065016a3c5c05c80811c460054054804d00023bac03280b71e52002c05980a50066000ca3c839f0746199c7c382f527da2c1c0b98f8b1eea0f2c6c94037806e3e32054c015066e043c71180011dd6019405a8f1701721daa032c01500023bac019811b1f12019417a80a90102388c00194790ed60e7c33290a101b61024090810f009a0cb427d837c824300047758033002a046c7c48065015202047118003073e49da087c075021e081c2af4081802a4c34032801505ea02041cf839681033e141e4801502363e2403280a9014a00047758033010219cc882833521220dcc7c6859f0626142a054c34901523e12032c11b1f1200540008eeb00663e1c1d181211c46019400a80011dd600cc7c48f87074604847118731261a3e12090c35f0005046e05280011dd600cc08d8e2302423e1c1d18da7000619cc61490e90085048605e801482371a0400acf831756388c00a834306a63e1408d8f88802b3e0c5d58e2300023bac00a8f890242046c7c241218bfe2a7200aca9d0ce61a2c052840d101e005433c411b814a0004775803306d610dc78b8043016a1a4c89390a1153a020406d8f83073e102402088608087000477584370085043e7118f4f1eee44843ca40e78762519205ec06d017a0d041b183711f0a388c4e680ab28f20f2433190c3066200541748f1708662f1c7c540bd80023bac05e80a9086e3c5c8db902d0cd251e43408e22817b039c7c280bd014a0004775803300b60f2433190c3066200541748f1708663e2c7c280011dd600cc052805b0cc601540368bc681d3082c20a40bd9f0a0d2435f8c2881530d0405e80a901cd02f61a08f8b01d2424405e40e985ea03a481d8479091a000477583cb021e3c5c36f83e9098a038c7998e9b0256337a087c341000210dc05c8d3100820cb2074c34107623a6c05283cb01c63c5c84880b881c701b40008e0d1dd502f671180a906820004775802d1e5202f41cf83b101723a6c0528f17023a050c04040bd9ada0bd481d93ff23a6341c196862f009a45f4056c047148502a6217835f1f110186056814a809702d48ca913c808746dc78b40378b3e16541ae400986d601aa002d4b1235227b2000c009000a00044d080e4806300c4a7b400980860014000804b00120f0c20f84971d3601847c280371f0e0ebc7c584d5014a39bc80d8f2909923c5a030c009083e00140548ea6806f0ea4002800907863a6c021897b1f1100260048f8500863e240028349006e1d0c33380611f0e02f474d9479075102f61d88e6c806f00247c28037017a010c7c483490792000425f90eb1c4602ac07183ed1d36)) (q (ReplayFast.packedGroup 6 0x4084201850109fe1c9419182831a8209fa006c011087e094c31085eb08da40d407c82650ba613ac236903504a60ce42f586210017437c4e9803f06fd000e00682530c8a000c005940702ba002419d846d04a61914a038f471109003612986450006002c2368629067640e400494070bd611cc81a862b056a09a4133815b01ca112c810840309fe1c949348367045e280433b8cff1109000e236825320720024316862b0c4217ac23986450006003415a801313e64f0c9348725156d0036001800904a618b431586210c5217ac236801102fa004c27f93c302120032009c5cd204213ac6d8907f1ced0046129864508da0a0c81a400d8006002c00482530c8a17ac236836709ee0034537844b045e100c392400b8012094c316862b0c52191423690350016000c00984ff0b9a4084275907f1cee0042009c003030617ac23980a304a611b46588009280e18b43158307063e13dc006844b07de100c3928b831406033c351904d0e96092c2098b3a801b0ce412986210c8a17ac2369035087e0032001c00904a618a4322846d206a141c0018a3106461734008cdb10505002e129864519620ceca0385eb08e600442f5847301460024236903504a6191415a8269089640842018725001500462c78e2102ba03947a589b11da90026129864508da40d400485eb0c420ce421d800d0aba0dfa006c32309ee174c5638282801310ec22184ab067611b481a82530c5a18ac31485eb08e61914a038507146241c41b383230b9e002425e946b01fa3cd4141886f001a14a4969929711b21ebc38687051a66276c160946d2a3229742c1879a801b3cd413f82a30416084436082cb001500261b282530c4218a4322842f206a11041798009063e0c840088003001a009c1f08282802313dc4f9400d80065002005c88d1b562252004c36504a61914316862b0c4218a421784410876110c179930322d24d4c1289025000713ac51840018016000c0008f8306ca00da000c0091f12002c1a080011dd60014711802d001a3e1c2068a1c80170014711800b1f060d5c0058f83000a388c0018011008640b433494b08023002c7c180011dd63e2469e801480170014711800d000600dc0638f8f00123e241af85971eee081c1804009800a388c0068f8700023bac00184371e2e02d46ce400580064c340028f89000600347c380011dd63e0c01c82eb06a60e84206830d0e3e1b44004836d1f1a032422f400980023bac7c1800d1f0e0e840028f89081a0d4c00483bd1889002600280011a7900160048003880a001408b80031d360044055800a802300347c38f85289e1cb43368005022e000c74d80011dd64f64005d09d1c4500160058f3302ae002c7998f85001a3e1c6c084bf000a004474d80a5074652cc1a083c48023334c47b83b70ab100160068f871f0a0f3c7118c29001a3e1c0008eeb005a02ac002805b1f0619b436a83ed073e0e8c66f8e9a801702a474d80110016013c5e4400b80161314057800d1f0e0f4403980011dd620ac08b81191e5202bc0068f8700160f4403980011dd6333c7068f168023002c26280af001a3e1c1e880011dd60d040098f8500223e0c01c82eb074200141f68e230e860dac38e94471f1100460098f85068202a474d800b098a00347c3807300023bac1b38e23009e0044060803080270d040548e9b00161314057800d1f0e0bbc01d8f8300663e243d08729220a1aec3a180130f6d00ee0068f8705de002c26280af07a20e841f68743220a1e82019c34101523a6c00584c5015e0dc41b782050d721d0c009814c8063045c66f4011805a53dc8a09198801700347c383c7015e002c7c580551f0a0144313400b80163e3c0258f8100823e240068f8700e61cbc35a820d1eee0ae42638150801700cc0208f8900160d7c04b400b801a3e1c03980011dd6002c711804f005a029c66894f68017002c7c180411f1200447c28055001a3e1c03980af098e1a1441586d50027045c05f8cde80230d9c399400b80823e240068f8700e60004775840d0062388c009805100163c5c01d8e9b00220e840068f8705d600047758039061a1c6438f871701ea0e2406d8479022e04649258f2880770e9456a4013801a3e1c03980411f1200c471180011dd6004c0088e9b01420e9487290b2802701047c4804b1f0202bc0068f8700e600c471182eb00023bac2068039221242cc673868b0e3a446c35a830d073e0e9474d803b19a6529408b81d100c2203c7bb80131b7a4fa47ba4031809e0d640538cd10061012e10c80e91f1d01067c5842f009601040548c290e663a6a020cf8b085e3e140068f8700020104775404b885e3e140068f8700023bac1a080418866513c0408f16801b0104799800d006702a474d400d80ca0104799800d1f1613141e580af073e00cc7c1804b0cc61cfca5883ed012f388c008c3410e6500360088f85085e0032008c09700663e0c1a183c900823ccc057800d0866004478b409780ca00cc7c183430792010479980af073e3e2c262861080cb00cc7c1800d00023bac032842f08663e1478b83c906862c6c040d02f236d01960208f33015e00cc7c18f8b098a01940a6811719a6388ca58804b0cc5019602586b4808300cc7c1804b0cc652c40208e22809700cc7c1800d2186436479d80431f0901063a280331f0601047c28003014a) (q (ReplayFast.packedGroup 6 0x235c30988d50bba0264463809b249e1e7c2d488d2814b003c45440a3851a001a050c61f0e2a0b040a08f48813f23241f288ce813b23242b98747118e0a4c46b409b88a620e424a4099919215e4926831f11a2026c04c8c9711a502663e887d30bea0d04464924d11a202642ef809b0bee1e7c84c84a50952126c46687491196405c8de887301aa03442ea861707e213943cb88d30632354c1c3816d0c95026e92688d10bbe02642fc87a90e2a114c5b58b790942235c90984ab1a72135444788c50282452a04cc53f0a66231c92688d0812f035c12240819a22254203ec0490ea501d69f7850080cb178c97440639c623e7c0d98f5880c33edc7b781b31c95017e2bb86a280b724a4a3b888880ab2d2471f405195a6162c568404d8be64fda00bcdc70b4a005a025c5d70bb22c02021c9b7064a103a020c195000100fe2c8858c807b177c5be8514806b068401a403b8942497201ccbb122fa2c4c0268860806f2ec41b18b12806b1da458487a90e2a523a019c5d90d8900b611181c10ae218542ea80c91a161ebc30f900922fe156c2c291330e0a1b742d685b1235e159c0f08299006a1dea015c21f05524ba2014c56d0aea2ba200fc78d15f1005e2b881c1046e2a9a003c007096e002c0028003068209343fa81c5000200ac00b81a10a5625342878033006e007c74f8df31d5e1a7c01690cd004e198c014805e806f005c0038001000612dc0d0894d0a1a001470881b1041a392a019c0070fea002c00b852b150205cc0e7401f800e1fd40058005096e005c2958a810342000c5058001129a143400f8e311c9607541068e32803f005c0038001000612dc0d0894d0a1a09341a0801f0b1e3ea2016c5f302ea30ac81240178056001c000824d000a0d047248033002e3ad400f8fa6805700140e2800700161fd42f9804519921c9484a8193158e409401c827a802f00cc0028e49000e002c000824d068205cc86481271d6a3f440159365198e198c3328fdb219a1b2c0cd8197002e0c3c1cf9277042600b2019c033000a07142f9800b006e05dc0ba9025007310b421f837c806f001c3fa800b006e06444c68724806f001c25b81271fa200cc00080051c9206b47088db9038a002c0c18003032608bc0228049041a34fc7838fe1141e30e466b829d081a05247ee82dd086e0abc01680368067001c0028e11041609d200fc7bf26c9001e54a800b02e2001400183410412083c8ef81c5000e00cc13980f9142e011402481911a7e007c0d088a48067001c00591df02e2049c2f982150412060c0018a27282e13fc2b5862f0af628248788033089612ac45088a52426229a019ca1308a616bc4ce40078016477c0028171024e085c10a82090306000c01984ff29aa15ac2bd8a090326425479a8045072e0dfc22985af095e001a019c00b23be00140b8820f0412000c1a0898d008a01240c88d3f003e068429b894c803f3ad47248f07216253a408b876a801741c402380030066007c283862f21e2298c2eb8a7b152a25342c084e10016282c6438c19147d007e0019071008e00cc53d8a95129a160427086150016282c52c830706460c8418a8a630bae00e401d89670f060e0400f403b87fe011c53d8b1f093a3324a358ea101fa28bc51e8a3e807329641838a7b0b0213845058a6b0072306c1f88431161e01d403e8d53095603f43c087870e961c5420983e5019e29cc09a8823028246bc5234033952a00ca009c2cb042e004a019d071008e000c09180050066163c0094033800a08341048e2e8027004c0198e6103663dca019c1b9036a387a009cfc31c7a06dc7b2400b800641c4023800522f6003c88f8e2d0af60c1c191832121be137c273894d0a52004c03a8033299a2c7c0058039990e29ec52c8c1b0b021cdc2b0403380ea321c0df81e7059629ec52c877f0f0a1c841d683811836007e1f28cc514e5004e2bd800f1c5a139c294804709be321c10181bf0016298c2eb8a7b19d62532005c12318b100262bd89c8800b0cdc0024007824625343fc8ea91f7a0e8c0054005800a000c146855d0a0e18bc8789071223e5294001804714e2253431886290a0613ac26f8005190e018c875801b1f22001c16b81cf265e00244bf81230d861ebc4b5871b1ff6178c31d84ab275e0e042b08950801307b40a081db021a2a3c56e8973155a0c0c14a8ae6800f253409f81ed000e01f4004820d024614dc78a400985c608440ed810d0b1e048c7658972800b157483880470006001419b850714e2447c10b8209042a28240044011801e2e42002d09d0aba41c40238003096e00140318337003e140c283911f0c5e18c4878803d002629540088f25114900464a6822f059a08341cb8527265e0042009c1ed000e3b940d58f0680233e440198123002214dc0094033a5a600ca01bcf9125a6253406486c70f3e2c245af86ad263900ce2ef8aee80630084291402da8ae302a00ac5870b0629da009cf9d1fd63adc7f68195074a2e72008d32f14f628bc53f8b2f147d002e29b8a588013048c2578fb68007094c31480030aba0cdc2834003800611b41be400388da094c31585eb0012000c12c8d070016351a006ce2b13aa3972005c00904a618ac00183ff0bd611b412c8d0701860ce4310903504ca43dc275800a8007002412986290bd61914236903500060a8c006844b28c6) (ReplayFast.packedGroup 6 0x4e5c1ff8ff90aaa21d2102d06b227e0b5c2f581f10c8a182427d84f504524e5c1ff8ff9040908a620193a8842741ac2f5806b0c8a084c30442058026081443a421383e2070427d820d8fde004a0ffc107041601ac0ff420b99ee0cfa103d06b01f507fe83584b90bd607fa102cce3189a37320ffd37b067d079e49d819511c502ee2f5810703ce424431b81ff05e6081405d86e0840b42446fe8eef04070d7c00941ffa12217ac83581f11bfa3bbc77681fb869e004a0f8c19b01c9079e0358c27002507562798422820f07840ea90cb020e26244a18285122d041e8658645053a041c2e482ae83c31914a5141d5a19614240f081d5020f0a7432282af0952186c08341e1a196191414e85c9055e07564c489108137161c04d4107a27e41ac08385bf053a317c03b82c90ca64f9a05dc0bb09124ec20e7c06b0cf5072e6128c2d06b20d3c7c941c9842a082416f41c3a2ca23d20e0c7c9187e06cc0d68ede836308841128ab4835706cc7b4419d832a2e620cdc3f726b1066643888ad028e22da0cbc39d12050646666912d1a7905f634b88f482ef147c8ef415589fe4f0c2f984d903e2009a075c09f11ea03ac089c3e7002503ae0018172813f05cc04f854d280e05ca04fc1730c8605f447c80eb0af2044c03f88eb013e086c455409f91fa160c04f411381d6044c0b9409f813e23f4309817719d903ae0be84a102e60644075847100bb0c9428c805d00920552075c19110ee026447988f90026027c47e861311e203ac1f8856d0d4627dc3a58353281d06460be88f9013e23f43098177045a22ac2c188c1027d05f600983e311dd05de09f81730a86000c009417391fa23ec0af88f882e316c40b6c1a10bf105ae185801282c345c4511415f96ee1774064923c82ab256c21440138026246208cc187087100ce2ba80328057176472c84390c3e08740c187031f4a07f2009c13f002622bc0b0811911ba055447f802b123905560aa8531002605ac4574155823223740b0813f002622bc57c878d20da4b6404c411982c204640af813f002622bc298915311fe02640ef88ec823304fc00988af0442057c4618119122e151ca2188ff045e36b46764119802622bc09f8af90f1a426473a88ec802715b40af80130c8a0a6c04c81550502454ca21853111da247448b85e3163204620aac15502c3160c48e415582c2055448e416191ba026409f815f0f821f0c836873d2662245c0b0811e82ab23740aa88ec8027004c298813f11fe08942b6815f1186151c48b85810b421e349578098802704fc47f82250ada05b448b85370b0216843c6906d013215ec51c801302c3060c34b88ec80270584104801282db23fc48e809902be047c0c1813f044a26bc476416b8ae204fc0af88c322a6026401988dc82bf246c461815f1239058e02e804682bf15b45264159844a0a820aac2ab26310546890813e818f184c36387c10d461bcc58b8229018d05369b5862b0d29052e2518a34827f04fc0a5874708c620e444b83e31131052e0a688a50192052c617414d9136175c0a5813f280e151c4508003112e0f8c44c84a10906229c25585e30f95052e2b688a2827f227c09f800307ce225a0a1c27725c2043c565413f914a04fc0a184531072011c0648183114e229404c93ab1125050e452813f013205240c18143113215cc98e4143914a04fc04c814b0f3e41b40a1414ba0b217f42f081a11121052602389cb295e0174232854e8287479c1928ecf08ca468209fc8a5142a04fc44c8047030615cc452931d013104fe4538579114a285444f83e7112e493418f88a1242612b444e849b192e228a09dc23920f502ae32180aa805717940154031803600c209ac55d05d904ae8ef81fa824f0c844ca41238aee4a42090c4ef1355047e2738a4e823b0bec6c28776823717bc22841198ada279a087c32112f904162ba8d0281eb32ac5b940ef88ca26d2074c25d14e1039e9b5862b29c1038e2ea8af681b71764a2a8187246503560d08b0881a30fdc6ab8463293a135c81b844a818f08cc92d8d51251e410c1ec918e80f70894050401f8ada412200bc01f018e2d6c0688b2900f62a2c46988f528862c14364801716b9007e03d8a8b1436234c5ab853711ea39d484c801e81a32a2c50d88d301a22d5c29b878b11e9034650d80c716b603442a18003166903464698a8b00f6286c0638b5b0a8e0adc11782210c2a36b4460407b80f6234a063ca8b11a615c45068b5c81870c54856407b8b062d7203cc3830ade03fc8b286e90dc61bac38d905522661ac4800848519ea04942db83f307ea070c03d80790ac20f6485c40c186d2153a05fc9db134902f635289d0817324ac1508926816f08840c380ef25cd02ce71986071c7502ae32282a4815304ac0aa409f8bb2026204ecd2f008d026e4a98581129d026604d80a511aa026404e809e8133029446a809b073e0c9404c88c707ce268446740a5813609dc0a280a4814f0894935409b814e000c447809b119215cc46b861323fa2352053c09b014b23241f188c681370294001809a814b026c052949511ae0af4a0386430a62151c468888f00d6161c053899113a1029e46b8613001e230445440a58136029446380038a9a000a052c09b292a07fc46b88d30b0615e430984a108d6501c29885470b1e223c6f188c1014a497204dc39f1196))))) (q (q (q (ReplayFast.packedGroup 6 0x47403b4069a5c2129c9b5800707ee17ac233935905e60374834811f02850026253800707ee351c05d80df01ba04b4094800908ce17ac970844d163a0bcc05a802720d218a40344009817604b406e80df0112001c1fb80c101da17bc8e78067038a49c411f817502fe0022076c0bb011244b40448013011203b42a780c106a903b605d841d000e351c044852117520592060c007051102ee1168d570112244205cc4a726d6355c5a840b5801e359a044c3210182119400880b929f2277c04486910306033c8f6862b000e03bc1fb8d71016a2dac00782890392270c2ae825b1cfa0dfc4c0853109ea174c2ed8cb101da1bb43d485f901762532076c92901c245fa05cc9df011253e400384651ae22dac10e855d1cda030400882891cfa02e2070c24b0c8102e64c080b912510306a7c84651ae202242ae91ed0c56001c4d08b6b214a39f4145815d11ce02046368f42817729640208b9c816b1194842406982fe2722024c4a515f5001e03480b5018215ec00380f912ae02ea003c00f0af6012403490f9016a030400385f30a42038420d8d670a5208ac13f40e1816a03042bd80bb81764982060c04900d243e427b84f5016a03dc9728351002502d61fb85f31a7e0c84232907d29f653e405a879326a502d61908089a9f234fc5b5857b001e158a003c04900d243e42bd800f016a2dac69f832129f2022400340b5809201a487c84eb09d202ec4bb82f880d3189487885c71e0a02d403489d8816b02d431290f100a6186c2bd80bb0736153c92940b58182118c31290f10b8e3c14029861b017614240348399038a093403b826904ce144c31b80b5229e11fc108869d02ce193a05ac1c500ee19c4346865104d2144c039861b049a12e405a828d059244c487183d1097a19f2060c62521e2171c78280530c36188402483f714a2108408180772812355413494eb02d212f461a90c4817701241fb846701760c9418d8321018218842e3861b0d2a528c081833f1aa9030605d846700920fdc05ed273021d02ee23380490be6003c1fb92cb25c21bdc69e862f0c56189430490f9011313d42b140498b9e08f40448f0500924b8423380e11a79012604485cf0af6141405e84ff0a62060c02489a104620fdc05d84a71d0203d40678a430bfa1e7c8368247013102ee04485cf0af6141405e84ff1e0a14c40c18049134208f411880e11a7a114c52185fd0f3e41b405d40bd8b9e3c14044823d1a7e53e40704049811208f411d80bd0092467c01380e105f6136a05ec089017a08f411d85cf0092467c01380e1060a26641c89402811308f42e589568093003c1fb857d01120c9c0248b58817b02f42e78f04817b08f42e580bd12ae268205ec57b017a172c07682ff02b902f62e7857b047a172c00780ed0efa08ec0139415251a132c05e811b018103b61fb80ed08c6268426790ef05e62b1a076cac702ae18ac91780ed0c5618a42e5815b05aa08ec162823d0b9e17cc0078131198608041078275168e03ec083843324de0762083c3f71a0e0e64135844681f70fdc179838481db08f42e589570c560b6c965828c817b09c413282e08177090c04c409581f208f42f9899e812310b46a1408f8a922aea046cc87045a2bca025c18726e900ee2f78400804703946d18ce500a63fa2008c011027d006e10581f08023078486581070c8a41ac2f586090176033c05e801101ee13ec69e8f5b031a52fc0ca8c268023033c32285eb0c1214c48358011003608740118f5b230615b42c085a10f1a1e3c39e93310096024200dc011019e006c011d36b078634f200dc095017a0044011906b1eb60634a5f80ed0c8a17ac304913f213a003c298906b032a179c31b801b05c60a8c84982570806031437a85d30e12137c28b84f3065e072a00dc00f01f6055c00d808d011e07bc01d40958046003c32285eb0022427405e80cf20d604ac7ad8099297a065431b857b0a42359c1e1850480470044067906b00463d6ca748099156652f2011cd3d22ce0252008c0cf0c8a17ac304853120d6004410e8775004604ac7ad94e9013203ac9eb86e90d9e06ec55981e710e9008e008906b03b644fc03582c7019e19142f5860920d603ec011840303aa482c19f818d0ba613cc4fe40118022033c2f5906b02f206fc0e0812b29d202640c389310dd24b64a5e41e781ae23820e0c17920d6522407d41798c8a17ac304906b0382076c07580fb019e17ac0ea94e9031a05e404c41d58806075469e41db818a03ea0e0c0cf0c8a17ac304812b29d2063404c80eb02f33a5c298823506be02da095c3f71a7a425c22640bd819e44fc322906b041e05e40d291df041200740108025011a03ec09587b5224a3d6ca749183013203ac270858b158902ee2f5810720d602ec10781a523be082400e8021004a2afc07d833f089a113c1f783ff0956023409581db013203ac438825511690236046808f001e0a3a05dc107017607fc03580bd0bd6191430484fb20d617ac0f8820c817b02f483585eb03e201ac0e08205272e0fbc1ff8207089e12ac04c887501d609540f34205a0d617ac0f884b90c8a006c047808d0afa33044fe8012817b41ac89f85eb03e201ac25c8213040a0b4416b86450c1208dc201945f0452111c6a384f309e2155416c80bd0916338411c40bd8972496425e80bd047327f462189c0846f) (ReplayFast.packedGroup 6 0xc7454294ab216a24fc07f8d1308fe0124033408d816a413404640b58306022e0458098811b02644a8856d0bb213444aa408b8d2e03aa039c951013201c645e80eb1532229200cc95502e622941538099046a2eec45e8071125200644448a49226e45cc0c1894d0e1a41b4a57935b126901c62b980990bb2029a037c5d70c3d01b6018811480d301a40368a2300d217743f4406d811601c43cf807311a61e7c05a86ab00de01b42b9808d0ffe340409280cf10aa2ccc42740b5a2e201a42ea84d10fd10236116884e80e718542b6930700d101c63cf808d213201c40398d2720da206c414880b25b220b2046c79f0dca023204fc79f0baa375a046c08d11a5022e3cf808b013e1e7c04588d2813f1e7c372808da3d620ea045c6e5011620a48f5883e811701a4039807119e60352034c08d0fb2022c03487ce81171f3404f808b0131027e0c3809881171764111806d00e207742da80f880d3022c034806f00e601b406688631006027c42c8ce90ec61acc07a409f818a027c06688670c8601a405c80b4819b027c3ef808b019a1e1c381808d00de01c406e80d11089037604580c50c861f8c06687850e4e0374382806f00e6121c2d3856d0f5d03360628643011601cc03880cd1a4e0376037807310ba33a4242899b10a903363b18703011a01bc03880cd01de2122066c07300e2349a05ac49f0169027e034809f10061ffc034808b019a1fda04fc09f0fd1033603990ec8117022c41f808b00d2200c04580c501ba03b44338d6f019e0332076c08b00de01b442c80ed0e021ac407acd01105103b6045810281bb022c06e8cef0d5244cc08140dd811a212a045c06900e601c4045809f0ffe0374076409f80de01cc038809f19de1abc354871b2266349c077cd4f1075027e046806f00e220bc424856d01dd022e04f808a81db01a4046806f00e21fb46a787f0813f01cc0388d270f0e1c0c04f808d01f5027e03980711a4e1e1c381806f1a9e027c47a408b818a124c43240698fce0234045806901ea03b43e740f580d22054417806f00e20412076c0ed01ea1f52082c81f20ba061c40340f5854e01bc03882970dfe0e34036810481db01a440d883f00de01c441493bd10150336076882880d308b403480f5019a01bc038884d10ce23d449785730c26353c2eb8868820747ac41440fb905e47ac40f40f580de01c4420882f0ae603be67d881e81a3353c41b40cd87ca01bc03980711082214c4278d270f0e1c0c6a78832811703d414f80d100e601b430d8d45011603bc684408b8c36022c0668211073201da066cd4500e601c406640f580e601c407a8d4522b603360668d9681eb023423580f5103e201440693b3103a03ec41084a30c864dac09984dc81f718642eb80f980da01c40828575200d03d603680710fb21f3c3ea91eb0dfe0e3408240ef8caa420a068c565276502e685a8d44811b02e404680c188d60042046c08d100221ac0608857104a15b430a806f00da35aa060c08d1002034440c886b0ada1594037807300da01c4412883d29361bfc1c687070e3603040f18bdd0acd03462b280b90c8e01bc039829b1a52217c077872701ea121442b84ab093e1dbc06840ef90d601cc038878501dd03d6046880100de01b43588d011049023643580f50172191c037807300e2086c0468d3510bd03d640c886b101220942b8806d00e2061c07a86d903c503d603980710e0a03be693886c817302e4077886d01721f7c077885f00de01cc68c84ad10d601cc3e240ef80221f7407784670fb503be2b2801108a601bc039807119d2415c3af83070e3603bc46988290ad22ec43f040ef80e601bc67487630e0647ac3ea40ed9a5a47aa05cc0c50022191405c883f0c2603b40778467106903be40e806f00da35ac2b2807f0fd903b62ba8573102221f441940b98c8a03b42b2807f013201bc036807123d61c043588d010ff60f9467d8575017103b6008807300e203b48f586ff0e36119c42a8d2710b103b60088467104103766ba86fe818b20942ec886d0c2601cc03891fb10d50306183807302460c9442840bb88ce004205cc7f310fa1faa056c09922ca03aa013c1c3013100260448007001e0fdc004871300d2009c03380ad01720024253800f004e04f4045808907ee1c4c74080670272355c0348117017615ec27381c505aa49c416280ed018a290c02381eb09f603247838dbf1e5e1a8478d40bb80d2030205cc069000e0a2405c8009094e003c013808907ee1c4c033813900d2001c2bd854f038a45ec16a81a51c2204fa05cc3f7004e002400780890e26019c0348007015b0a2c0e280b8804f03bc007808900120fdc389806700d2001c013828b11ce0ad49f18e3f04063f12013c3f701de1dcc18d84a707ee02ec06e80690112009c8348b65291602b2013c5ef07ee003c004871301ba009c0448069175103ce608801281df15ec004800f07ee1c4c06e8cc9083a02ec06e806907ee003c00487130112001c4b784ff004e08fc9b9854e81db001c00783f70bde49c411f817513dd037e1ab801281770024044800707ee02ec231841d0176186c2df912d18c2195c23f861b022e0cbc21b842f20721a0c28980f3290e1a9c0a78f5e8177186c2df8c5f00ee42bc15a844b131212f2034c4a70112001c1fb84670bd64dac008935900d218842e582b529c2)) (q (ReplayFast.packedGroup 6 0x2960a380a50ad615b45fe8235054e053c373818322fa24ea052c5d90c26051c0ab86c70e1a11ec51b403f8552184c0a3803f25090216042816900920294002879f29b22dd2042c17301ba05a402489410c260294002879f25e602140b340dd81da05a402489410c260294002917129b2014c06e8d4d167903760b4804901da014c02381831282177405281a101b903b6076816929b2029402480050f3e2dd4653408582d201244a085dd014a068406e8183010a011a076c173097e044c0b48049014a00143cf94d9005a2dd42ba8573014a03b4003937e81db05a4076804882e705a402489410bba184c05281a10c8245fa0b4c169013203ac4968881196208d476481718ada24f20b4d28d0149044654c8a6a814b02940888b55175e53640b48ae70aea29ac96c904d09a225020b4c941014a04440b48c770ae615ec5aa8baf13ca5364268873d02e2035c6488a6b195e4cc44a69429017105c6052811102d231dc2b9861316aa48e45d74169814a04444f28b5502da05a44a0416d819e035c5998c9082d3184c0528111175e2d541848cae822302644a085dd0c260294a6c811102da150452981611a99044608881691282014c06485dd0c2645fc2b680ec822305a44a085dd0c2603240b684a516660c94a6583fd019e10842298cf90ada02640888bac82db011c0c1917f0ae62cf4a5b8b9682d303244a08613116a15d405294d9240d03c62ba8573159902964a0801108ce432c0098453014a220449688e301e204fc1198613287a09bc91c86e90dd60c1c2b587090e462ec4208893b0b6e14f42c3935682cf3a44647403d89c600f20b2c92f240a02620adc3530025055e15387ac82ab065402086071de1053e9d38a870f8d052e153875a8287176484580688087153c021413d80a6191c10d814b07ae2abc07a4139853a0aba09bc0c908ae4a2c516404d85460132099c459157104c62ba856d155504b632086c6825722ec515412983061b1c091c6410d2e069a090cc3b112d01ce75980730a723a8a03ec51900fa021208cc02908ae3a1a042c579295e1294042832519b104160be809881ff15cc08e40e98c8237b4692409f813e0012058c0b107960412036c06d0559030e2ba8118816f0a8c3ad4071a0b616ec8eb400d80e20032057d06d22ca033c25486e5053a28a466b81530762264c3ad40538942014ca45402d800a1e7c0d085d50d8e48fc600400b943205644694005800a002c0d085fd08a615440b18183000a001c0d08b09005a2a4409b811c805b05b45f8816d0b56175409194548017001400381a10bfa114c584800b15da058c2ba8183023a005a005c1a10bfa116c0058005000e06842fe845302da16ac58485d51072058c0478c4f03062b240948b38801706844c3816c800b05b42ef81a11612253c0d085fd16122b0419d8005034217f4229857b09ce016c01880c3150100160d08b0925aa05b42ef8005129e06840b685ab0b6217f4584811d03061754351904d09ce016c005845906be2b7c05b8a6480172b249738896800b068458492d50baa05b42d5855b000a09340058b31104e234c6d58ced235e00b41e680af056201b60b78104801706845848a90800b00140d085fd16121ee2002c1a10bfa114c0b685df16122b044a7833b00da00142a484e701d2002c1918121072613f40aa40058a920012036c1a1161205b42ef85fd129e2b044d989410676114c4c4812b111603fc22980e5224a01b4761412b8bea05ca094c12300bd049695c8a5a824741348b881710485047e0c1811d81c616ac2da912e818f0f9c497406980d2031a08dc0691621043e034882a820f01a40fc410580d245ba081c6f111e903f67958f9f05223eaa07dcfd116863f5a07cd1df0a5103d62bd80530e7103be53385fa81db329c4f1928b191d03762fc879f20da03b41258d0501b903b62fc879f20da1a5c4d180b317dd037606485f90f3e41b434b8bfd165a2f8a06ac62f0055034629b8af8818b29145028ab08167035c1258da51ba5024e0598e38811b011c040c087130a027203cc575028e4d8a039ceb315b2075c7ae407180e206b40dc8f9a80e3347c7df405b9482011a024c0192986254404c8049045a01c2024c019128e0124252805d08ca044a024c019128e01cc4a8856d009208b4a604049813207b492a8172803301240668019018a024a00cc04900b602040468019121a01e424f857b024e522c9f585c70ce23c14033407980d2016c49f804912520334444895101321f940f6807902e5016e24b861b00322434323805b0536359a02dd44b019a012402d8929111202642ec89510ade185430f86b31ad6049449a80cf07f211bc05c40cd809224a400c890d0c8e128c0a980cd04362c7c45e80d107f203541fd907d0171035604c88bd12a203f40758a2529361bfc1c68b251149034604c8019121a0a744a8856f0c2a24d49a8806f01fa1c0ca4d80ea819b24fc06289350092020400c890d1252254441184ab13061f144aa40c5809224a44d0832101730f8c009404992a20064486808d009208b445e8571053a191c15785791812171c49f8d2f0a0a24d41838975255901260b98639009222f44a88571016b495404c40498c72128400c890d053615f402480e51a5200644868889127e03fca4590b51a2501262be8019121a0a6c31c88890c8e) (q (ReplayFast.packedGroup 6 0x32458487a90e2a205c0d88ab500460b02058c0c916121e747fd85dd1afa06c494a8ab48153045c11680450af253fc18f90192072427490840458c360324584879d1ff61e7c836813f0af201144738969015217746be942f0b3625b2054c97111a64f5c4d44045808a15e418f9019092e12ec9ff846909aa34e405440458bea011457f8b89065202c42798ea0816315e4280916d0b821be4595404f809e046a022c3ff0af2339430d85f3198a4094a2d8193008a4062053c0a7010e2dac00485f312960292043cb6b010d029e24c90f1010e029c0239095163e4ae424c861b21e2296c00440a7808e4ae430d80a70012339484a8a5a814f011c95c83f909320c843a98426814b17d40a44087800e002203cc697030601e2042c22d0af6042c25d93af1502494c603854e80f301e40234081823203a203fc96513ea26a42d189ba80bb01fc005405b8922002a01fc5d50d8e48fc9fa40178946191ca45821b002e1c2c09e8733007e07cc8a6403f802e128c323821b0e161ccca4585c71c5a00fc0088607038900fe11680470199005e323821b045a128ca45857b007e005c176804718ca03d200bc1270946522c0a98017213a07cc8a683d6807f11d4008402993fa0de40094017853e5012004c06f01ee0024037805b19ca005c4d0832b1b1d005e02d8029007e005a02dc5f505120714014800900de004c02d84fb0a9e304402e8b710ba21094229801680bb063c34883fd2051016e06480131c920d7c00b4029801201bc2fa80130af20c9425280c90a320174348841705120714939854f284203ea00bc06f0306026406485fd0f3e41b46f6805b09da25748bf40098012026400b92d300de032408f40178af201bc0c185f50026239c00b896901ee071a00bc325081e08b417e8029002e23d4a5b8ae1176d00a60148f350ea900a6074845b005101be023806f0102011c037822d0192004c042813302550216473829d008e15e4064896902a634a42e485bf0b8e172c0058b0d060e2c7404286751046262403b8481085e086461c85450a5d021622c865d1a4501ee009845919161c3a037c04700de52bc5df89ca80df0324009806f00f6185422c85fd0b521e7a03dc013019201bc03d8b8514c901ee009804700de239c03d8ba7285e031c0298a9a80f7004c0648b7b00df239c02380c911a64b442fc879f20da01bc5d28a6125b22b6c02980c680df032496885f90f3e41b4473804708b2236c4cb896525b2197c02983e713d5017e24d800a80b716c42ee85e104862c2a01fc5d50026116c64988b71246184c2ee816100bd008e1f5810e803317b4305400b807e241400c800b073e016c488400b8182002a00cc00b002211ac02d800b0c8a004400c829d00de01ec25482af045a15e404385c71882071430384ff0e9a008c672819312fe45640c58c3d26a101ee02d8c4718e101be05d800a807f02644a0806f116a00fc03d406f80320744037822d124101be45a8019073e24f40048921128215bc30a85d900de05043d682a9014901be30a892d0ade01bc38186ed0032021407540a5807e238a042c29f054e03540a5402b854e00aa03dc5750286238a01fc03f116a021400580190eba17b4a2c806b045a250403d81a7054e501c1ed854707ba161c131407b827e002c042846b0032002c4a086130946176403d4085807e22d402d8013003208b4a82805b003208b4623405b8006002a01fc941027e061c52480ea8017016c01f8019022e239c06480050f4a1ea43678715014a08b402381831282002c618885b18ea29a42b9822522960f9497181bd0b12046a005c941014a00fc00c822d008e060c02d88e7000a1e747fd879f20da093406485dd11d24bec6be800b0d2e021442182ad02de02c2005c03f00b6002c59340a5814a029c01f805b11ce00143cf906d0d2e2ddc5fe40a7814a016c062803f12820a848e38ae4814b00fc02d8b2711a62a2411182a11281021601f80050f3e41b400c822d008e060c0428a190d2e28da042c03f003208b4042800b1281021601f8047030600143cf906d04861a5c2da85b127422f8a02dc03f12820324584917100b6175497984d080b700fc4a08019045a011c0c180c901324eac01f8941019215ec00c805b053a191c0a9896904c2533a02dc019045a0bc45f1403f80b631dc2b98bff14d62d5498094d9007e15ec00c829f00b631dc3d786a3087244cc8268183010a30cc1f28ca9094640cc0a980b701e902160538940807f2b9c657803f17fd016e5ff8019045a2b9c657803f82222d5200cc171010a0264482803f00b600642ec813f014a24b424f8471196201ea052c0991102035c92a80ea80b703b4002879f0baa016c5ba89e280b70294002805b0f3e17545ba8c8e80b7068406e803f251202cc22c81830026011c02d925929fd03b604288e681bb25046d28085164e037458182a90cb2286206ec6410059029604c803f093e369405280dd064a2ccca6583fd0192033c70e84530bfa1e7c8c99099128224f42dc85830491037602381831242032407f40a5814a011c0c180c901e20472052c551007d01e606481631efe469201fc085120a026449c88811282051c2ec861300f2029401f80dd02ad00fe2ec861300f22ffc554803f25162dbc0038bee81bb15cc2b682a71e3a03742c68ae702da31da06ec0c9195d) (ReplayFast.packedGroup 6 0x44c0b2405b801201dc00380e5010a01ac70086450bd6182c06f805b1b823bfa043d0a30011021660b800880ef0024042807702a60a74322854d00d607141578910810b44ec00440238046100c91540778012191414e82e480bb0024322805c80df0304004406d8a6e055202dce01008e3c0202cc009008a454c003864505860b646c182d3010a04fc02c94bf004e01bc892405981d6002402282d9000e0394933813f00b60b0c04280770012001c0088453056e026401382211c0e3c5445980590b2601b2042d0cb001101de709820f1df237fc77b8ef3036e0a447718ec119ca043202dc2171c25011600490cb00d6011400485c70c46454c2df90bd09fe0cbc8488683070201dc66593f880a3014456b404580b60e4a009c0131c86004c0228fd6810300242f4860b0c52407c2738bb106c614b410b923680ff38fc7b381b31f5501f60098fd680f70a740058634807708bc05f80fd01d5004e00980471c91006e7b582031c2d001e004803b04ee17ac233800707ee01ec00d819b212e1dca03dc4670022001c141814c807717ac23380072946151c273803b0c52188407384ff0c1e1402003c00904ee119c003814500f6268469e80cf25a602d4081407b8012119c03d82770322151c1bd8007002208bc0a2832b06360e5c9fc8a5a80f7002423385f3000e0fdc30486290c4218ac50880bd259501e60b58035255901b603885b323f100168dc806d000901be171829b29d208847dc82ab01d50016060800480db0024235898880b7004c3354053803e016a009c34b002501361a4801280930d1c0094047869a004a022c3610025010e1ac8012807f14f4009403d868a004a01ac4550025009e2a18012804711e408a400b893a002a00fc3ff0015005e18392ac800b00140f640098092001600b8023003e139c04e818300123cd400385f1000a1e747fd879f20da17544a5810500160134a54857f1642044a00fc023014e002c0048023003e02340c185f5004e2dac0214027800a1e7c83691710baa048c7aa401f8012008c0038023003e0294011861b0012339484a8124803f007c0138009006a009c03e8022803f32c400480050f3e41b401180c9014a060c17b801f1a0a0382013c009000e008a004c023001202240139309004600245b5804703064b4c022402780462a5400440238132009c011803d00a615ec01f8183019215b408e40538af600fc0c180c925a2234c2fc879f20da0474a5b824b174a257406b822d132d00fe176806e807b009c0118017007a2a5403788d303060324040811c807b18540118017019215b40af8a950bea31a47f24023804e005c0648f35004600f4203863c807b008c458801701921754116803f13161e7c5ba89f1026e32ca011c8b11e6a009c00b80c9027e008c116803f13161e7c5e088d3007a23d45da9067196d008e984805300462bd454f90671555014e79a930901922f7a01ec0c913161e74377930908ae4a0494580d901a6265c4f889611bda06541198185007a041a011c0230a762a82022c0c922fe04745b1403f8192262c3d287090b1e30e401380c9027e17d407282891e123d6c8c19125178a52fa013c03f002e00143cf906d01920114036805308a604cc22b8013020a23d4013808f04824d6c20589e924ae27aa036c0050f3e00fc022906d0baa2dd45fa918322c9014e002879f007e011406485d511b6014c79a8b870d8d014e002879f007e0114923815f2305011679a85d5025900fe79a803f0089013696a86c6808b00143cf85d511761b1a01fcf35000a1e7c83685d5045a04a4023401f808e060c0914017803e154400b803f25aa007c09f85d5008a1e7c83686c70b6a185457a92e716c501160648005131617e42fe924d0b5601ea01fc01f00a6239c002879f019200fc00f805311ce00143cf906d010e005c11685d5170e190401680d7015900b65ba8ca0803f007c01680470306005c0228c07017100b600f84970c36239ca458047212a0a1a00fc0470306005c09f8cb1005a007c2b9804d20922c2a026c5730099007e5cf801f1911013606480e2808b00143cf906d168a1a5c5f6402d800a1e7c00b85d5005a2dd4644402d8ae600b201ad2f70059008e2c08a8c802f008c00b80c916121e7c836813f247e04c432093d700f247bc2b68bd68047008c029804703060324584879f20da048c91f402381921774309917f002e032458487a90e2a1e7c372906d0c8215b403f8023006a01e45f08902806b069c2a88bf48047032458487a90e2a005c2b6807f0c8215ec3cf906d0bba035c9ad80e123262f340c18231001e14a42fa88e7009a00d200bc13f004601140368013002e045c06484bf010a0254023818302b20f8c59193ab178502560238183019202541f18c1e812b2c243d487150f4a1b3c112914b25c606f41e6804e810b011c0c180c916121e7c836812280db011400b88e70046011c2fa806d002e021405184fb09ea02545408399269101b62bd8549026a2882022c023027e4b4c8ff40238152004c01185750525008e0548013022e08b402280c916121e7c25f813f0bea008c323829d02a6098455588d3275602bc57840238016045c0648b090f3a3fec473802325f62ad404f8e090261008e05888e7049a002c0648b090f3e12c40118159054215b44098a83044e2c6403640238962)))) (q (q (ReplayFast.packedGroup 6 0x609f800d0166000484b813f00020034059891101be0042000c00d0166011c02b80f3002613e427d8f69008606a403880390001004600680b31ada10bc0038453002212a4a7380530ad6163c9568c391fa5004600680b3000e03940428efe800b04fc04380110132001407781831292023c1c788e48023001408980770101001600680b3010e001400c8001042a082410b801a800b04fc00284a90022071400680a3003a083c10491df034a438403f8025067e031406080f3007e01cc1dc807d00b618d4097803a803b12a4116800101460034229807100aa4e8c7089121018215e427d94210442024c7d780491f59006e08980d30311006605c81210226067463d4011801a443c043909d000a004406c80cc80230034059912c800b001c0438019019202140648027001a02a40728453002234847838005006603c404c811311ca04ec020801f02f5006604380e5013e3a7405e8ed2802b033c04c400d816a18a431680150036003406e80f8801b005400d820f01c6021c0038071019200740148035004200340188073003201347d7400d8a3e00340d240318e6602ea010c55d02ee13ec0104029802a01c410780291d4a43749e74029802a085c7ef80711f660184014805f0b061eaa014c071002a3ecc00d82171fbe00742eb80610b2608942c389f900d227ea00ec007010e24bc0648112803700a40188015016a18b4310862901c602a410481f5041e09cc011801b03fa042400e4023819201aa00dc02903ea02d400a820f04e6085431080a90036174c21e801f004600ea00dc015041e08240d180e3000e016427a801a8053038c00a851f04fa370400ec05900510056064803d0052007405a86290e6600f400a80f7077d005605c80dd00c2184c05a80e30e6629b404c85d925a61b1c36680570a62163c01b80510096005201ed091003a038c27d8150803b032405a803d01ba0072030c0e300b2021c07a404383563eba01ec0f70e66039a01bcfdf02b63f4a014c02902b6080c72040299f9e037c72340218042390c0218fca804300f40fd8e40803b007472380df008e3f3c84b8fd4803b056c101804d1c82425c721400d801a009419f8021003a019c01980ed22f618a40388605014602ac09f4021803a13ac01280ad158e00a405886290c4218142e980210ffa26e44df4029804a0034019833e80430034012833e801b00840388061003a019c014813f001a01340d7402980c20084038801d00ce00a427d80368043018400e84eb004a008454080c3158e07340c04037806e04fa030c19f0185006e2c780ad01aa01b409f801b15d601845c98063187203ec0e98035003103ee1018e328187007403380a3018603ec101804d1c9903ee72780471fc502ee101804d1c8502ae537800d015600d405d40f58226252201bc0370e55001600281968077001401d4019800a281a004c019001103c60028c668127024c00440ef81de0022076d4a3001102ae0558008817f001405f40e9800a0662050c0a10011039e00286fa81c740d400440e1800a276a06ecafd00110366002833281ab273c00440d3800a0a92067c005181d03368a8800881971d7400440c9857e0022063c005229103160028a7c8187001428840c1800a2a4a05ec0051c4102ee0028c7e816f0014a3640b59bba0022059c46d001102c63048008815f180c00440ad8bda0022054c5eb0011029e0028902814b001460e40a3800a0ad204fc00502b902760028900812b001443c408f800a241a046c00512150226002890e80f3001448440778a960022038c005045d01be303800880db1834004405f800a27fa02ec0051159016e300800880b315340044045a80e002201cc00f0a5100ce2a38008805b15cc03c40038006002200bc009027e000c01685470066005a01bc04d019500ce0028903126e00be15380ea805b0024a038113125d005e0048003004e001448191730e1a089461c87110c3a15b4016913719390046004800521462b3a002c007000a004448f806f07ca24ba008c0090022016c30380450c8a04e4004857900b60a04002800711c204fc04c85d9002e017c30b8033116600bc0c192990dda187c2b68932802f0024008805b0c0e011402c40059e6a02640038039000a035c036801719fe059200bc0770af601b402e8017006e0c1c6bd8070806f002402d828111be15ec01b89250bce026411983f10022114c2de84e1124d005e00480770af6017400884530ae6005c038c0090af6004402d8607013201c4283407780da00e4002813f013201dc03dc0c301d501de1ba88b680db002402d8039027e004430380450c8a01b409c8009000e016c1408099297e00cca74406d807201b404c802f00e3060c21c80ea80db001c04c85750ada01b40f2918080db0024008805b0c0e01140038645027253a201cc00900b60a0401c85750ada01b454f80090ad6004402d8607008a02642298645027601ec969805f00b3360c319805880db002402d80070022181c022856b24ce114c04c856d0ae601c409d800b01ca017c140917b006e0694641806d14ad01c600480990022114c038805f202e1d3c376824b030600be004805b0022181c3229071005d01c6004805b05022e6a01cc0090022114c0388098806f00240038039001200dc008405b8012432c004800700ee0044235805b010b) (ReplayFast.packedGroup 4 0x3400b856d12a5005e0038017001a0064a4a813f044a4fd496b80b7045a24ac00180b88033026445f807b027d003600380190c26005ca4a813f017e01c400681170006009c0358e3b00364b5c9cf85890226013a00dc8bb0033005c00c80070132251400d8d7b045a039404f9183018e166476d401b801e15ec309802b01d500660038613292a160c2b6813f0006009c9cf4017802e02640758045000e006404e822d019e49542b6808c80330f940474017800e01742ba80890c26525404c861f0dda04fc0c3808a802b001c00b4013822602e40524001815e0002008c06f0001003604f80e5001203a4a748edb1da200340da8ecc801b15741e0400981320744004813f001a087c07280711a36036a006c009027e0264044861301b5002600a8e9d230602640ef80ea800b16040684001810e006400881c50002004c0048005003609cc27380050122003200dc005015a003429384370a5d00260008019002600cc00280ad04f2504400491c90c520cf403a94ec8027000401980190002004c00280ad138a0032009c0010022003429280b30025006600680b3000a00440e28001001a006c009801929fa10dc95282190105006600d80110032004a00dc03300010066215800c802300042ae80ee80030004011800d0166163c725811303d1)) (q (ReplayFast.packedGroup 3 0x2742b9816b012d005604a800b803604fc00280030016007400a822d1221005600a81f711050076001806b0032007444540198a12032c2c7809b0cfd002e09f8005003602642ec8007000200340088003003200744458949126e08b40e78a35125600b4005401d805e44da00cc00d002214c4001806b0cf6032c1128019110d006e04c813f0bb2003429882250032254c0a780ea803315b400c4005803622fc04c801b027e061c2ba800501321ba412185b51ac9001632d800512a5006e09f85870036038401780648037003429885870c2602642ec88c100b90006000800c803318542c08790802f163c789400d808a) (q (ReplayFast.packedGroup 2 0x128c050400b801a00cc000811312850026080863e800f001c0044005800e3d6a000c00d00220014000822d0006002c035800f039e032c009400f800e029c01a8019011d000600a80070132002c05380d7001a004400280030a12039400080170b0e0222000c0070002029c06b8035001e023c03584b913a2) (ReplayFast.packedGroup 1 0x1800b001a00cc04c813f000201e44a78225000e02e4492822d01d6001400440078002253c3098099027e01e4112800d0022176445c8575000e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34151 : (runProg 6 (evenMask 217) (s34151,get4 s34151 0) p34151).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.H2 := by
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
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
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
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
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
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
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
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
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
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
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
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
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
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
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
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
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1360 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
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
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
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
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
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
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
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
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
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
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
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
  have Z2401 := (m.sepC 46 (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2587 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2676 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2685 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2720 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2726 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2732 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2774 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2786 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2787 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2879 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2882 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2890 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2891 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2894 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2933 := (m.upC 56 0 [57, 58] (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
  have Z2937 := (m.upC 56 0 [57, 24] (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
  have Z2944 := (m.upC 56 0 [60, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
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
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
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
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3102 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3188 := (m.upC 61 0 [57, 53] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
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
  have Z3417 := (m.bitC 9 3 (by decide))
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
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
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
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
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
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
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
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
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
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3973 := (m.poolC true [11, 13] [2] 0 0 (by decide))
  have Z3975 := (m.poolC true [11, 13] [4] 0 0 (by decide))
  have Z3979 := (m.poolC true [11, 19] [4] 0 0 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3985 := (m.poolC true [11, 25] [2] 0 0 (by decide))
  have Z3987 := (m.poolC true [11, 25] [4] 0 0 (by decide))
  have Z3995 := (m.poolC true [11, 28] [4] 0 0 (by decide))
  have Z3997 := (m.poolC true [11, 31] [2] 0 0 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4011 := (m.poolC true [11, 41] [4] 0 0 (by decide))
  have Z4019 := (m.poolC true [11, 44] [4] 0 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4031 := (m.poolC true [11, 50] [4] 0 0 (by decide))
  have Z4035 := (m.poolC true [11, 52] [4] 0 0 (by decide))
  have Z4041 := (m.poolC true [11, 59] [2] 0 0 (by decide))
  have Z4043 := (m.poolC true [11, 59] [4] 0 0 (by decide))
  have Z4047 := (m.poolC true [11, 62] [4] 0 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4069 := (m.poolC true [13, 31] [2] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4089 := (m.poolC true [13, 44] [2] 0 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4093 := (m.poolC true [13, 47] [2] 0 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4101 := (m.poolC true [13, 50] [2] 0 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4197 := (m.poolC true [21, 28] [2] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4201 := (m.poolC true [21, 31] [2] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4237 := (m.poolC true [21, 52] [2] 0 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4309 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4313 := (m.poolC true [26, 28] [2] 0 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4373 := (m.poolC true [28, 35] [2] 0 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4405 := (m.poolC true [28, 52] [2] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4437 := (m.poolC true [31, 44] [2] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4441 := (m.poolC true [31, 47] [2] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4633 := (m.poolC true [44, 52] [2] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4645 := (m.poolC true [44, 62] [2] 0 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5878 := (m.poolC false [5] [57, 60] 0 1 (by decide))
  have Z5886 := (m.poolC false [10] [57, 60] 0 1 (by decide))
  have Z5890 := (m.poolC false [12] [57, 60] 0 1 (by decide))
  have Z5898 := (m.poolC false [17] [57, 60] 0 1 (by decide))
  have Z5906 := (m.poolC false [20] [57, 60] 0 1 (by decide))
  have Z5918 := (m.poolC false [30] [57, 60] 0 1 (by decide))
  have Z5930 := (m.poolC false [36] [57, 60] 0 1 (by decide))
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
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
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
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6127 := (m.poolC false [9, 23] [60] 0 0 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6131 := (m.poolC false [9, 27] [60] 0 0 (by decide))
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
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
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
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6345 := (m.poolC false [15, 54] [57] 0 0 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6525 := (m.poolC false [23, 51] [57] 0 0 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6533 := (m.poolC false [27, 30] [57] 0 0 (by decide))
  have Z6535 := (m.poolC false [27, 30] [60] 0 0 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6563 := (m.poolC false [27, 51] [60] 0 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [33, 36] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [23, 36, 54] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h12 h15 h28 h30 h40 h46 h56 h64 h76 h84 h87 h90 h93 h107 h114 h117 h120 h127
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u72 := (R u87 (R u71 Z321 71) 87)
  have u69 := (R u87 (R u71 Z325 71) 87)
  have u67 := (R u87 (R u71 Z328 71) 87)
  have u79 := (R u87 (R u71 Z330 71) 87)
  have u103 := (R u87 (R u71 Z332 71) 87)
  have u23 := (R u87 Z1129 87)
  have u104 := (R u40 Z2030 40)
  have u43 := (R u107 Z2189 107)
  have u50 := (R u114 Z2560 114)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u122 := (R u126 (R u121 (R u114 Z2996 114) 121) 126)
  have good : Claims4 f s34151 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4115,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1126,(R Z5061 u84 84),Z1126,Z1126⟩,⟨(R u121 (R u107 Z2123 107) 121),(R (R Z5565 u93 93) u127 127),(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,⟨Z3114,(R Z6738 u28 28),Z3114,Z3114⟩⟩,⟨⟨Z269,(R (R Z4743 u12 12) u76 76),Z269,Z269⟩,⟨Z1427,(R Z5193 u90 90),Z1427,Z1427⟩,⟨(R Z2316 u46 46),(R Z5737 u127 127),(R Z2316 u46 46),(R Z2316 u46 46)⟩,⟨Z3386,Z6919,Z3386,Z3386⟩⟩,⟨⟨Z618,(R (R Z4827 u12 12) u76 76),Z618,Z618⟩,⟨(R u65 Z1703 65),(R Z5317 u90 90),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R (R u114 Z2608 114) u122 122),Z6052,(R (R u114 Z2608 114) u122 122),(R (R u114 Z2608 114) u122 122)⟩,⟨Z3595,(R Z7130 u28 28),Z3595,Z3595⟩⟩,⟨⟨Z859,(R Z4947 u90 90),Z859,Z859⟩,⟨Z1871,Z5435,Z1871,Z1871⟩,⟨(R u56 Z2826 56),(R Z6412 u28 28),(R u56 Z2826 56),(R u56 Z2826 56)⟩,⟨Z3805,(R Z7588 u28 28),Z3805,Z3805⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4275 u90 90),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u56 Z1195 56),(R (R (R Z5087 u84 84) u90 90) u127 127),(R u56 Z1195 56),(R u56 Z1195 56)⟩,⟨(R Z2183 u122 122),Z5606,(R Z2183 u122 122),(R Z2183 u122 122)⟩,⟨(R u126 Z3195 126),Z6807,(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨(R u7 Z336 7),(R (R (R Z4763 u12 12) u76 76) u84 84),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R (R Z1547 u90 90) u93 93),(R Z5221 u127 127),(R (R Z1547 u90 90) u93 93),(R (R Z1547 u90 90) u93 93)⟩,⟨(R u126 Z2388 126),(R (R Z5785 u117 117) u127 127),(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3445,Z6978,Z3445,Z3445⟩⟩,⟨⟨(R (R Z675 u30 30) u46 46),(R (R Z4851 u12 12) u76 76),(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨(R u114 Z1752 114),(R Z5340 u90 90),(R u114 Z1752 114),(R u114 Z1752 114)⟩,⟨Z2652,(R Z6132 u28 28),Z2652,Z2652⟩,⟨Z3641,(R Z7297 u28 28),Z3641,Z3641⟩⟩,⟨⟨Z958,(R Z4969 u93 93),Z958,Z958⟩,⟨(R u40 Z1925 40),Z5466,(R u40 Z1925 40),(R u40 Z1925 40)⟩,⟨(R (R u56 Z2900 56) u64 64),(R Z6496 u28 28),(R (R u56 Z2900 56) u64 64),(R (R u56 Z2900 56) u64 64)⟩,⟨Z3860,Z7639,Z3860,Z3860⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4427,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1296,(R (R (R Z5114 u84 84) u93 93) u127 127),Z1296,Z1296⟩,⟨(R u107 Z2232 107),(R (R Z5649 u117 117) u127 127),(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨(R Z3235 u64 64),(R Z6840 u28 28),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R u65 Z422 65),(R (R (R Z4784 u12 12) u76 76) u90 90),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),Z5251,(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R u40 Z2459 40),Z5878,(R u40 Z2459 40),(R u40 Z2459 40)⟩,⟨Z3489,Z7057,Z3489,Z3489⟩⟩,⟨⟨Z758,(R (R (R Z4882 u12 12) u76 76) u127 127),Z758,Z758⟩,⟨Z1818,(R (R Z5369 u90 90) u117 117),Z1818,Z1818⟩,⟨(R u56 Z2684 56),Z6236,(R u56 Z2684 56),(R u56 Z2684 56)⟩,⟨Z3690,(R Z7446 u28 28),Z3690,Z3690⟩⟩,⟨⟨Z1032,Z4991,Z1032,Z1032⟩,⟨(R Z1974 u104 104),(R Z5509 u93 93),(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨(R u121 Z2955 121),Z6580,(R u121 Z2955 121),(R u121 Z2955 121)⟩,⟨Z3882,Z7729,Z3882,Z3882⟩⟩⟩,⟨⟨⟨(R Z166 u12 12),(R Z4645 u127 127),(R Z166 u12 12),(R Z166 u12 12)⟩,⟨Z1368,(R (R Z5153 u84 84) u117 117),Z1368,Z1368⟩,⟨(R (R Z2267 u12 12) u43 43),(R Z5692 u127 127),(R (R Z2267 u12 12) u43 43),(R (R Z2267 u12 12) u43 43)⟩,⟨Z3341,Z6883,Z3341,Z3341⟩⟩,⟨⟨(R (R Z487 u76 76) u90 90),(R (R Z4803 u12 12) u76 76),(R (R Z487 u76 76) u90 90),(R (R Z487 u76 76) u90 90)⟩,⟨Z1655,Z5285,Z1655,Z1655⟩,⟨(R u57 Z2518 57),Z5984,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3547,Z7083,Z3547,Z3547⟩⟩,⟨⟨(R u1 Z814 1),(R Z4914 u84 84),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u40 Z1837 40),(R (R Z5413 u90 90) u117 117),(R u40 Z1837 40),(R u40 Z1837 40)⟩,⟨Z2740,Z6316,Z2740,Z2740⟩,⟨Z3739,Z7518,Z3739,Z3739⟩⟩,⟨⟨(R Z1100 u30 30),Z5029,(R Z1100 u30 30),(R Z1100 u30 30)⟩,⟨(R u40 Z2041 40),(R Z5532 u93 93),(R u40 Z2041 40),(R u40 Z2041 40)⟩,⟨(R u57 Z3022 57),Z6672,(R u57 Z3022 57),(R u57 Z3022 57)⟩,⟨(R (R Z4031 u12 12) u76 76),(R Z7768 u28 28),(R (R Z4031 u12 12) u76 76),(R (R Z4031 u12 12) u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),(R Z4183 u84 84),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u87 (R u71 Z1161 71) 87),(R Z5068 u84 84),(R u87 (R u71 Z1161 71) 87),(R u87 (R u71 Z1161 71) 87)⟩,⟨Z2136,(R (R Z5571 u93 93) u127 127),Z2136,Z2136⟩,⟨(R Z3118 u122 122),Z6764,(R Z3118 u122 122),(R Z3118 u122 122)⟩⟩,⟨⟨Z292,(R (R Z4749 u12 12) u76 76),Z292,Z292⟩,⟨(R (R (R Z1444 u76 76) u84 84) u90 90),(R Z5200 u90 90),(R (R (R Z1444 u76 76) u84 84) u90 90),(R (R (R Z1444 u76 76) u84 84) u90 90)⟩,⟨Z2321,(R (R Z5749 u117 117) u127 127),Z2321,Z2321⟩,⟨Z3413,Z6932,Z3413,Z3413⟩⟩,⟨⟨(R Z625 u15 15),(R (R Z4833 u12 12) u76 76),(R Z625 u15 15),(R Z625 u15 15)⟩,⟨Z1714,(R (R Z5323 u90 90) u117 117),Z1714,Z1714⟩,⟨Z2613,Z6080,Z2613,Z2613⟩,⟨Z3613,(R Z7136 u28 28),Z3613,Z3613⟩⟩,⟨⟨Z878,Z4953,Z878,Z878⟩,⟨Z1893,Z5441,Z1893,Z1893⟩,⟨(R u56 Z2833 56),Z6428,(R u56 Z2833 56),(R u56 Z2833 56)⟩,⟨Z3823,(R Z7593 u28 28),Z3823,Z3823⟩⟩⟩,⟨⟨⟨Z35,(R (R Z4311 u90 90) u127 127),Z35,Z35⟩,⟨(R u56 Z1202 56),(R Z5095 u84 84),(R u56 Z1202 56),(R u56 Z1202 56)⟩,⟨(R Z2188 u122 122),(R Z5613 u117 117),(R Z2188 u122 122),(R Z2188 u122 122)⟩,⟨(R u126 Z3201 126),Z6811,(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨(R u7 Z340 7),(R (R (R Z4768 u12 12) u76 76) u90 90),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1560,(R Z5227 u93 93),Z1560,Z1560⟩,⟨(R u126 Z2394 126),Z5821,(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3451,Z6991,Z3451,Z3451⟩⟩,⟨⟨Z679,(R (R Z4857 u12 12) u76 76),Z679,Z679⟩,⟨(R u114 Z1757 114),(R Z5345 u90 90),(R u114 Z1757 114),(R u114 Z1757 114)⟩,⟨Z2660,Z6172,Z2660,Z2660⟩,⟨Z3647,(R Z7322 u28 28),Z3647,Z3647⟩⟩,⟨⟨Z973,(R (R Z4975 u93 93) u117 117),Z973,Z973⟩,⟨(R u40 Z1936 40),Z5481,(R u40 Z1936 40),(R u40 Z1936 40)⟩,⟨(R u57 Z2937 57),Z6512,(R u57 Z2937 57),(R u57 Z2937 57)⟩,⟨Z3864,(R Z7651 u28 28),Z3864,Z3864⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4455 u117 117),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z1313 u30 30),(R Z5127 u84 84),(R Z1313 u30 30),(R Z1313 u30 30)⟩,⟨(R u107 Z2237 107),Z5656,(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨(R (R Z3315 u120 120) u127 127),(R Z6846 u28 28),(R (R Z3315 u120 120) u127 127),(R (R Z3315 u120 120) u127 127)⟩⟩,⟨⟨(R u65 Z430 65),(R (R (R Z4788 u12 12) u76 76) u90 90),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1638,(R Z5257 u127 127),Z1638,Z1638⟩,⟨(R (R Z2477 u46 46) u64 64),Z5906,(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,⟨Z3503,Z7064,Z3503,Z3503⟩⟩,⟨⟨Z778,(R (R (R Z4888 u12 12) u76 76) u127 127),Z778,Z778⟩,⟨(R u40 Z1823 40),(R Z5375 u90 90),(R u40 Z1823 40),(R u40 Z1823 40)⟩,⟨(R u114 Z2695 114),Z6252,(R u114 Z2695 114),(R u114 Z2695 114)⟩,⟨Z3708,Z7458,Z3708,Z3708⟩⟩,⟨⟨(R Z1047 u23 23),Z5002,(R Z1047 u23 23),(R Z1047 u23 23)⟩,⟨(R u40 (R u7 Z1984 7) 40),(R Z5514 u93 93),(R u40 (R u7 Z1984 7) 40),(R u40 (R u7 Z1984 7) 40)⟩,⟨(R u121 Z2959 121),Z6600,(R u121 Z2959 121),(R u121 Z2959 121)⟩,⟨(R (R Z3973 u12 12) u76 76),(R Z7740 u28 28),(R (R Z3973 u12 12) u76 76),(R (R Z3973 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨(R (R (R Z191 u67 67) u76 76) u84 84),(R Z4707 u127 127),(R (R (R Z191 u67 67) u76 76) u84 84),(R (R (R Z191 u67 67) u76 76) u84 84)⟩,⟨Z1373,(R (R Z5168 u84 84) u117 117),Z1373,Z1373⟩,⟨(R u107 Z2273 107),(R Z5707 u127 127),(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨Z3355,Z6888,Z3355,Z3355⟩⟩,⟨⟨(R Z491 u90 90),(R (R (R Z4812 u12 12) u76 76) u127 127),(R Z491 u90 90),(R Z491 u90 90)⟩,⟨(R u1 Z1663 1),(R Z5294 u117 117),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u121 (R u114 Z2541 114) 121),Z6000,(R u121 (R u114 Z2541 114) 121),(R u121 (R u114 Z2541 114) 121)⟩,⟨Z3568,Z7096,Z3568,Z3568⟩⟩,⟨⟨(R u1 Z825 1),(R (R Z4920 u84 84) u127 127),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1852,(R Z5419 u93 93),Z1852,Z1852⟩,⟨Z2745,Z6345,Z2745,Z2745⟩,⟨Z3755,(R Z7524 u28 28),Z3755,Z3755⟩⟩,⟨⟨Z1107,Z5037,Z1107,Z1107⟩,⟨(R u40 Z2048 40),(R (R Z5538 u93 93) u117 117),(R u40 Z2048 40),(R u40 Z2048 40)⟩,⟨(R u121 Z3046 121),Z6713,(R u121 Z3046 121),(R u121 Z3046 121)⟩,⟨(R (R (R Z4047 u12 12) u76 76) u127 127),Z7801,(R (R (R Z4047 u12 12) u76 76) u127 127),(R (R (R Z4047 u12 12) u76 76) u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z4199 u93 93),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u87 (R u71 Z1169 71) 87),(R (R (R Z5074 u84 84) u90 90) u93 93),(R u87 (R u71 Z1169 71) 87),(R u87 (R u71 Z1169 71) 87)⟩,⟨(R Z2159 u46 46),(R (R Z5586 u93 93) u127 127),(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨Z3124,Z6791,Z3124,Z3124⟩⟩,⟨⟨(R (R Z296 u69 69) u72 72),(R (R (R Z4753 u12 12) u76 76) u84 84),(R (R Z296 u69 69) u72 72),(R (R Z296 u69 69) u72 72)⟩,⟨Z1461,(R (R Z5207 u90 90) u127 127),Z1461,Z1461⟩,⟨Z2342,Z5766,Z2342,Z2342⟩,⟨Z3422,Z6938,Z3422,Z3422⟩⟩,⟨⟨(R (R (R Z649 u69 69) u79 79) u93 93),(R (R Z4838 u12 12) u76 76),(R (R (R Z649 u69 69) u79 79) u93 93),(R (R (R Z649 u69 69) u79 79) u93 93)⟩,⟨(R Z1738 u50 50),(R (R Z5329 u90 90) u93 93),(R Z1738 u50 50),(R Z1738 u50 50)⟩,⟨Z2632,Z6104,Z2632,Z2632⟩,⟨Z3617,Z7159,Z3617,Z3617⟩⟩,⟨⟨(R u114 Z909 114),Z4958,(R u114 Z909 114),(R u114 Z909 114)⟩,⟨Z1902,(R Z5450 u117 117),Z1902,Z1902⟩,⟨(R u56 Z2879 56),Z6460,(R u56 Z2879 56),(R u56 Z2879 56)⟩,⟨Z3829,Z7603,Z3829,Z3829⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4373 u93 93),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1235,(R (R Z5101 u84 84) u127 127),Z1235,Z1235⟩,⟨(R u107 Z2221 107),(R Z5628 u117 117),(R u107 Z2221 107),(R u107 Z2221 107)⟩,⟨(R u126 Z3208 126),(R Z6819 u28 28),(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨(R u40 (R u7 Z344 7) 40),(R (R Z4773 u12 12) u76 76),(R u40 (R u7 Z344 7) 40),(R u40 (R u7 Z344 7) 40)⟩,⟨(R (R Z1579 u15 15) u23 23),Z5239,(R (R Z1579 u15 15) u23 23),(R (R Z1579 u15 15) u23 23)⟩,⟨Z2415,(R (R Z5834 u117 117) u127 127),Z2415,Z2415⟩,⟨Z3456,(R Z6995 u28 28),Z3456,Z3456⟩⟩,⟨⟨Z689,(R (R Z4863 u12 12) u76 76),Z689,Z689⟩,⟨(R Z1787 u43 43),(R (R Z5351 u90 90) u127 127),(R Z1787 u43 43),(R Z1787 u43 43)⟩,⟨Z2666,Z6188,Z2666,Z2666⟩,⟨Z3663,Z7412,Z3663,Z3663⟩⟩,⟨⟨Z980,Z4980,Z980,Z980⟩,⟨Z1957,(R Z5487 u127 127),Z1957,Z1957⟩,⟨(R u57 Z2941 57),Z6532,(R u57 Z2941 57),(R u57 Z2941 57)⟩,⟨Z3874,(R Z7691 u28 28),Z3874,Z3874⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4547,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1358,(R (R Z5137 u84 84) u127 127),Z1358,Z1358⟩,⟨(R u107 Z2241 107),Z5667,(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨Z3322,Z6854,Z3322,Z3322⟩⟩,⟨⟨Z447,(R (R (R Z4794 u12 12) u76 76) u90 90),Z447,Z447⟩,⟨Z1643,Z5263,Z1643,Z1643⟩,⟨Z2499,Z5950,Z2499,Z2499⟩,⟨Z3519,Z7071,Z3519,Z3519⟩⟩,⟨⟨(R (R Z783 u12 12) u15 15),(R (R (R Z4899 u12 12) u76 76) u117 117),(R (R Z783 u12 12) u15 15),(R (R Z783 u12 12) u15 15)⟩,⟨Z1828,(R (R Z5381 u90 90) u127 127),Z1828,Z1828⟩,⟨Z2720,Z6268,Z2720,Z2720⟩,⟨Z3725,Z7494,Z3725,Z3725⟩⟩,⟨⟨Z1076,Z5010,Z1076,Z1076⟩,⟨(R u7 Z1992 7),(R (R Z5520 u93 93) u127 127),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u121 Z2963 121),Z6628,(R u121 Z2963 121),(R u121 Z2963 121)⟩,⟨(R (R (R Z3985 u12 12) u76 76) u90 90),(R Z7746 u28 28),(R (R (R Z3985 u12 12) u76 76) u90 90),(R (R (R Z3985 u12 12) u76 76) u90 90)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z4734 u12 12) u76 76),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1379,(R (R Z5174 u84 84) u117 117),Z1379,Z1379⟩,⟨Z2280,Z5725,Z2280,Z2280⟩,⟨Z3373,Z6893,Z3373,Z3373⟩⟩,⟨⟨(R (R (R Z515 u12 12) u15 15) u43 43),(R (R (R Z4816 u12 12) u76 76) u93 93),(R (R (R Z515 u12 12) u15 15) u43 43),(R (R (R Z515 u12 12) u15 15) u43 43)⟩,⟨(R u1 Z1674 1),Z5305,(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R u114 Z2587 114),Z6020,(R u114 Z2587 114),(R u114 Z2587 114)⟩,⟨Z3574,Z7105,Z3574,Z3574⟩⟩,⟨⟨(R u65 Z840 65),(R Z4933 u117 117),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1859,(R Z5424 u93 93),Z1859,Z1859⟩,⟨(R u62 Z2781 62),Z6360,(R u62 Z2781 62),(R u62 Z2781 62)⟩,⟨Z3762,Z7563,Z3762,Z3762⟩⟩,⟨⟨Z1113,(R Z5047 u117 117),Z1113,Z1113⟩,⟨(R u57 Z2089 57),(R Z5544 u93 93),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u121 Z3059 121),Z6720,(R u121 Z3059 121),(R u121 Z3059 121)⟩,Z4071⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4247,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u87 (R u71 Z1175 71) 87),(R (R Z5080 u84 84) u90 90),(R u87 (R u71 Z1175 71) 87),(R u87 (R u71 Z1175 71) 87)⟩,⟨Z2171,(R Z5597 u127 127),Z2171,Z2171⟩,⟨(R u62 (R u57 Z3131 57) 62),Z6799,(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨(R u7 Z303 7),(R (R (R Z4757 u12 12) u76 76) u84 84),(R u7 Z303 7),(R u7 Z303 7)⟩,⟨(R Z1472 u30 30),Z5211,(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨(R u126 Z2380 126),Z5772,(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3428,Z6960,Z3428,Z3428⟩⟩,⟨⟨Z653,(R (R (R Z4845 u12 12) u76 76) u117 117),Z653,Z653⟩,⟨(R u114 Z1744 114),(R (R Z5335 u90 90) u93 93),(R u114 Z1744 114),(R u114 Z1744 114)⟩,⟨Z2642,Z6124,Z2642,Z2642⟩,⟨Z3632,(R Z7248 u28 28),Z3632,Z3632⟩⟩,⟨⟨(R Z940 u23 23),Z4964,(R Z940 u23 23),(R Z940 u23 23)⟩,⟨(R (R (R Z1921 u69 69) u103 103) u117 117),Z5457,(R (R (R Z1921 u69 69) u103 103) u117 117),(R (R (R Z1921 u69 69) u103 103) u117 117)⟩,⟨(R u56 (R u40 Z2890 40) 56),Z6480,(R u56 (R u40 Z2890 40) 56),(R u56 (R u40 Z2890 40) 56)⟩,⟨Z3840,Z7616,Z3840,Z3840⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z4405 u93 93) u117 117),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u57 Z1253 57),(R (R Z5108 u84 84) u93 93),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨(R u107 Z2225 107),(R Z5637 u127 127),(R u107 Z2225 107),(R u107 Z2225 107)⟩,⟨Z3231,Z6835,Z3231,Z3231⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z4779 u12 12) u76 76),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1614,(R Z5246 u127 127),Z1614,Z1614⟩,⟨(R (R Z2427 u15 15) u43 43),(R Z5852 u127 127),(R (R Z2427 u15 15) u43 43),(R (R Z2427 u15 15) u43 43)⟩,⟨Z3471,(R Z7043 u28 28),Z3471,Z3471⟩⟩,⟨⟨Z701,(R (R Z4876 u12 12) u76 76),Z701,Z701⟩,⟨(R u107 Z1793 107),(R (R Z5362 u90 90) u127 127),(R u107 Z1793 107),(R u107 Z1793 107)⟩,⟨Z2674,Z6208,Z2674,Z2674⟩,⟨Z3672,(R Z7434 u28 28),Z3672,Z3672⟩⟩,⟨⟨Z989,Z4986,Z989,Z989⟩,⟨Z1969,(R Z5499 u117 117),Z1969,Z1969⟩,⟨(R u57 Z2946 57),(R Z6563 u28 28),(R u57 Z2946 57),(R u57 Z2946 57)⟩,⟨Z3878,Z7703,Z3878,Z3878⟩⟩⟩,⟨⟨⟨(R Z162 u12 12),(R Z4587 u127 127),(R Z162 u12 12),(R Z162 u12 12)⟩,⟨(R Z1363 u28 28),(R Z5146 u84 84),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2256,(R Z5683 u117 117),Z2256,Z2256⟩,⟨Z3333,Z6865,Z3333,Z3333⟩⟩,⟨⟨Z460,(R (R (R Z4799 u12 12) u76 76) u93 93),Z460,Z460⟩,⟨Z1650,Z5270,Z1650,Z1650⟩,⟨(R Z2504 u104 104),Z5968,(R Z2504 u104 104),(R Z2504 u104 104)⟩,⟨Z3527,Z7078,Z3527,Z3527⟩⟩,⟨⟨(R (R Z808 u72 72) u79 79),(R (R Z4907 u84 84) u93 93),(R (R Z808 u72 72) u79 79),(R (R Z808 u72 72) u79 79)⟩,⟨Z1833,(R (R Z5399 u90 90) u117 117),Z1833,Z1833⟩,⟨Z2729,Z6292,Z2729,Z2729⟩,⟨Z3733,(R Z7502 u28 28),Z3733,Z3733⟩⟩,⟨⟨Z1083,Z5016,Z1083,Z1083⟩,⟨(R u7 Z1997 7),(R Z5525 u93 93),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u62 (R u57 Z2972 57) 62),Z6652,(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩,⟨(R (R Z3999 u12 12) u76 76),(R Z7753 u28 28),(R (R Z3999 u12 12) u76 76),(R (R Z3999 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨Z262,(R (R Z4738 u12 12) u76 76),Z262,Z262⟩,⟨Z1390,(R Z5185 u84 84),Z1390,Z1390⟩,⟨Z2295,(R Z5731 u127 127),Z2295,Z2295⟩,⟨Z3380,Z6898,Z3380,Z3380⟩⟩,⟨⟨(R u107 Z535 107),(R (R (R (R Z4822 u12 12) u76 76) u93 93) u117 117),(R u107 Z535 107),(R u107 Z535 107)⟩,⟨(R u65 Z1695 65),(R (R Z5313 u90 90) u93 93),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u114 Z2598 114),Z6036,(R u114 Z2598 114),(R u114 Z2598 114)⟩,⟨Z3589,Z7126,Z3589,Z3589⟩⟩,⟨⟨(R u65 Z851 65),(R Z4940 u90 90),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R Z1866 u104 104),(R (R Z5430 u93 93) u127 127),(R Z1866 u104 104),(R Z1866 u104 104)⟩,⟨(R u126 (R u114 Z2815 114) 126),Z6380,(R u126 (R u114 Z2815 114) 126),(R u126 (R u114 Z2815 114) 126)⟩,⟨Z3787,Z7579,Z3787,Z3787⟩⟩,⟨⟨Z1121,(R (R Z5057 u84 84) u90 90),Z1121,Z1121⟩,⟨(R u121 Z2115 121),(R (R Z5550 u93 93) u127 127),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R (R Z3093 u28 28) u64 64),Z6733,(R (R Z3093 u28 28) u64 64),(R (R Z3093 u28 28) u64 64)⟩,Z4093⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4119 u127 127),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1127,(R Z5062 u84 84),Z1127,Z1127⟩,⟨(R u121 (R u107 Z2125 107) 121),(R Z5567 u93 93),(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,⟨Z3115,Z6740,Z3115,Z3115⟩⟩,⟨⟨Z270,(R (R Z4744 u12 12) u76 76),Z270,Z270⟩,⟨(R (R (R Z1441 u76 76) u84 84) u90 90),(R Z5195 u90 90),(R (R (R Z1441 u76 76) u84 84) u90 90),(R (R (R Z1441 u76 76) u84 84) u90 90)⟩,⟨(R Z2318 u46 46),(R Z5743 u117 117),(R Z2318 u46 46),(R Z2318 u46 46)⟩,⟨Z3388,Z6923,Z3388,Z3388⟩⟩,⟨⟨(R Z620 u15 15),(R (R Z4828 u12 12) u76 76),(R Z620 u15 15),(R Z620 u15 15)⟩,⟨(R u65 Z1704 65),(R Z5319 u90 90),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R (R u114 Z2610 114) u122 122),Z6056,(R (R u114 Z2610 114) u122 122),(R (R u114 Z2610 114) u122 122)⟩,⟨Z3596,(R Z7133 u28 28),Z3596,Z3596⟩⟩,⟨⟨Z864,(R Z4950 u90 90),Z864,Z864⟩,⟨Z1879,Z5436,Z1879,Z1879⟩,⟨(R u56 Z2827 56),Z6416,(R u56 Z2827 56),(R u56 Z2827 56)⟩,⟨Z3806,(R Z7589 u28 28),Z3806,Z3806⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z4299 u90 90) u117 117),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u56 Z1197 56),(R Z5090 u84 84),(R u56 Z1197 56),(R u56 Z1197 56)⟩,⟨(R Z2185 u122 122),Z5609,(R Z2185 u122 122),(R Z2185 u122 122)⟩,⟨(R u126 Z3197 126),(R Z6808 u28 28),(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨(R u7 Z337 7),(R (R (R (R Z4764 u12 12) u76 76) u84 84) u117 117),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1553,(R Z5222 u93 93),Z1553,Z1553⟩,⟨(R u126 Z2390 126),(R Z5788 u127 127),(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3446,(R Z6982 u28 28),Z3446,Z3446⟩⟩,⟨⟨(R (R Z676 u30 30) u46 46),(R (R Z4852 u12 12) u76 76),(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨(R u114 Z1754 114),(R Z5341 u90 90),(R u114 Z1754 114),(R u114 Z1754 114)⟩,⟨Z2655,Z6136,Z2655,Z2655⟩,⟨Z3642,Z7298,Z3642,Z3642⟩⟩,⟨⟨(R u87 Z961 87),(R Z4971 u93 93),(R u87 Z961 87),(R u87 Z961 87)⟩,⟨(R u40 Z1928 40),Z5468,(R u40 Z1928 40),(R u40 Z1928 40)⟩,⟨(R u57 Z2933 57),Z6500,(R u57 Z2933 57),(R u57 Z2933 57)⟩,⟨Z3861,(R Z7643 u28 28),Z3861,Z3861⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4437,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R (R Z1310 u28 28) u30 30),(R Z5117 u84 84),(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨(R u107 Z2233 107),(R Z5652 u127 127),(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨(R u126 Z3302 126),(R Z6841 u28 28),(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨(R u65 Z424 65),(R (R (R (R Z4785 u12 12) u76 76) u90 90) u93 93),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1633,Z5253,Z1633,Z1633⟩,⟨Z2461,Z5886,Z2461,Z2461⟩,⟨Z3498,(R Z7058 u28 28),Z3498,Z3498⟩⟩,⟨⟨Z772,(R (R Z4884 u12 12) u76 76),Z772,Z772⟩,⟨(R u40 Z1819 40),(R Z5371 u90 90),(R u40 Z1819 40),(R u40 Z1819 40)⟩,⟨(R u56 Z2685 56),Z6240,(R u56 Z2685 56),(R u56 Z2685 56)⟩,⟨Z3691,(R Z7447 u28 28),Z3691,Z3691⟩⟩,⟨⟨Z1041,Z4992,Z1041,Z1041⟩,⟨Z1975,(R Z5510 u93 93),Z1975,Z1975⟩,⟨(R u121 Z2956 121),Z6588,(R u121 Z2956 121),(R u121 Z2956 121)⟩,⟨Z3883,Z7732,Z3883,Z3883⟩⟩⟩,⟨⟨⟨(R (R (R (R Z188 u67 67) u72 72) u76 76) u84 84),(R Z4647 u127 127),(R (R (R (R Z188 u67 67) u72 72) u76 76) u84 84),(R (R (R (R Z188 u67 67) u72 72) u76 76) u84 84)⟩,⟨Z1369,(R Z5155 u84 84),Z1369,Z1369⟩,⟨(R u107 Z2269 107),(R Z5698 u117 117),(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨Z3351,Z6884,Z3351,Z3351⟩⟩,⟨⟨(R Z488 u76 76),(R (R Z4805 u12 12) u76 76),(R Z488 u76 76),(R Z488 u76 76)⟩,⟨Z1656,Z5287,Z1656,Z1656⟩,⟨(R u57 Z2521 57),Z5988,(R u57 Z2521 57),(R u57 Z2521 57)⟩,⟨Z3563,Z7084,Z3563,Z3563⟩⟩,⟨⟨(R u1 Z817 1),(R Z4916 u84 84),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1846,(R (R (R Z5414 u90 90) u117 117) u127 127),Z1846,Z1846⟩,⟨Z2741,Z6324,Z2741,Z2741⟩,⟨Z3741,Z7520,Z3741,Z3741⟩⟩,⟨⟨(R Z1101 u30 30),(R Z5032 u117 117),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨(R u56 (R u40 Z2042 40) 56),(R Z5534 u93 93),(R u56 (R u40 Z2042 40) 56),(R u56 (R u40 Z2042 40) 56)⟩,⟨(R u57 Z3029 57),Z6700,(R u57 Z3029 57),(R u57 Z3029 57)⟩,⟨(R (R (R Z4035 u12 12) u76 76) u117 117),Z7778,(R (R (R Z4035 u12 12) u76 76) u117 117),(R (R (R Z4035 u12 12) u76 76) u117 117)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R (R Z4187 u84 84) u127 127),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u87 (R u71 Z1163 71) 87),(R Z5071 u84 84),(R u87 (R u71 Z1163 71) 87),(R u87 (R u71 Z1163 71) 87)⟩,⟨Z2140,(R (R Z5577 u93 93) u117 117),Z2140,Z2140⟩,⟨(R Z3119 u122 122),Z6780,(R Z3119 u122 122),(R Z3119 u122 122)⟩⟩,⟨⟨Z293,(R (R (R Z4750 u12 12) u76 76) u127 127),Z293,Z293⟩,⟨(R (R Z1445 u76 76) u84 84),(R Z5201 u90 90),(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,⟨Z2323,(R Z5752 u127 127),Z2323,Z2323⟩,⟨Z3415,Z6933,Z3415,Z3415⟩⟩,⟨⟨Z632,(R (R (R Z4834 u12 12) u76 76) u117 117),Z632,Z632⟩,⟨Z1723,(R (R Z5326 u90 90) u127 127),Z1723,Z1723⟩,⟨Z2619,Z6088,Z2619,Z2619⟩,⟨Z3614,Z7145,Z3614,Z3614⟩⟩,⟨⟨Z885,Z4954,Z885,Z885⟩,⟨Z1894,(R Z5442 u127 127),Z1894,Z1894⟩,⟨Z2836,Z6440,Z2836,Z2836⟩,⟨Z3826,(R Z7594 u28 28),Z3826,Z3826⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4313 u93 93),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z1203 u23 23),(R Z5097 u84 84),(R Z1203 u23 23),(R Z1203 u23 23)⟩,⟨(R u107 Z2217 107),Z5615,(R u107 Z2217 107),(R u107 Z2217 107)⟩,⟨(R u126 Z3202 126),Z6814,(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨(R u40 (R u7 Z341 7) 40),(R (R (R Z4770 u12 12) u76 76) u93 93),(R u40 (R u7 Z341 7) 40),(R u40 (R u7 Z341 7) 40)⟩,⟨Z1566,(R (R Z5231 u93 93) u117 117),Z1566,Z1566⟩,⟨Z2401,(R Z5828 u117 117),Z2401,Z2401⟩,⟨Z3452,(R Z6992 u28 28),Z3452,Z3452⟩⟩,⟨⟨Z680,(R (R (R Z4858 u12 12) u76 76) u127 127),Z680,Z680⟩,⟨(R u114 Z1758 114),(R Z5347 u90 90),(R u114 Z1758 114),(R u114 Z1758 114)⟩,⟨Z2661,Z6176,Z2661,Z2661⟩,⟨Z3649,(R Z7343 u28 28),Z3649,Z3649⟩⟩,⟨⟨Z974,(R Z4977 u93 93),Z974,Z974⟩,⟨(R u40 Z1937 40),Z5483,(R u40 Z1937 40),(R u40 Z1937 40)⟩,⟨(R u57 Z2938 57),Z6524,(R u57 Z2938 57),(R u57 Z2938 57)⟩,⟨Z3866,(R Z7688 u28 28),Z3866,Z3866⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4467 u127 127),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R (R Z1314 u28 28) u30 30),(R Z5128 u84 84),(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,⟨(R u107 Z2238 107),(R Z5659 u117 117),(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨Z3317,(R Z6847 u28 28),Z3317,Z3317⟩⟩,⟨⟨(R u65 Z431 65),(R (R (R Z4789 u12 12) u76 76) u90 90),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1639,Z5258,Z1639,Z1639⟩,⟨Z2484,Z5918,Z2484,Z2484⟩,⟨Z3505,Z7067,Z3505,Z3505⟩⟩,⟨⟨(R (R Z779 u12 12) u15 15),(R (R (R Z4894 u12 12) u76 76) u117 117),(R (R Z779 u12 12) u15 15),(R (R Z779 u12 12) u15 15)⟩,⟨(R u40 Z1824 40),(R Z5377 u90 90),(R u40 Z1824 40),(R u40 Z1824 40)⟩,⟨Z2700,(R Z6256 u28 28),Z2700,Z2700⟩,⟨Z3710,Z7460,Z3710,Z3710⟩⟩,⟨⟨(R Z1049 u23 23),Z5005,(R Z1049 u23 23),(R Z1049 u23 23)⟩,⟨(R u40 (R u7 Z1986 7) 40),(R Z5516 u93 93),(R u40 (R u7 Z1986 7) 40),(R u40 (R u7 Z1986 7) 40)⟩,⟨(R u121 Z2960 121),Z6604,(R u121 Z2960 121),(R u121 Z2960 121)⟩,⟨(R (R Z3975 u12 12) u76 76),(R Z7741 u28 28),(R (R Z3975 u12 12) u76 76),(R (R Z3975 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨(R (R (R (R Z192 u67 67) u72 72) u76 76) u84 84),(R Z4715 u117 117),(R (R (R (R Z192 u67 67) u72 72) u76 76) u84 84),(R (R (R (R Z192 u67 67) u72 72) u76 76) u84 84)⟩,⟨Z1374,(R Z5170 u84 84),Z1374,Z1374⟩,⟨(R u107 Z2274 107),(R Z5713 u117 117),(R u107 Z2274 107),(R u107 Z2274 107)⟩,⟨Z3357,Z6889,Z3357,Z3357⟩⟩,⟨⟨(R (R Z492 u76 76) u90 90),(R (R (R Z4813 u12 12) u76 76) u93 93),(R (R Z492 u76 76) u90 90),(R (R Z492 u76 76) u90 90)⟩,⟨(R u1 Z1666 1),Z5296,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u121 (R u114 Z2542 114) 121),Z6004,(R u121 (R u114 Z2542 114) 121),(R u121 (R u114 Z2542 114) 121)⟩,⟨Z3569,(R Z7097 u28 28),Z3569,Z3569⟩⟩,⟨⟨(R u1 Z827 1),Z4922,(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1853,(R Z5420 u93 93),Z1853,Z1853⟩,⟨Z2772,Z6348,Z2772,Z2772⟩,⟨Z3756,(R Z7527 u28 28),Z3756,Z3756⟩⟩,⟨⟨Z1108,(R Z5038 u117 117),Z1108,Z1108⟩,⟨(R u56 (R u40 Z2049 40) 56),(R Z5540 u93 93),(R u56 (R u40 Z2049 40) 56),(R u56 (R u40 Z2049 40) 56)⟩,⟨(R u121 (R u107 Z3047 107) 121),Z6715,(R u121 (R u107 Z3047 107) 121),(R u121 (R u107 Z3047 107) 121)⟩,⟨Z4055,Z7817,Z4055,Z4055⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4201,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u87 (R u71 Z1171 71) 87),(R (R Z5076 u84 84) u90 90),(R u87 (R u71 Z1171 71) 87),(R u87 (R u71 Z1171 71) 87)⟩,⟨(R Z2161 u46 46),Z5588,(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨(R u62 (R u57 Z3125 57) 62),Z6793,(R u62 (R u57 Z3125 57) 62),(R u62 (R u57 Z3125 57) 62)⟩⟩,⟨⟨(R (R Z297 u69 69) u72 72),(R (R (R (R Z4754 u12 12) u76 76) u84 84) u93 93),(R (R Z297 u69 69) u72 72),(R (R Z297 u69 69) u72 72)⟩,⟨(R Z1469 u30 30),(R Z5208 u93 93),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨Z2344,(R Z5767 u127 127),Z2344,Z2344⟩,⟨Z3424,Z6942,Z3424,Z3424⟩⟩,⟨⟨(R (R Z650 u69 69) u93 93),(R (R Z4839 u12 12) u76 76),(R (R Z650 u69 69) u93 93),(R (R Z650 u69 69) u93 93)⟩,⟨Z1740,(R (R Z5330 u90 90) u93 93),Z1740,Z1740⟩,⟨Z2633,Z6108,Z2633,Z2633⟩,⟨Z3618,Z7169,Z3618,Z3618⟩⟩,⟨⟨(R (R Z911 u84 84) u90 90),Z4959,(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R (R Z1918 u103 103) u117 117),(R Z5453 u127 127),(R (R Z1918 u103 103) u117 117),(R (R Z1918 u103 103) u117 117)⟩,⟨(R u56 Z2882 56),Z6464,(R u56 Z2882 56),(R u56 Z2882 56)⟩,⟨Z3830,Z7605,Z3830,Z3830⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4379 u93 93),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u57 Z1239 57),(R (R Z5103 u84 84) u93 93),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u107 Z2222 107),Z5630,(R u107 Z2222 107),(R u107 Z2222 107)⟩,⟨(R u126 Z3209 126),(R Z6829 u28 28),(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨Z387,(R (R Z4774 u12 12) u76 76),Z387,Z387⟩,⟨(R u87 Z1584 87),Z5240,(R u87 Z1584 87),(R u87 Z1584 87)⟩,⟨(R (R Z2423 u15 15) u43 43),(R Z5843 u117 117),(R (R Z2423 u15 15) u43 43),(R (R Z2423 u15 15) u43 43)⟩,⟨Z3458,(R Z6997 u28 28),Z3458,Z3458⟩⟩,⟨⟨Z690,(R (R (R Z4864 u12 12) u76 76) u117 117),Z690,Z690⟩,⟨Z1788,(R Z5352 u90 90),Z1788,Z1788⟩,⟨(R u56 Z2671 56),Z6192,(R u56 Z2671 56),(R u56 Z2671 56)⟩,⟨Z3665,(R Z7413 u28 28),Z3665,Z3665⟩⟩,⟨⟨Z982,Z4981,Z982,Z982⟩,⟨Z1959,Z5489,Z1959,Z1959⟩,⟨(R u57 Z2943 57),(R Z6533 u28 28),(R u57 Z2943 57),(R u57 Z2943 57)⟩,⟨Z3875,(R Z7693 u28 28),Z3875,Z3875⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4551 u127 127),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1359,(R Z5140 u84 84),Z1359,Z1359⟩,⟨Z2242,(R Z5668 u117 117),Z2242,Z2242⟩,⟨Z3323,Z6856,Z3323,Z3323⟩⟩,⟨⟨Z450,(R (R (R (R Z4795 u12 12) u76 76) u90 90) u117 117),Z450,Z450⟩,⟨Z1644,(R Z5264 u117 117),Z1644,Z1644⟩,⟨(R Z2501 u104 104),Z5956,(R Z2501 u104 104),(R Z2501 u104 104)⟩,⟨Z3521,(R Z7072 u28 28),Z3521,Z3521⟩⟩,⟨⟨Z800,(R (R (R (R Z4900 u12 12) u76 76) u117 117) u127 127),Z800,Z800⟩,⟨(R u40 Z1829 40),(R (R Z5393 u90 90) u117 117),(R u40 Z1829 40),(R u40 Z1829 40)⟩,⟨Z2722,Z6272,Z2722,Z2722⟩,⟨Z3727,Z7497,Z3727,Z3727⟩⟩,⟨⟨Z1077,(R Z5011 u127 127),Z1077,Z1077⟩,⟨(R u7 Z1993 7),(R Z5521 u93 93),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R (R u121 Z2964 121) u122 122),Z6632,(R (R u121 Z2964 121) u122 122),(R (R u121 Z2964 121) u122 122)⟩,⟨(R (R (R Z3987 u12 12) u76 76) u90 90),(R Z7747 u28 28),(R (R (R Z3987 u12 12) u76 76) u90 90),(R (R (R Z3987 u12 12) u76 76) u90 90)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R (R (R Z4735 u12 12) u76 76) u90 90),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1381,(R Z5176 u84 84),Z1381,Z1381⟩,⟨Z2282,Z5727,Z2282,Z2282⟩,⟨Z3375,Z6894,Z3375,Z3375⟩⟩,⟨⟨(R (R Z517 u12 12) u43 43),(R (R (R Z4818 u12 12) u76 76) u93 93),(R (R Z517 u12 12) u43 43),(R (R Z517 u12 12) u43 43)⟩,⟨(R u65 Z1689 65),(R Z5308 u117 117),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u114 Z2589 114),Z6024,(R u114 Z2589 114),(R u114 Z2589 114)⟩,⟨Z3575,Z7107,Z3575,Z3575⟩⟩,⟨⟨(R u65 Z843 65),Z4935,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1860,(R Z5426 u93 93),Z1860,Z1860⟩,⟨(R u62 (R u56 Z2786 56) 62),(R Z6364 u28 28),(R u62 (R u56 Z2786 56) 62),(R u62 (R u56 Z2786 56) 62)⟩,⟨Z3763,Z7566,Z3763,Z3763⟩⟩,⟨⟨Z1114,(R Z5050 u127 127),Z1114,Z1114⟩,⟨(R u57 Z2100 57),(R Z5546 u93 93),(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u121 (R u107 Z3060 107) 121),(R Z6721 u28 28),(R u121 (R u107 Z3060 107) 121),(R u121 (R u107 Z3060 107) 121)⟩,Z4079⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4251 u127 127),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u87 Z1177 87),(R (R Z5081 u84 84) u90 90),(R u87 Z1177 87),(R u87 Z1177 87)⟩,⟨Z2173,Z5598,Z2173,Z2173⟩,⟨(R u126 (R u121 Z3156 121) 126),Z6802,(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨(R u7 Z306 7),(R (R (R Z4758 u12 12) u76 76) u84 84),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u126 Z1541 126),Z5212,(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R u126 Z2382 126),(R Z5773 u127 127),(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3430,(R Z6961 u28 28),Z3430,Z3430⟩⟩,⟨⟨Z654,(R (R Z4847 u12 12) u76 76),Z654,Z654⟩,⟨(R u114 Z1746 114),(R (R (R Z5336 u90 90) u93 93) u117 117),(R u114 Z1746 114),(R u114 Z1746 114)⟩,⟨Z2645,Z6127,Z2645,Z2645⟩,⟨Z3633,(R Z7255 u28 28),Z3633,Z3633⟩⟩,⟨⟨(R Z942 u23 23),(R Z4965 u127 127),(R Z942 u23 23),(R Z942 u23 23)⟩,⟨(R (R Z1922 u69 69) u117 117),(R Z5460 u117 117),(R (R Z1922 u69 69) u117 117),(R (R Z1922 u69 69) u117 117)⟩,⟨(R u56 Z2891 56),Z6484,(R u56 Z2891 56),(R u56 Z2891 56)⟩,⟨Z3854,Z7628,Z3854,Z3854⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4407 u93 93) u117 117),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u121 Z1276 121),(R (R Z5110 u84 84) u93 93),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u107 Z2226 107),(R Z5643 u117 117),(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨(R Z3232 u64 64),Z6837,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R u65 Z415 65),(R (R (R Z4780 u12 12) u76 76) u117 117),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z5247,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R u107 Z2428 107),(R Z5864 u117 117),(R u107 Z2428 107),(R u107 Z2428 107)⟩,⟨Z3472,Z7049,Z3472,Z3472⟩⟩,⟨⟨Z702,(R (R Z4878 u12 12) u76 76),Z702,Z702⟩,⟨(R u107 Z1799 107),(R Z5363 u90 90),(R u107 Z1799 107),(R u107 Z1799 107)⟩,⟨Z2675,Z6212,Z2675,Z2675⟩,⟨Z3675,Z7442,Z3675,Z3675⟩⟩,⟨⟨(R Z992 u28 28),(R Z4987 u117 117),(R Z992 u28 28),(R Z992 u28 28)⟩,⟨(R Z1971 u104 104),(R Z5502 u127 127),(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨(R u57 Z2947 57),(R Z6568 u28 28),(R u57 Z2947 57),(R u57 Z2947 57)⟩,⟨Z3879,Z7716,Z3879,Z3879⟩⟩⟩,⟨⟨⟨(R Z163 u12 12),(R Z4633 u117 117),(R Z163 u12 12),(R Z163 u12 12)⟩,⟨(R Z1364 u28 28),(R Z5149 u84 84),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2259,(R Z5686 u127 127),Z2259,Z2259⟩,⟨Z3335,Z6867,Z3335,Z3335⟩⟩,⟨⟨(R Z462 u12 12),(R (R Z4800 u12 12) u76 76),(R Z462 u12 12),(R Z462 u12 12)⟩,⟨Z1651,(R Z5273 u117 117),Z1651,Z1651⟩,⟨(R Z2505 u104 104),Z5972,(R Z2505 u104 104),(R Z2505 u104 104)⟩,⟨Z3531,Z7080,Z3531,Z3531⟩⟩,⟨⟨(R (R (R Z809 u72 72) u76 76) u79 79),(R Z4909 u84 84),(R (R (R Z809 u72 72) u76 76) u79 79),(R (R (R Z809 u72 72) u76 76) u79 79)⟩,⟨Z1834,(R Z5401 u90 90),Z1834,Z1834⟩,⟨Z2731,Z6300,Z2731,Z2731⟩,⟨Z3735,Z7508,Z3735,Z3735⟩⟩,⟨⟨Z1088,(R Z5017 u117 117),Z1088,Z1088⟩,⟨(R u40 Z2031 40),(R Z5527 u93 93),(R u40 Z2031 40),(R u40 Z2031 40)⟩,⟨Z3018,Z6660,Z3018,Z3018⟩,⟨(R (R Z4011 u12 12) u76 76),(R Z7757 u28 28),(R (R Z4011 u12 12) u76 76),(R (R Z4011 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨Z265,(R (R Z4739 u12 12) u76 76),Z265,Z265⟩,⟨Z1391,(R (R Z5188 u84 84) u117 117),Z1391,Z1391⟩,⟨Z2308,Z5733,Z2308,Z2308⟩,⟨Z3382,Z6899,Z3382,Z3382⟩⟩,⟨⟨(R (R (R Z540 u67 67) u76 76) u79 79),(R (R (R Z4824 u12 12) u76 76) u93 93),(R (R (R Z540 u67 67) u76 76) u79 79),(R (R (R Z540 u67 67) u76 76) u79 79)⟩,⟨(R u65 Z1698 65),(R Z5314 u90 90),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u114 Z2602 114),Z6040,(R u114 Z2602 114),(R u114 Z2602 114)⟩,⟨Z3591,Z7127,Z3591,Z3591⟩⟩,⟨⟨(R u65 Z853 65),(R Z4941 u90 90),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1868,Z5431,Z1868,Z1868⟩,⟨(R u126 (R u114 Z2816 114) 126),Z6400,(R u126 (R u114 Z2816 114) 126),(R u126 (R u114 Z2816 114) 126)⟩,⟨Z3789,Z7581,Z3789,Z3789⟩⟩,⟨⟨Z1123,(R Z5058 u84 84),Z1123,Z1123⟩,⟨(R u121 Z2117 121),(R Z5559 u93 93),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R (R Z3094 u28 28) u64 64),Z6734,(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩,Z4095⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z4127 u84 84) u90 90),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1128,(R Z5065 u84 84),Z1128,Z1128⟩,⟨(R u121 Z2126 121),(R (R Z5568 u93 93) u117 117),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3116,Z6741,Z3116,Z3116⟩⟩,⟨⟨Z290,(R (R Z4746 u12 12) u76 76),Z290,Z290⟩,⟨(R (R Z1442 u84 84) u90 90),(R Z5196 u90 90),(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨(R Z2319 u46 46),(R Z5746 u127 127),(R Z2319 u46 46),(R Z2319 u46 46)⟩,⟨Z3390,Z6924,Z3390,Z3390⟩⟩,⟨⟨(R Z621 u15 15),(R (R Z4830 u12 12) u76 76),(R Z621 u15 15),(R Z621 u15 15)⟩,⟨Z1706,(R Z5320 u90 90),Z1706,Z1706⟩,⟨(R (R u114 Z2611 114) u122 122),Z6060,(R (R u114 Z2611 114) u122 122),(R (R u114 Z2611 114) u122 122)⟩,⟨Z3610,(R Z7134 u28 28),Z3610,Z3610⟩⟩,⟨⟨Z866,(R (R Z4951 u90 90) u127 127),Z866,Z866⟩,⟨Z1885,Z5438,Z1885,Z1885⟩,⟨(R u56 Z2828 56),Z6420,(R u56 Z2828 56),(R u56 Z2828 56)⟩,⟨Z3808,(R Z7590 u28 28),Z3808,Z3808⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4307 u90 90),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u56 Z1200 56),(R Z5091 u84 84),(R u56 Z1200 56),(R u56 Z1200 56)⟩,⟨(R Z2186 u122 122),Z5610,(R Z2186 u122 122),(R Z2186 u122 122)⟩,⟨(R u126 Z3198 126),Z6809,(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨(R u40 (R u7 Z338 7) 40),(R (R (R Z4766 u12 12) u76 76) u84 84),(R u40 (R u7 Z338 7) 40),(R u40 (R u7 Z338 7) 40)⟩,⟨Z1554,(R Z5223 u93 93),Z1554,Z1554⟩,⟨(R u126 Z2391 126),Z5818,(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3447,Z6988,Z3447,Z3447⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R (R Z4854 u12 12) u76 76),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨(R u114 Z1755 114),(R Z5342 u90 90),(R u114 Z1755 114),(R u114 Z1755 114)⟩,⟨Z2658,Z6148,Z2658,Z2658⟩,⟨Z3644,Z7299,Z3644,Z3644⟩⟩,⟨⟨(R (R Z967 u67 67) u84 84),(R Z4972 u93 93),(R (R Z967 u67 67) u84 84),(R (R Z967 u67 67) u84 84)⟩,⟨Z1931,(R Z5469 u117 117),Z1931,Z1931⟩,⟨(R u57 Z2935 57),Z6504,(R u57 Z2935 57),(R u57 Z2935 57)⟩,⟨Z3862,(R Z7648 u28 28),Z3862,Z3862⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4439,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R (R Z1311 u28 28) u30 30),(R Z5119 u84 84),(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨(R u107 Z2234 107),Z5653,(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨(R u126 Z3303 126),(R Z6842 u28 28),(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨(R u65 Z427 65),(R (R (R Z4786 u12 12) u76 76) u90 90),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1635,(R Z5254 u117 117),Z1635,Z1635⟩,⟨(R u40 Z2463 40),Z5890,(R u40 Z2463 40),(R u40 Z2463 40)⟩,⟨Z3500,Z7059,Z3500,Z3500⟩⟩,⟨⟨Z773,(R (R (R Z4885 u12 12) u76 76) u117 117),Z773,Z773⟩,⟨Z1820,(R (R Z5372 u90 90) u127 127),Z1820,Z1820⟩,⟨Z2686,Z6244,Z2686,Z2686⟩,⟨Z3696,(R Z7449 u28 28),Z3696,Z3696⟩⟩,⟨⟨(R Z1044 u23 23),Z4995,(R Z1044 u23 23),(R Z1044 u23 23)⟩,⟨(R Z1976 u104 104),(R Z5511 u93 93),(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨(R u121 Z2957 121),Z6592,(R u121 Z2957 121),(R u121 Z2957 121)⟩,⟨Z3885,(R Z7737 u28 28),Z3885,Z3885⟩⟩⟩,⟨⟨⟨(R (R (R Z189 u67 67) u72 72) u76 76),(R Z4659 u117 117),(R (R (R Z189 u67 67) u72 72) u76 76),(R (R (R Z189 u67 67) u72 72) u76 76)⟩,⟨Z1370,(R (R Z5156 u84 84) u127 127),Z1370,Z1370⟩,⟨(R u107 Z2270 107),(R Z5701 u127 127),(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨Z3352,Z6885,Z3352,Z3352⟩⟩,⟨⟨(R (R Z489 u76 76) u90 90),(R (R Z4806 u12 12) u76 76),(R (R Z489 u76 76) u90 90),(R (R Z489 u76 76) u90 90)⟩,⟨Z1658,(R Z5288 u117 117),Z1658,Z1658⟩,⟨(R u57 Z2522 57),(R Z5992 u28 28),(R u57 Z2522 57),(R u57 Z2522 57)⟩,⟨Z3564,(R Z7085 u28 28),Z3564,Z3564⟩⟩,⟨⟨(R u1 Z821 1),(R (R Z4917 u84 84) u117 117),(R u1 Z821 1),(R u1 Z821 1)⟩,⟨Z1847,(R (R Z5417 u90 90) u127 127),Z1847,Z1847⟩,⟨Z2743,Z6328,Z2743,Z2743⟩,⟨Z3750,Z7521,Z3750,Z3750⟩⟩,⟨⟨Z1103,Z5034,Z1103,Z1103⟩,⟨(R u56 (R u40 Z2044 40) 56),(R Z5535 u93 93),(R u56 (R u40 Z2044 40) 56),(R u56 (R u40 Z2044 40) 56)⟩,⟨(R u57 Z3031 57),Z6708,(R u57 Z3031 57),(R u57 Z3031 57)⟩,⟨(R (R Z4041 u12 12) u76 76),Z7791,(R (R Z4041 u12 12) u76 76),(R (R Z4041 u12 12) u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z4191 u90 90),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u87 (R u71 Z1165 71) 87),(R (R Z5072 u84 84) u127 127),(R u87 (R u71 Z1165 71) 87),(R u87 (R u71 Z1165 71) 87)⟩,⟨Z2151,(R (R Z5580 u93 93) u127 127),Z2151,Z2151⟩,⟨(R Z3120 u122 122),Z6782,(R Z3120 u122 122),(R Z3120 u122 122)⟩⟩,⟨⟨(R (R Z294 u69 69) u72 72),(R (R (R Z4751 u12 12) u76 76) u84 84),(R (R Z294 u69 69) u72 72),(R (R Z294 u69 69) u72 72)⟩,⟨(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R Z5204 u90 90) u117 117),(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90)⟩,⟨Z2330,Z5763,Z2330,Z2330⟩,⟨Z3417,(R Z6936 u28 28),Z3417,Z3417⟩⟩,⟨⟨(R (R (R Z646 u69 69) u79 79) u93 93),(R (R Z4836 u12 12) u76 76),(R (R (R Z646 u69 69) u79 79) u93 93),(R (R (R Z646 u69 69) u79 79) u93 93)⟩,⟨Z1734,(R (R Z5327 u90 90) u93 93),Z1734,Z1734⟩,⟨Z2620,Z6092,Z2620,Z2620⟩,⟨Z3615,Z7146,Z3615,Z3615⟩⟩,⟨⟨(R Z887 u50 50),Z4955,(R Z887 u50 50),(R Z887 u50 50)⟩,⟨Z1895,Z5443,Z1895,Z1895⟩,⟨Z2839,Z6448,Z2839,Z2839⟩,⟨Z3827,(R Z7595 u28 28),Z3827,Z3827⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4367 u127 127),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u87 Z1210 87),(R (R Z5098 u84 84) u117 117),(R u87 Z1210 87),(R u87 Z1210 87)⟩,⟨(R u107 Z2219 107),(R Z5616 u127 127),(R u107 Z2219 107),(R u107 Z2219 107)⟩,⟨(R u126 Z3203 126),Z6816,(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨(R u7 Z342 7),(R (R Z4771 u12 12) u76 76),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R (R Z1574 u15 15) u23 23),(R Z5233 u93 93),(R (R Z1574 u15 15) u23 23),(R (R Z1574 u15 15) u23 23)⟩,⟨Z2404,(R Z5831 u127 127),Z2404,Z2404⟩,⟨Z3454,(R Z6993 u28 28),Z3454,Z3454⟩⟩,⟨⟨Z683,(R (R Z4860 u12 12) u76 76),Z683,Z683⟩,⟨Z1760,(R (R Z5348 u90 90) u117 117),Z1760,Z1760⟩,⟨Z2663,Z6180,Z2663,Z2663⟩,⟨Z3651,(R Z7358 u28 28),Z3651,Z3651⟩⟩,⟨⟨Z976,(R (R Z4978 u93 93) u127 127),Z976,Z976⟩,⟨(R Z1949 u46 46),(R Z5484 u117 117),(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨(R u57 Z2939 57),Z6525,(R u57 Z2939 57),(R u57 Z2939 57)⟩,⟨Z3868,(R Z7689 u28 28),Z3868,Z3868⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4527,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1341,(R Z5133 u84 84),Z1341,Z1341⟩,⟨(R u107 Z2239 107),Z5661,(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨Z3318,Z6849,Z3318,Z3318⟩⟩,⟨⟨Z436,(R (R (R Z4791 u12 12) u76 76) u90 90),Z436,Z436⟩,⟨Z1640,Z5260,Z1640,Z1640⟩,⟨Z2487,Z5930,Z2487,Z2487⟩,⟨Z3509,Z7068,Z3509,Z3509⟩⟩,⟨⟨(R (R Z780 u12 12) u15 15),(R (R Z4896 u12 12) u76 76),(R (R Z780 u12 12) u15 15),(R (R Z780 u12 12) u15 15)⟩,⟨(R u40 Z1825 40),(R (R Z5378 u90 90) u117 117),(R u40 Z1825 40),(R u40 Z1825 40)⟩,⟨(R u114 Z2706 114),Z6260,(R u114 Z2706 114),(R u114 Z2706 114)⟩,⟨Z3713,Z7490,Z3713,Z3713⟩⟩,⟨⟨(R u87 Z1050 87),Z5007,(R u87 Z1050 87),(R u87 Z1050 87)⟩,⟨(R u40 (R u7 Z1987 7) 40),(R (R Z5517 u93 93) u117 117),(R u40 (R u7 Z1987 7) 40),(R u40 (R u7 Z1987 7) 40)⟩,⟨(R u121 Z2961 121),Z6608,(R u121 Z2961 121),(R u121 Z2961 121)⟩,⟨(R (R (R Z3979 u12 12) u76 76) u84 84),(R Z7742 u28 28),(R (R (R Z3979 u12 12) u76 76) u84 84),(R (R (R Z3979 u12 12) u76 76) u84 84)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4731 u127 127),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1375,(R (R Z5171 u84 84) u127 127),Z1375,Z1375⟩,⟨(R u107 Z2276 107),Z5715,(R u107 Z2276 107),(R u107 Z2276 107)⟩,⟨Z3359,Z6890,Z3359,Z3359⟩⟩,⟨⟨Z493,(R (R (R Z4814 u12 12) u76 76) u93 93),Z493,Z493⟩,⟨(R u1 Z1669 1),(R Z5297 u127 127),(R u1 Z1669 1),(R u1 Z1669 1)⟩,⟨(R u121 Z2547 121),Z6008,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3570,Z7100,Z3570,Z3570⟩⟩,⟨⟨(R u1 Z828 1),(R Z4923 u93 93),(R u1 Z828 1),(R u1 Z828 1)⟩,⟨Z1854,(R Z5421 u93 93),Z1854,Z1854⟩,⟨(R u62 (R u56 Z2774 56) 62),Z6352,(R u62 (R u56 Z2774 56) 62),(R u62 (R u56 Z2774 56) 62)⟩,⟨Z3757,(R Z7529 u28 28),Z3757,Z3757⟩⟩,⟨⟨Z1110,Z5040,Z1110,Z1110⟩,⟨(R u40 Z2052 40),(R (R Z5541 u93 93) u127 127),(R u40 Z2052 40),(R u40 Z2052 40)⟩,⟨(R u121 Z3048 121),Z6716,(R u121 Z3048 121),(R u121 Z3048 121)⟩,⟨(R Z4067 u93 93),Z7842,(R Z4067 u93 93),(R Z4067 u93 93)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4203,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u87 (R u71 Z1172 71) 87),(R (R Z5077 u84 84) u90 90),(R u87 (R u71 Z1172 71) 87),(R u87 (R u71 Z1172 71) 87)⟩,⟨(R Z2162 u46 46),Z5591,(R Z2162 u46 46),(R Z2162 u46 46)⟩,⟨(R u62 (R u57 Z3129 57) 62),Z6795,(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩⟩,⟨⟨(R Z298 u69 69),(R (R (R Z4755 u12 12) u76 76) u84 84),(R Z298 u69 69),(R Z298 u69 69)⟩,⟨(R Z1470 u30 30),Z5209,(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨Z2346,Z5769,Z2346,Z2346⟩,⟨Z3425,(R Z6949 u28 28),Z3425,Z3425⟩⟩,⟨⟨(R (R (R Z651 u69 69) u79 79) u93 93),(R (R Z4842 u12 12) u76 76),(R (R (R Z651 u69 69) u79 79) u93 93),(R (R (R Z651 u69 69) u79 79) u93 93)⟩,⟨(R u114 Z1741 114),(R (R Z5332 u90 90) u93 93),(R u114 Z1741 114),(R u114 Z1741 114)⟩,⟨Z2635,Z6112,Z2635,Z2635⟩,⟨Z3619,Z7172,Z3619,Z3619⟩⟩,⟨⟨Z926,Z4961,Z926,Z926⟩,⟨(R (R Z1919 u69 69) u103 103),Z5454,(R (R Z1919 u69 69) u103 103),(R (R Z1919 u69 69) u103 103)⟩,⟨(R u56 (R u40 Z2884 40) 56),Z6468,(R u56 (R u40 Z2884 40) 56),(R u56 (R u40 Z2884 40) 56)⟩,⟨Z3833,Z7608,Z3833,Z3833⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4383 u93 93),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u57 Z1242 57),(R (R Z5105 u84 84) u93 93),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u107 Z2223 107),(R Z5631 u127 127),(R u107 Z2223 107),(R u107 Z2223 107)⟩,⟨(R u126 (R Z3210 u122 122) 126),Z6830,(R u126 (R Z3210 u122 122) 126),(R u126 (R Z3210 u122 122) 126)⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z4776 u12 12) u76 76),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R (R (R Z1602 u79 79) u93 93) u127 127),(R Z5243 u117 117),(R (R (R Z1602 u79 79) u93 93) u127 127),(R (R (R Z1602 u79 79) u93 93) u127 127)⟩,⟨(R Z2425 u15 15),(R Z5846 u127 127),(R Z2425 u15 15),(R Z2425 u15 15)⟩,⟨Z3469,(R Z6999 u28 28),Z3469,Z3469⟩⟩,⟨⟨Z699,(R (R Z4866 u12 12) u76 76),Z699,Z699⟩,⟨(R Z1790 u43 43),(R Z5356 u90 90),(R Z1790 u43 43),(R Z1790 u43 43)⟩,⟨(R u56 Z2672 56),(R Z6196 u28 28),(R u56 Z2672 56),(R u56 Z2672 56)⟩,⟨Z3670,Z7421,Z3670,Z3670⟩⟩,⟨⟨Z983,Z4983,Z983,Z983⟩,⟨Z1960,(R Z5490 u117 117),Z1960,Z1960⟩,⟨(R u57 Z2944 57),(R Z6535 u28 28),(R u57 Z2944 57),(R u57 Z2944 57)⟩,⟨Z3876,(R Z7695 u28 28),Z3876,Z3876⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4575 u117 117),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1360,(R Z5141 u84 84),Z1360,Z1360⟩,⟨Z2253,(R Z5671 u127 127),Z2253,Z2253⟩,⟨Z3326,Z6859,Z3326,Z3326⟩⟩,⟨⟨Z458,(R (R (R Z4797 u12 12) u76 76) u90 90),Z458,Z458⟩,⟨Z1646,Z5266,Z1646,Z1646⟩,⟨(R Z2502 u104 104),Z5960,(R Z2502 u104 104),(R Z2502 u104 104)⟩,⟨Z3522,Z7073,Z3522,Z3522⟩⟩,⟨⟨(R (R (R Z805 u72 72) u76 76) u79 79),(R (R (R Z4903 u12 12) u76 76) u127 127),(R (R (R Z805 u72 72) u76 76) u79 79),(R (R (R Z805 u72 72) u76 76) u79 79)⟩,⟨(R u40 Z1830 40),(R Z5395 u90 90),(R u40 Z1830 40),(R u40 Z1830 40)⟩,⟨Z2723,Z6284,Z2723,Z2723⟩,⟨Z3729,Z7499,Z3729,Z3729⟩⟩,⟨⟨Z1079,Z5013,Z1079,Z1079⟩,⟨(R u7 Z1995 7),(R Z5522 u93 93),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u62 (R u57 Z2966 57) 62),Z6640,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩,⟨(R (R (R Z3995 u12 12) u76 76) u93 93),(R Z7750 u28 28),(R (R (R Z3995 u12 12) u76 76) u93 93),(R (R (R Z3995 u12 12) u76 76) u93 93)⟩⟩⟩,⟨⟨⟨Z247,(R (R Z4736 u12 12) u76 76),Z247,Z247⟩,⟨Z1388,(R (R Z5177 u84 84) u127 127),Z1388,Z1388⟩,⟨Z2285,(R Z5728 u117 117),Z2285,Z2285⟩,⟨Z3376,Z6895,Z3376,Z3376⟩⟩,⟨⟨(R (R (R Z518 u12 12) u15 15) u43 43),(R (R (R Z4819 u12 12) u76 76) u93 93),(R (R (R Z518 u12 12) u15 15) u43 43),(R (R (R Z518 u12 12) u15 15) u43 43)⟩,⟨(R u65 Z1692 65),(R (R Z5309 u117 117) u127 127),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u114 Z2590 114),Z6028,(R u114 Z2590 114),(R u114 Z2590 114)⟩,⟨Z3577,Z7116,Z3577,Z3577⟩⟩,⟨⟨(R u65 Z845 65),(R Z4937 u90 90),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1864,(R (R Z5427 u93 93) u117 117),Z1864,Z1864⟩,⟨(R u62 (R u56 Z2787 56) 62),Z6368,(R u62 (R u56 Z2787 56) 62),(R u62 (R u56 Z2787 56) 62)⟩,⟨Z3764,(R Z7568 u28 28),Z3764,Z3764⟩⟩,⟨⟨Z1116,(R (R Z5053 u117 117) u127 127),Z1116,Z1116⟩,⟨(R u57 Z2102 57),(R (R Z5547 u93 93) u117 117),(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨Z3071,Z6729,Z3071,Z3071⟩,Z4089⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4259 u90 90) u93 93),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1182,(R (R Z5083 u84 84) u90 90),Z1182,Z1182⟩,⟨Z2177,Z5601,Z2177,Z2177⟩,⟨(R u62 Z3188 62),Z6804,(R u62 Z3188 62),(R u62 Z3188 62)⟩⟩,⟨⟨(R (R (R u7 Z317 7) u15 15) u23 23),(R (R (R Z4760 u12 12) u76 76) u84 84),(R (R (R u7 Z317 7) u15 15) u23 23),(R (R (R u7 Z317 7) u15 15) u23 23)⟩,⟨(R u126 Z1542 126),Z5214,(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨(R u126 Z2384 126),(R Z5779 u117 117),(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3441,Z6969,Z3441,Z3441⟩⟩,⟨⟨Z657,(R (R (R Z4848 u12 12) u76 76) u127 127),Z657,Z657⟩,⟨Z1749,(R (R Z5338 u90 90) u93 93),Z1749,Z1749⟩,⟨Z2647,Z6128,Z2647,Z2647⟩,⟨Z3635,Z7293,Z3635,Z3635⟩⟩,⟨⟨(R Z943 u23 23),(R Z4966 u93 93),(R Z943 u23 23),(R Z943 u23 23)⟩,⟨(R (R (R Z1923 u69 69) u103 103) u117 117),Z5462,(R (R (R Z1923 u69 69) u103 103) u117 117),(R (R (R Z1923 u69 69) u103 103) u117 117)⟩,⟨(R u56 (R u40 Z2894 40) 56),Z6488,(R u56 (R u40 Z2894 40) 56),(R u56 (R u40 Z2894 40) 56)⟩,⟨Z3858,Z7632,Z3858,Z3858⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4415 u93 93),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u121 Z1277 121),(R (R (R Z5111 u84 84) u93 93) u117 117),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u107 Z2228 107),(R Z5646 u127 127),(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨(R Z3233 u64 64),Z6838,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R u65 Z418 65),(R (R Z4782 u12 12) u76 76),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),Z5248,(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R (R (R Z2451 u79 79) u103 103) u127 127),(R Z5868 u127 127),(R (R (R Z2451 u79 79) u103 103) u127 127),(R (R (R Z2451 u79 79) u103 103) u127 127)⟩,⟨Z3475,Z7054,Z3475,Z3475⟩⟩,⟨⟨Z703,(R (R (R Z4879 u12 12) u76 76) u117 117),Z703,Z703⟩,⟨(R u107 Z1805 107),(R Z5365 u90 90),(R u107 Z1805 107),(R u107 Z1805 107)⟩,⟨Z2676,Z6224,Z2676,Z2676⟩,⟨Z3677,(R Z7444 u28 28),Z3677,Z3677⟩⟩,⟨⟨(R Z996 u28 28),Z4989,(R Z996 u28 28),(R Z996 u28 28)⟩,⟨(R Z1972 u104 104),(R (R Z5505 u117 117) u127 127),(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨(R u57 Z2948 57),Z6572,(R u57 Z2948 57),(R u57 Z2948 57)⟩,⟨Z3880,Z7722,Z3880,Z3880⟩⟩⟩,⟨⟨⟨Z164,(R Z4635 u117 117),Z164,Z164⟩,⟨(R Z1365 u28 28),(R Z5150 u84 84),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R (R Z2264 u12 12) u43 43),(R Z5689 u117 117),(R (R Z2264 u12 12) u43 43),(R (R Z2264 u12 12) u43 43)⟩,⟨Z3337,Z6879,Z3337,Z3337⟩⟩,⟨⟨Z473,(R (R Z4801 u12 12) u76 76),Z473,Z473⟩,⟨Z1652,Z5275,Z1652,Z1652⟩,⟨(R Z2506 u104 104),Z5976,(R Z2506 u104 104),(R Z2506 u104 104)⟩,⟨Z3534,Z7081,Z3534,Z3534⟩⟩,⟨⟨(R (R Z810 u72 72) u76 76),(R Z4910 u84 84),(R (R Z810 u72 72) u76 76),(R (R Z810 u72 72) u76 76)⟩,⟨(R u40 Z1835 40),(R (R Z5402 u90 90) u127 127),(R u40 Z1835 40),(R u40 Z1835 40)⟩,⟨Z2732,Z6304,Z2732,Z2732⟩,⟨Z3737,(R Z7512 u28 28),Z3737,Z3737⟩⟩,⟨⟨(R Z1097 u30 30),Z5019,(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨(R u56 (R u40 Z2036 40) 56),(R Z5530 u93 93),(R u56 (R u40 Z2036 40) 56),(R u56 (R u40 Z2036 40) 56)⟩,⟨(R u57 Z3019 57),Z6664,(R u57 Z3019 57),(R u57 Z3019 57)⟩,⟨(R (R Z4019 u12 12) u76 76),(R Z7764 u28 28),(R (R Z4019 u12 12) u76 76),(R (R Z4019 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨Z267,(R (R Z4740 u12 12) u76 76),Z267,Z267⟩,⟨Z1392,(R (R (R Z5189 u84 84) u117 117) u127 127),Z1392,Z1392⟩,⟨Z2310,(R Z5734 u117 117),Z2310,Z2310⟩,⟨Z3384,Z6900,Z3384,Z3384⟩⟩,⟨⟨Z599,(R (R (R (R Z4825 u12 12) u76 76) u93 93) u127 127),Z599,Z599⟩,⟨(R u65 Z1700 65),(R Z5315 u90 90),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u114 Z2605 114),Z6044,(R u114 Z2605 114),(R u114 Z2605 114)⟩,⟨Z3593,(R Z7128 u28 28),Z3593,Z3593⟩⟩,⟨⟨(R u65 Z854 65),(R Z4942 u90 90),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R Z1869 u104 104),Z5432,(R Z1869 u104 104),(R Z1869 u104 104)⟩,⟨(R u126 Z2818 126),Z6404,(R u126 Z2818 126),(R u126 Z2818 126)⟩,⟨Z3801,Z7584,Z3801,Z3801⟩⟩,⟨⟨Z1124,(R (R Z5059 u84 84) u93 93),Z1124,Z1124⟩,⟨(R u121 Z2119 121),(R (R Z5562 u93 93) u117 117),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R (R Z3097 u28 28) u64 64),Z6735,(R (R Z3097 u28 28) u64 64),(R (R Z3097 u28 28) u64 64)⟩,Z4101⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4139 u84 84),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u87 (R u71 Z1158 71) 87),(R Z5066 u84 84),(R u87 (R u71 Z1158 71) 87),(R u87 (R u71 Z1158 71) 87)⟩,⟨(R u121 Z2128 121),(R Z5570 u93 93),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3117,Z6746,Z3117,Z3117⟩⟩,⟨⟨Z291,(R (R (R Z4747 u12 12) u76 76) u117 117),Z291,Z291⟩,⟨(R (R Z1443 u76 76) u90 90),(R Z5197 u90 90),(R (R Z1443 u76 76) u90 90),(R (R Z1443 u76 76) u90 90)⟩,⟨(R Z2320 u46 46),(R Z5748 u117 117),(R Z2320 u46 46),(R Z2320 u46 46)⟩,⟨Z3412,Z6928,Z3412,Z3412⟩⟩,⟨⟨(R Z623 u15 15),(R (R Z4831 u12 12) u76 76),(R Z623 u15 15),(R Z623 u15 15)⟩,⟨Z1712,(R Z5322 u90 90),Z1712,Z1712⟩,⟨(R (R u114 Z2612 114) u122 122),Z6076,(R (R u114 Z2612 114) u122 122),(R (R u114 Z2612 114) u122 122)⟩,⟨Z3611,(R Z7135 u28 28),Z3611,Z3611⟩⟩,⟨⟨Z875,(R Z4952 u93 93),Z875,Z875⟩,⟨Z1888,(R Z5439 u117 117),Z1888,Z1888⟩,⟨(R u56 Z2830 56),Z6424,(R u56 Z2830 56),(R u56 Z2830 56)⟩,⟨Z3809,(R Z7591 u28 28),Z3809,Z3809⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u69 69),(R (R Z4309 u90 90) u127 127),(R (R (R u65 Z34 65) u67 67) u69 69),(R (R (R u65 Z34 65) u67 67) u69 69)⟩,⟨(R u56 Z1201 56),(R Z5092 u84 84),(R u56 Z1201 56),(R u56 Z1201 56)⟩,⟨(R Z2187 u122 122),Z5612,(R Z2187 u122 122),(R Z2187 u122 122)⟩,⟨(R u126 Z3199 126),Z6810,(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨(R u7 Z339 7),(R (R (R (R Z4767 u12 12) u76 76) u84 84) u127 127),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1557,(R Z5224 u93 93),Z1557,Z1557⟩,⟨(R u126 Z2393 126),(R Z5819 u117 117),(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3449,Z6990,Z3449,Z3449⟩⟩,⟨⟨(R (R Z678 u30 30) u46 46),(R (R (R Z4855 u12 12) u76 76) u117 117),(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨Z1756,(R Z5344 u90 90),Z1756,Z1756⟩,⟨Z2659,Z6168,Z2659,Z2659⟩,⟨Z3645,Z7303,Z3645,Z3645⟩⟩,⟨⟨Z971,(R Z4974 u93 93),Z971,Z971⟩,⟨Z1934,(R Z5472 u127 127),Z1934,Z1934⟩,⟨(R u57 Z2936 57),Z6508,(R u57 Z2936 57),(R u57 Z2936 57)⟩,⟨Z3863,(R Z7650 u28 28),Z3863,Z3863⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4441,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z1312 u28 28),(R Z5125 u84 84),(R Z1312 u28 28),(R Z1312 u28 28)⟩,⟨(R u107 Z2236 107),Z5655,(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨(R u126 Z3306 126),(R Z6844 u28 28),(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨(R u65 Z428 65),(R (R (R Z4787 u12 12) u76 76) u90 90),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1637,Z5256,Z1637,Z1637⟩,⟨(R u40 Z2472 40),Z5898,(R u40 Z2472 40),(R u40 Z2472 40)⟩,⟨Z3501,Z7060,Z3501,Z3501⟩⟩,⟨⟨Z774,(R (R Z4887 u12 12) u76 76),Z774,Z774⟩,⟨Z1822,(R Z5374 u90 90),Z1822,Z1822⟩,⟨(R u114 Z2694 114),Z6248,(R u114 Z2694 114),(R u114 Z2694 114)⟩,⟨Z3707,Z7457,Z3707,Z3707⟩⟩,⟨⟨(R Z1046 u23 23),Z4997,(R Z1046 u23 23),(R Z1046 u23 23)⟩,⟨(R u40 (R u7 Z1981 7) 40),(R Z5513 u93 93),(R u40 (R u7 Z1981 7) 40),(R u40 (R u7 Z1981 7) 40)⟩,⟨(R u121 Z2958 121),Z6596,(R u121 Z2958 121),(R u121 Z2958 121)⟩,⟨Z3886,(R Z7739 u28 28),Z3886,Z3886⟩⟩⟩,⟨⟨⟨(R (R (R Z190 u67 67) u72 72) u84 84),(R Z4671 u127 127),(R (R (R Z190 u67 67) u72 72) u84 84),(R (R (R Z190 u67 67) u72 72) u84 84)⟩,⟨Z1372,(R Z5165 u84 84),Z1372,Z1372⟩,⟨(R u107 Z2271 107),(R (R Z5704 u117 117) u127 127),(R u107 Z2271 107),(R u107 Z2271 107)⟩,⟨Z3353,Z6887,Z3353,Z3353⟩⟩,⟨⟨(R (R Z490 u76 76) u90 90),(R (R (R Z4809 u12 12) u76 76) u117 117),(R (R Z490 u76 76) u90 90),(R (R Z490 u76 76) u90 90)⟩,⟨Z1659,Z5290,Z1659,Z1659⟩,⟨(R u121 (R u114 Z2535 114) 121),Z5996,(R u121 (R u114 Z2535 114) 121),(R u121 (R u114 Z2535 114) 121)⟩,⟨Z3566,Z7093,Z3566,Z3566⟩⟩,⟨⟨(R u1 Z823 1),(R Z4919 u84 84),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1848,(R Z5418 u93 93),Z1848,Z1848⟩,⟨Z2744,Z6340,Z2744,Z2744⟩,⟨Z3754,(R Z7522 u28 28),Z3754,Z3754⟩⟩,⟨⟨Z1105,(R Z5035 u127 127),Z1105,Z1105⟩,⟨(R u56 (R u40 Z2047 40) 56),(R Z5537 u93 93),(R u56 (R u40 Z2047 40) 56),(R u56 (R u40 Z2047 40) 56)⟩,⟨(R u57 Z3033 57),Z6712,(R u57 Z3033 57),(R u57 Z3033 57)⟩,⟨(R (R Z4043 u12 12) u76 76),Z7799,(R (R Z4043 u12 12) u76 76),(R (R Z4043 u12 12) u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z4197 u93 93),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u87 (R u71 Z1167 71) 87),(R (R Z5073 u84 84) u90 90),(R u87 (R u71 Z1167 71) 87),(R u87 (R u71 Z1167 71) 87)⟩,⟨(R Z2157 u46 46),(R (R (R Z5583 u93 93) u117 117) u127 127),(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨(R Z3121 u122 122),(R Z6783 u28 28),(R Z3121 u122 122),(R Z3121 u122 122)⟩⟩,⟨⟨(R (R Z295 u69 69) u72 72),(R (R (R (R Z4752 u12 12) u76 76) u84 84) u90 90),(R (R Z295 u69 69) u72 72),(R (R Z295 u69 69) u72 72)⟩,⟨Z1459,(R Z5206 u90 90),Z1459,Z1459⟩,⟨Z2336,(R Z5764 u117 117),Z2336,Z2336⟩,⟨Z3420,Z6937,Z3420,Z3420⟩⟩,⟨⟨(R (R Z647 u69 69) u79 79),(R (R (R Z4837 u12 12) u76 76) u127 127),(R (R Z647 u69 69) u79 79),(R (R Z647 u69 69) u79 79)⟩,⟨(R Z1735 u50 50),(R (R Z5328 u90 90) u93 93),(R Z1735 u50 50),(R Z1735 u50 50)⟩,⟨Z2623,Z6100,Z2623,Z2623⟩,⟨Z3616,Z7156,Z3616,Z3616⟩⟩,⟨⟨(R u114 Z897 114),Z4956,(R u114 Z897 114),(R u114 Z897 114)⟩,⟨Z1897,Z5447,Z1897,Z1897⟩,⟨(R (R (R (R Z2872 u103 103) u117 117) u120 120) u127 127),Z6452,(R (R (R (R Z2872 u103 103) u117 117) u120 120) u127 127),(R (R (R (R Z2872 u103 103) u117 117) u120 120) u127 127)⟩,⟨Z3828,(R Z7596 u28 28),Z3828,Z3828⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4371 u93 93),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R (R (R Z1234 u72 72) u84 84) u120 120),(R Z5100 u84 84),(R (R (R Z1234 u72 72) u84 84) u120 120),(R (R (R Z1234 u72 72) u84 84) u120 120)⟩,⟨(R u107 Z2220 107),Z5625,(R u107 Z2220 107),(R u107 Z2220 107)⟩,⟨(R u126 Z3207 126),Z6817,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R u40 (R u7 Z343 7) 40),(R (R Z4772 u12 12) u76 76),(R u40 (R u7 Z343 7) 40),(R u40 (R u7 Z343 7) 40)⟩,⟨(R (R Z1577 u15 15) u23 23),(R (R Z5234 u93 93) u127 127),(R (R Z1577 u15 15) u23 23),(R (R Z1577 u15 15) u23 23)⟩,⟨Z2409,(R Z5833 u117 117),Z2409,Z2409⟩,⟨Z3455,(R Z6994 u28 28),Z3455,Z3455⟩⟩,⟨⟨Z686,(R (R Z4861 u12 12) u76 76),Z686,Z686⟩,⟨Z1765,(R Z5350 u90 90),Z1765,Z1765⟩,⟨Z2665,Z6184,Z2665,Z2665⟩,⟨Z3661,(R Z7360 u28 28),Z3661,Z3661⟩⟩,⟨⟨Z977,Z4979,Z977,Z977⟩,⟨Z1955,Z5486,Z1955,Z1955⟩,⟨(R u57 Z2940 57),Z6528,(R u57 Z2940 57),(R u57 Z2940 57)⟩,⟨Z3873,(R Z7690 u28 28),Z3873,Z3873⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4539 u117 117),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1352,(R (R Z5134 u84 84) u117 117),Z1352,Z1352⟩,⟨(R u107 Z2240 107),(R Z5662 u127 127),(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨Z3319,Z6852,Z3319,Z3319⟩⟩,⟨⟨Z440,(R (R (R Z4792 u12 12) u76 76) u90 90),Z440,Z440⟩,⟨Z1642,Z5261,Z1642,Z1642⟩,⟨Z2490,Z5942,Z2490,Z2490⟩,⟨Z3512,Z7069,Z3512,Z3512⟩⟩,⟨⟨(R Z782 u15 15),(R (R (R Z4897 u12 12) u76 76) u127 127),(R Z782 u15 15),(R Z782 u15 15)⟩,⟨Z1827,(R Z5380 u90 90),Z1827,Z1827⟩,⟨(R (R Z2717 u84 84) u120 120),Z6264,(R (R Z2717 u84 84) u120 120),(R (R Z2717 u84 84) u120 120)⟩,⟨Z3715,(R Z7491 u28 28),Z3715,Z3715⟩⟩,⟨⟨(R (R (R Z1074 u69 69) u93 93) u117 117),(R Z5008 u117 117),(R (R (R Z1074 u69 69) u93 93) u117 117),(R (R (R Z1074 u69 69) u93 93) u117 117)⟩,⟨(R u7 Z1990 7),(R Z5519 u93 93),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u121 Z2962 121),Z6620,(R u121 Z2962 121),(R u121 Z2962 121)⟩,⟨(R (R Z3983 u12 12) u76 76),(R Z7744 u28 28),(R (R Z3983 u12 12) u76 76),(R (R Z3983 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R (R (R Z4733 u12 12) u76 76) u84 84),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1378,(R Z5173 u84 84),Z1378,Z1378⟩,⟨Z2279,(R Z5716 u127 127),Z2279,Z2279⟩,⟨Z3372,Z6892,Z3372,Z3372⟩⟩,⟨⟨(R (R Z514 u12 12) u15 15),(R (R (R Z4815 u12 12) u76 76) u93 93),(R (R Z514 u12 12) u15 15),(R (R Z514 u12 12) u15 15)⟩,⟨(R u1 Z1672 1),(R Z5303 u117 117),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u121 Z2548 121),Z6016,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3572,Z7103,Z3572,Z3572⟩⟩,⟨⟨(R u1 Z830 1),Z4926,(R u1 Z830 1),(R u1 Z830 1)⟩,⟨Z1858,(R Z5423 u93 93),Z1858,Z1858⟩,⟨(R u62 Z2780 62),Z6356,(R u62 Z2780 62),(R u62 Z2780 62)⟩,⟨Z3759,(R Z7530 u28 28),Z3759,Z3759⟩⟩,⟨⟨Z1112,(R Z5041 u127 127),Z1112,Z1112⟩,⟨Z2083,(R Z5543 u93 93),Z2083,Z2083⟩,⟨(R u121 (R u107 Z3058 107) 121),Z6718,(R u121 (R u107 Z3058 107) 121),(R u121 (R u107 Z3058 107) 121)⟩,⟨Z4069,Z7851,Z4069,Z4069⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4237 u117 117),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u87 (R u71 Z1174 71) 87),(R (R Z5078 u84 84) u90 90),(R u87 (R u71 Z1174 71) 87),(R u87 (R u71 Z1174 71) 87)⟩,⟨Z2166,Z5596,Z2166,Z2166⟩,⟨(R u62 (R u57 Z3130 57) 62),(R Z6796 u28 28),(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨(R u7 Z302 7),(R (R (R Z4756 u12 12) u76 76) u84 84),(R u7 Z302 7),(R u7 Z302 7)⟩,⟨(R Z1471 u30 30),Z5210,(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨(R u126 Z2377 126),(R Z5770 u117 117),(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3427,Z6955,Z3427,Z3427⟩⟩,⟨⟨Z652,(R (R Z4844 u12 12) u76 76),Z652,Z652⟩,⟨Z1743,(R (R Z5333 u90 90) u93 93),Z1743,Z1743⟩,⟨Z2637,Z6120,Z2637,Z2637⟩,⟨Z3620,(R Z7217 u28 28),Z3620,Z3620⟩⟩,⟨⟨(R Z938 u23 23),(R Z4962 u117 117),(R Z938 u23 23),(R Z938 u23 23)⟩,⟨(R (R (R Z1920 u69 69) u103 103) u117 117),Z5456,(R (R (R Z1920 u69 69) u103 103) u117 117),(R (R (R Z1920 u69 69) u103 103) u117 117)⟩,⟨(R u56 (R u40 Z2888 40) 56),Z6472,(R u56 (R u40 Z2888 40) 56),(R u56 (R u40 Z2888 40) 56)⟩,⟨Z3835,Z7614,Z3835,Z3835⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4391 u93 93),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u57 Z1248 57),(R (R Z5107 u84 84) u93 93),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u107 Z2224 107),Z5636,(R u107 Z2224 107),(R u107 Z2224 107)⟩,⟨Z3229,Z6832,Z3229,Z3229⟩⟩,⟨⟨(R u1 Z392 1),(R (R Z4777 u12 12) u76 76),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1606,Z5245,Z1606,Z1606⟩,⟨(R (R Z2426 u15 15) u43 43),(R (R Z5849 u117 117) u127 127),(R (R Z2426 u15 15) u43 43),(R (R Z2426 u15 15) u43 43)⟩,⟨Z3470,Z7036,Z3470,Z3470⟩⟩,⟨⟨Z700,(R (R (R Z4867 u12 12) u76 76) u127 127),Z700,Z700⟩,⟨(R Z1791 u43 43),(R Z5358 u90 90),(R Z1791 u43 43),(R Z1791 u43 43)⟩,⟨(R u56 Z2673 56),Z6200,(R u56 Z2673 56),(R u56 Z2673 56)⟩,⟨Z3671,(R Z7424 u28 28),Z3671,Z3671⟩⟩,⟨⟨Z986,Z4984,Z986,Z986⟩,⟨Z1968,(R Z5493 u127 127),Z1968,Z1968⟩,⟨(R u57 Z2945 57),(R Z6536 u28 28),(R u57 Z2945 57),(R u57 Z2945 57)⟩,⟨Z3877,(R Z7696 u28 28),Z3877,Z3877⟩⟩⟩,⟨⟨⟨Z141,Z4583,Z141,Z141⟩,⟨(R Z1362 u28 28),(R (R Z5144 u84 84) u117 117),(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨Z2254,Z5680,Z2254,Z2254⟩,⟨Z3328,Z6861,Z3328,Z3328⟩⟩,⟨⟨Z459,(R (R (R (R Z4798 u12 12) u76 76) u90 90) u127 127),Z459,Z459⟩,⟨Z1649,(R Z5267 u127 127),Z1649,Z1649⟩,⟨Z2503,Z5964,Z2503,Z2503⟩,⟨Z3524,Z7074,Z3524,Z3524⟩⟩,⟨⟨(R (R (R Z806 u72 72) u76 76) u79 79),(R Z4906 u84 84),(R (R (R Z806 u72 72) u76 76) u79 79),(R (R (R Z806 u72 72) u76 76) u79 79)⟩,⟨(R u40 Z1831 40),(R Z5398 u90 90),(R u40 Z1831 40),(R u40 Z1831 40)⟩,⟨Z2726,Z6288,Z2726,Z2726⟩,⟨Z3732,Z7500,Z3732,Z3732⟩⟩,⟨⟨Z1082,Z5014,Z1082,Z1082⟩,⟨(R u7 Z1996 7),(R Z5524 u93 93),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u62 (R u57 Z2971 57) 62),Z6644,(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩,⟨(R (R Z3997 u12 12) u76 76),(R Z7752 u28 28),(R (R Z3997 u12 12) u76 76),(R (R Z3997 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨Z259,(R (R (R Z4737 u12 12) u76 76) u93 93),Z259,Z259⟩,⟨Z1389,(R (R Z5183 u84 84) u117 117),Z1389,Z1389⟩,⟨(R Z2294 u76 76),Z5730,(R Z2294 u76 76),(R Z2294 u76 76)⟩,⟨Z3378,Z6897,Z3378,Z3378⟩⟩,⟨⟨(R (R Z519 u15 15) u43 43),(R (R (R Z4821 u12 12) u76 76) u93 93),(R (R Z519 u15 15) u43 43),(R (R Z519 u15 15) u43 43)⟩,⟨(R u65 Z1694 65),(R Z5312 u127 127),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u114 Z2596 114),Z6032,(R u114 Z2596 114),(R u114 Z2596 114)⟩,⟨Z3579,Z7119,Z3579,Z3579⟩⟩,⟨⟨(R u65 Z847 65),(R (R Z4938 u90 90) u93 93),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R Z1865 u104 104),(R Z5429 u93 93),(R Z1865 u104 104),(R Z1865 u104 104)⟩,⟨(R u62 Z2792 62),Z6376,(R u62 Z2792 62),(R u62 Z2792 62)⟩,⟨Z3784,(R Z7578 u28 28),Z3784,Z3784⟩⟩,⟨⟨Z1119,(R Z5056 u127 127),Z1119,Z1119⟩,⟨(R u121 (R u107 Z2112 107) 121),(R Z5549 u93 93),(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,⟨(R Z3092 u64 64),Z6732,(R Z3092 u64 64),(R Z3092 u64 64)⟩,Z4091⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4263 u90 90),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1193,(R (R Z5086 u84 84) u90 90),Z1193,Z1193⟩,⟨Z2180,(R Z5604 u117 117),Z2180,Z2180⟩,⟨(R (R u62 (R (R Z3194 u30 30) u46 46) 62) u64 64),Z6805,(R (R u62 (R (R Z3194 u30 30) u46 46) 62) u64 64),(R (R u62 (R (R Z3194 u30 30) u46 46) 62) u64 64)⟩⟩,⟨⟨(R u7 Z335 7),(R (R (R Z4761 u12 12) u76 76) u84 84),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u126 Z1546 126),(R Z5218 u117 117),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R u126 Z2386 126),(R Z5782 u127 127),(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3443,(R Z6972 u28 28),Z3443,Z3443⟩⟩,⟨⟨Z663,(R (R Z4849 u12 12) u76 76),Z663,Z663⟩,⟨(R u114 Z1750 114),(R (R (R Z5339 u90 90) u93 93) u127 127),(R u114 Z1750 114),(R u114 Z1750 114)⟩,⟨Z2649,(R Z6131 u28 28),Z2649,Z2649⟩,⟨Z3637,Z7294,Z3637,Z3637⟩⟩,⟨⟨(R u87 Z954 87),(R Z4968 u93 93),(R u87 Z954 87),(R u87 Z954 87)⟩,⟨Z1924,(R Z5463 u127 127),Z1924,Z1924⟩,⟨(R u56 (R u40 Z2897 40) 56),Z6492,(R u56 (R u40 Z2897 40) 56),(R u56 (R u40 Z2897 40) 56)⟩,⟨Z3859,(R Z7633 u28 28),Z3859,Z3859⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z4419 u93 93) u127 127),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R (R Z1282 u90 90) u93 93),(R (R Z5113 u84 84) u93 93),(R (R Z1282 u90 90) u93 93),(R (R Z1282 u90 90) u93 93)⟩,⟨(R u107 Z2230 107),(R Z5648 u117 117),(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨(R Z3234 u64 64),(R Z6839 u28 28),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R u65 Z421 65),(R (R (R Z4783 u12 12) u76 76) u127 127),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R (R Z1630 u30 30) u64 64),Z5250,(R (R Z1630 u30 30) u64 64),(R (R Z1630 u30 30) u64 64)⟩,⟨Z2454,(R (R Z5871 u117 117) u127 127),Z2454,Z2454⟩,⟨Z3488,Z7055,Z3488,Z3488⟩⟩,⟨⟨Z704,(R (R Z4881 u12 12) u76 76),Z704,Z704⟩,⟨(R (R Z1814 u67 67) u103 103),(R Z5366 u90 90),(R (R Z1814 u67 67) u103 103),(R (R Z1814 u67 67) u103 103)⟩,⟨(R u56 Z2683 56),Z6232,(R u56 Z2683 56),(R u56 Z2683 56)⟩,⟨Z3689,(R Z7445 u28 28),Z3689,Z3689⟩⟩,⟨⟨Z1023,(R Z4990 u127 127),Z1023,Z1023⟩,⟨(R Z1973 u104 104),(R Z5508 u127 127),(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨(R u121 Z2954 121),Z6576,(R u121 Z2954 121),(R u121 Z2954 121)⟩,⟨Z3881,Z7728,Z3881,Z3881⟩⟩⟩,⟨⟨⟨(R Z165 u12 12),Z4643,(R Z165 u12 12),(R Z165 u12 12)⟩,⟨(R Z1366 u28 28),(R Z5152 u84 84),(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨(R (R Z2266 u12 12) u43 43),Z5691,(R (R Z2266 u12 12) u43 43),(R (R Z2266 u12 12) u43 43)⟩,⟨Z3339,Z6880,Z3339,Z3339⟩⟩,⟨⟨Z484,(R (R Z4802 u12 12) u76 76),Z484,Z484⟩,⟨Z1654,(R Z5276 u127 127),Z1654,Z1654⟩,⟨Z2507,Z5980,Z2507,Z2507⟩,⟨Z3545,Z7082,Z3545,Z3545⟩⟩,⟨⟨Z811,(R Z4911 u84 84),Z811,Z811⟩,⟨(R u40 Z1836 40),(R (R Z5411 u90 90) u127 127),(R u40 Z1836 40),(R u40 Z1836 40)⟩,⟨Z2735,Z6308,Z2735,Z2735⟩,⟨Z3738,Z7515,Z3738,Z3738⟩⟩,⟨⟨(R Z1098 u30 30),(R Z5020 u127 127),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨(R u56 (R u40 Z2038 40) 56),(R (R Z5531 u93 93) u127 127),(R u56 (R u40 Z2038 40) 56),(R u56 (R u40 Z2038 40) 56)⟩,⟨(R u57 Z3020 57),Z6668,(R u57 Z3020 57),(R u57 Z3020 57)⟩,⟨(R (R Z4023 u12 12) u76 76),(R Z7765 u28 28),(R (R Z4023 u12 12) u76 76),(R (R Z4023 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨Z268,(R (R Z4741 u12 12) u76 76),Z268,Z268⟩,⟨Z1393,(R (R Z5192 u84 84) u127 127),Z1393,Z1393⟩,⟨Z2313,Z5736,Z2313,Z2313⟩,⟨Z3385,Z6918,Z3385,Z3385⟩⟩,⟨⟨Z609,(R (R Z4826 u12 12) u76 76),Z609,Z609⟩,⟨(R u65 Z1701 65),(R Z5316 u90 90),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R (R u114 Z2607 114) u122 122),Z6048,(R (R u114 Z2607 114) u122 122),(R (R u114 Z2607 114) u122 122)⟩,⟨Z3594,(R Z7129 u28 28),Z3594,Z3594⟩⟩,⟨⟨(R u65 Z856 65),(R Z4944 u90 90),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R Z1870 u104 104),Z5433,(R Z1870 u104 104),(R Z1870 u104 104)⟩,⟨Z2825,Z6408,Z2825,Z2825⟩,⟨Z3803,Z7586,Z3803,Z3803⟩⟩,⟨⟨Z1125,(R Z5060 u84 84),Z1125,Z1125⟩,⟨(R u121 (R u107 Z2121 107) 121),(R Z5564 u93 93),(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,⟨Z3102,Z6737,Z3102,Z3102⟩,(R Z4107 u117 117)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34151 ok34151)
