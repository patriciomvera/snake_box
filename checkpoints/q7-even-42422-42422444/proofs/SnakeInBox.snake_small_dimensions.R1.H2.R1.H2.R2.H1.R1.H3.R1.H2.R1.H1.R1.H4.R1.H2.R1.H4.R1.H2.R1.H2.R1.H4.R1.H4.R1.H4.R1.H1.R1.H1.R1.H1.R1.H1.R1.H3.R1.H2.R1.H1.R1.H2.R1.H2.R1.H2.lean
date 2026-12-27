import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1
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
private def s22312 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 126457259802696) (lf 155653) (lf 155653)) (node (lf 103915728511147) (lf 7969714092754625363980) (lf 103915728511147) (lf 103915728511147)) (lf 9003002018649834406036) (lf 140204243271902)) (node (node (lf 14027071633) (lf 134705073340424) (lf 14027071633) (lf 14027071633)) (node (lf 135802505322647) (lf 999900282681540634) (lf 135802505322647) (lf 135802505322647)) (lf 6510338139) (lf 3408193)) (node (node (lf 1286173) (lf 1103489672254357546) (lf 1286173) (lf 1286173)) (node (lf 14161584323) (lf 7674737340853250474026) (lf 14161584323) (lf 14161584323)) (lf 61029942616135) (lf 3359103)) (node (node (lf 15100813457) (lf 999890383049900040) (lf 15100813457) (lf 15100813457)) (lf 1663051) (lf 974947) (lf 116561655005256))) (node (node (node (lf 2483134469) (lf 125358553464916) (lf 2483134469) (lf 2483134469)) (node (lf 7449485359) (lf 6125012668180596998164) (lf 7449485359) (lf 7449485359)) (lf 8120901717) (lf 3227913)) (node (node (lf 7748434236364146507923) (lf 1103472078591655956) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12684992669) (lf 7969849211738563002400) (lf 12684992669) (lf 12684992669)) (lf 1144036915530023070) (lf 3244369)) (node (node (lf 103914386137229) (lf 16443179112) (lf 103914386137229) (lf 103914386137229)) (node (lf 125907571875973) (lf 107764488405060) (lf 125907571875973) (lf 125907571875973)) (lf 1108012517094375590) (lf 9371765730346996776988)) (node (node (lf 15235080355) (lf 12348882952) (lf 15235080355) (lf 15235080355)) (lf 7449862223) (lf 991349) (lf 126458065109076))) (node (node (node (lf 95118293082253) (lf 9150593983432754987092) (lf 95118293082253) (lf 95118293082253)) (node (lf 16040583343) (lf 855785094202769428) (lf 16040583343) (lf 16040583343)) (lf 1117015867454554312) (lf 3162391)) (node (node (lf 12282159251) (lf 1103512760656707606) (lf 12282159251) (lf 12282159251)) (node (lf 140200551833759) (lf 936838889426518052) (lf 140200551833759) (lf 140200551833759)) (lf 123709890961617) (lf 3490145)) (node (node (lf 6375596055) (lf 693631310173929480) (lf 6375596055) (lf 6375596055)) (node (lf 126457663258823) (lf 8191327250706466537534) (lf 126457663258823) (lf 126457663258823)) (lf 15973761226) (lf 9371972895929856196636)) (node (node (lf 127005875298467) (lf 999917870841004040) (lf 127005875298467) (lf 127005875298467)) (lf 12396644407632502259728) (lf 974903) (lf 8486367065097252634678))) (node (node (node (lf 1695919) (lf 9372063008604333998182) (lf 1695919) (lf 1695919)) (node (lf 1499191) (lf 936831192845123606) (lf 1499191) (lf 1499191)) (lf 999919527894007962) (lf 3211559)) (node (node (lf 972878685320429716) (lf 1103473179177041956) (lf 972878685320429716) (lf 972878685320429716)) (node (lf 106115557171377) (lf 999900283486847014) (lf 106115557171377) (lf 106115557171377)) (lf 15504007331) (lf 3391859)) (node (node (lf 10625756950164884652048) (lf 891797393312530440) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 57730333745221) (lf 972888577166475338) (lf 57730333745221) (lf 57730333745221)) (lf 16040911055) (lf 139649520484396)) (node (node (lf 7046832137) (lf 7674512144379207122956) (lf 7046832137) (lf 7046832137)) (lf 14295916739) (lf 1121531563521802424) (lf 8412616123096857378880)))) (node (node (node (node (lf 1204357) (lf 8486457146985404858440) (lf 1204357) (lf 1204357)) (node (lf 103915728511141) (lf 7969741114352389636108) (lf 103915728511141) (lf 103915728511141)) (lf 6376071239) (lf 1148553160883421374)) (node (node (lf 1543675923) (lf 1103463281961631756) (lf 1543675923) (lf 1543675923)) (node (lf 9076626847213796245654) (lf 7674737332057157451802) (lf 9076626847213796245654) (lf 9076626847213796245654)) (lf 123710025195727) (lf 3195205)) (node (node (lf 18143888187405) (lf 134702523875376) (lf 18143888187405) (lf 18143888187405)) (node (lf 14161633475) (lf 855780693203468336) (lf 14161633475) (lf 14161633475)) (lf 108203214782563847118798886) (lf 3506559)) (node (node (lf 1335331) (lf 101166881308680) (lf 1335331) (lf 1335331)) (lf 14698504387) (lf 13651122103079349665842) (lf 136352864600136))) (node (node (node (lf 4630814725) (lf 126458467762266) (lf 4630814725) (lf 4630814725)) (node (lf 4228243495) (lf 7674539170375017906196) (lf 4228243495) (lf 4228243495)) (lf 66526963769429) (lf 3195149)) (node (node (lf 10537312403) (lf 1103489670777962516) (lf 10537312403) (lf 10537312403)) (node (lf 4362592303) (lf 828753601907441700) (lf 4362592303) (lf 4362592303)) (lf 53332690018385) (lf 3391829)) (node (node (lf 8117414157133615939732) (lf 1103496271069052996) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 1026930679425286276) (lf 108864000032838) (lf 1026930679425286276) (lf 1026930679425286276)) (lf 7047274597) (lf 9371810766343270563868)) (node (node (lf 1351717) (lf 104460584468488) (lf 1351717) (lf 1351717)) (lf 16040730831) (lf 2007269) (lf 125359358771296))) (node (node (node (lf 94567664820356) (lf 9371972926716181774420) (lf 94567664820356) (lf 94567664820356)) (node (lf 106114751783085) (lf 7010501420816051503126) (lf 106114751783085) (lf 106114751783085)) (lf 12765570287955625000986) (lf 3293463)) (node (node (lf 10805764245) (lf 134702523695130) (lf 10805764245) (lf 10805764245)) (node (lf 1144019871287591070) (lf 828759099599880230) (lf 1144019871287591070) (lf 1144019871287591070)) (lf 1013431976714764448) (lf 3457381)) (node (node (lf 12819112095) (lf 972854491231649800) (lf 12819112095) (lf 12819112095)) (node (lf 48933166964805) (lf 7969885260326791331908) (lf 48933166964805) (lf 48933166964805)) (lf 7315693613) (lf 109962706092076)) (node (node (lf 126456052375714) (lf 5534689831825006821388) (lf 126456052375714) (lf 126456052375714)) (lf 15101206735) (lf 17114783975) (lf 8486403093894271664182))) (node (node (node (lf 2214731789) (lf 134700509380616) (lf 2214731789) (lf 2214731789)) (node (lf 11437512784544503578662) (lf 828750302701420570) (lf 11437512784544503578662) (lf 11437512784544503578662)) (lf 6241869853) (lf 3457321)) (node (node (lf 1269787) (lf 1103489671851704356) (lf 1269787) (lf 1269787)) (node (lf 869299194305118368) (lf 7969849215037097885734) (lf 869299194305118368) (lf 869299194305118368)) (lf 59930430971973) (lf 3408249)) (node (node (lf 106113677910173) (lf 87967909806088) (lf 106113677910173) (lf 106113677910173)) (lf 48933703852041) (lf 17114718439) (lf 116560447045686)) (node (node (lf 3020251171) (lf 8781316788803793485836) (lf 3020251171) (lf 3020251171)) (lf 981901281160872082) (lf 2007261) (lf 126456722931776)))) (node (node (node (node (lf 1597587) (lf 8486529204579442917448) (lf 1597587) (lf 1597587)) (node (lf 792728653582860428) (lf 792710507210866700) (lf 792728653582860428) (lf 792728653582860428)) (lf 5570617367) (lf 3285391)) (node (node (lf 10403094675) (lf 134702523580428) (lf 10403094675) (lf 10403094675)) (node (lf 16711622839) (lf 7453223284083444187168) (lf 16711622839) (lf 16711622839)) (lf 140202833862815) (lf 3260743)) (node (node (lf 86322065875085) (lf 1103503966308384816) (lf 86322065875085) (lf 86322065875085)) (node (lf 55531042054213) (lf 972874283515314224) (lf 55531042054213) (lf 55531042054213)) (lf 127008828350631) (lf 105563585773596)) (node (node (lf 3422871587) (lf 999895880608120840) (lf 3422871587) (lf 3422871587)) (lf 5436465223) (lf 2007219) (lf 1835104))) (node (node (node (lf 11074183301) (lf 136354475212896) (lf 11074183301) (lf 11074183301)) (node (lf 11879702695) (lf 7010483405318030360596) (lf 11879702695) (lf 11879702695)) (lf 136904298930389) (lf 3162383)) (node (node (lf 14295474325) (lf 1103473178237517846) (lf 14295474325) (lf 14295474325)) (node (lf 4228309039) (lf 828759099465662500) (lf 4228309039) (lf 4228309039)) (lf 12986944728738600517712) (lf 3539285)) (node (node (lf 2214846491) (lf 1103500669249847366) (lf 2214846491) (lf 2214846491)) (node (lf 1630279) (lf 1071975470918910040) (lf 1630279) (lf 1630279)) (lf 8121032805) (lf 136349911810076)) (node (node (lf 94569074278532) (lf 107759119400968) (lf 94569074278532) (lf 94569074278532)) (lf 14966972615) (lf 8121147495) (lf 136354743648356))) (node (node (node (lf 647199) (lf 9371981937213971415130) (lf 647199) (lf 647199)) (node (lf 12953460909) (lf 7969741119849947774998) (lf 12953460909) (lf 12953460909)) (lf 122610245066955) (lf 3244315)) (node (node (lf 14563942551) (lf 1103472079396962336) (lf 14563942551) (lf 14563942551)) (node (lf 35738356162593) (lf 8191147093527231856678) (lf 35738356162593) (lf 35738356162593)) (lf 1859683) (lf 3309929)) (node (node (lf 14966579355) (lf 747678904554258440) (lf 14966579355) (lf 14966579355)) (node (lf 57729796874311) (lf 8191327254005001420868) (lf 57729796874311) (lf 57729796874311)) (lf 1648386740300070990) (lf 136350985551916)) (node (node (lf 2617548809) (lf 6124985642184786214924) (lf 2617548809) (lf 2617548809)) (lf 15101206673) (lf 2039929) (lf 9371900852629469298742))) (node (node (node (lf 3288473609) (lf 134701583253512) (lf 3288473609) (lf 3288473609)) (node (lf 105015777091751) (lf 7969714100451206758426) (lf 105015777091751) (lf 105015777091751)) (lf 15101305051) (lf 3408183)) (node (node (lf 120407194837147) (lf 1103500666968145956) (lf 120407194837147) (lf 120407194837147)) (node (lf 1597507) (lf 891803992664358950) (lf 1597507) (lf 1597507)) (lf 107598678058756990325784612) (lf 3506553)) (node (node (lf 123708011454623) (lf 882795691481792520) (lf 123708011454623) (lf 123708011454623)) (lf 119310502125765) (lf 140203773452495) (lf 139650191573046)) (node (node (lf 95669055742114) (lf 7305604284502109274124) (lf 95669055742114) (lf 95669055742114)) (lf 102762974726248130400632852) (lf 2089087) (lf 9371900858127027437632)))) (node (node (node (node (lf 1409359877) (lf 9371981927318366765128) (lf 1409359877) (lf 1409359877)) (node (lf 1433647) (lf 891789699013197836) (lf 1433647) (lf 1433647)) (lf 12618104422856315781142) (lf 3547567)) (node (node (lf 12013723795) (lf 1103503963892465676) (lf 12013723795) (lf 12013723795)) (node (lf 172627486720042) (lf 7674593220167616217120) (lf 172627486720042) (lf 172627486720042)) (lf 1008928926708908190) (lf 3244363)) (node (node (lf 103914654638229) (lf 134703463465030) (lf 103914654638229) (lf 103914654638229)) (node (lf 125907571876035) (lf 891820490707484740) (lf 125907571876035) (lf 125907571876035)) (lf 135805189808295) (lf 139648446742556)) (node (node (lf 12013838499) (lf 108863999754248) (lf 12013838499) (lf 12013838499)) (lf 6375989323) (lf 1859795) (lf 2080894))) (node (node (node (lf 9887652997286160605188) (lf 139653412798566) (lf 9887652997286160605188) (lf 9887652997286160605188)) (node (lf 12819226795) (lf 6494001592850987663380) (lf 12819226795) (lf 12819226795)) (lf 16711885013) (lf 3326223)) (node (node (lf 1237015) (lf 1103496267982045206) (lf 1237015) (lf 1237015)) (node (lf 140200686117047) (lf 101166076461092) (lf 140200686117047) (lf 140200686117047)) (lf 123710025212065) (lf 3391835)) (node (node (lf 2080595991) (lf 134704133898320) (lf 2080595991) (lf 2080595991)) (node (lf 127007486189767) (lf 8191246185913173721150) (lf 127007486189767) (lf 127007486189767)) (lf 16040878283) (lf 8412724189696705167388)) (node (node (lf 1026915284114751620) (lf 1071965570347876360) (lf 1026915284114751620) (lf 1026915284114751620)) (lf 53331750412361) (lf 1040503) (lf 105565330604086))) (node (node (node (lf 1433745) (lf 9150621011627589025888) (lf 1433745) (lf 1433745)) (node (lf 450611) (lf 7969849206241004863510) (lf 450611) (lf 450611)) (lf 999920078253867210) (lf 3211553)) (node (node (lf 14564139157) (lf 1103489671583268896) (lf 14564139157) (lf 14564139157)) (node (lf 106115691421873) (lf 891813892429758502) (lf 106115691421873) (lf 106115691421873)) (lf 15369789635) (lf 3309935)) (node (node (lf 8191210140627843104918) (lf 972859988789870600) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 57729259986953) (lf 936857581124190278) (lf 57729259986953) (lf 57729259986953)) (lf 2089199) (lf 8486403088396713525292)) (node (node (lf 7046750217) (lf 7010429357724455305228) (lf 7046750217) (lf 7046750217)) (lf 6107603027) (lf 1693419988130267224) (lf 8486529194683838267446))) (node (node (node (lf 10805715085) (lf 134703462531080) (lf 10805715085) (lf 10805715085)) (node (lf 135802102669463) (lf 7969786158045244817434) (lf 135802102669463) (lf 135802102669463)) (lf 15101304989) (lf 3359035)) (node (node (lf 981871590655615122) (lf 101166210785318) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 6644342851) (lf 972868785957175334) (lf 6644342851) (lf 6644342851)) (lf 134155788370084) (lf 3391869)) (node (node (lf 106113677893777) (lf 101166210138120) (lf 106113677893777) (lf 106113677893777)) (lf 114362699792580) (lf 1949872) (lf 126456722931776)) (node (node (lf 24741897609229) (lf 828750301761896460) (lf 24741897609229) (lf 24741897609229)) (lf 121510599237829) (lf 1720444884563640382) (lf 9371972915721065496640))))) (node (node (node (node (node (lf 548869) (lf 139651399532616) (lf 548869) (lf 548869)) (node (lf 97318390292621) (lf 7969732107153134878732) (lf 97318390292621) (lf 97318390292621)) (lf 9002984002601856041108) (lf 140204243271870)) (node (node (lf 14027202705) (lf 7852589064) (lf 14027202705) (lf 14027202705)) (node (lf 7010591510958326464662) (lf 7969849208440028119066) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 69825498701915) (lf 3440961)) (node (node (lf 18143888236565) (lf 1103490771766001706) (lf 18143888236565) (lf 18143888236565)) (node (lf 15235326147) (lf 972870984980430890) (lf 15235326147) (lf 15235326147)) (lf 61029942616103) (lf 3383707)) (node (node (lf 15101075617) (lf 91266444738568) (lf 15101075617) (lf 15101075617)) (lf 181424653688898) (lf 974899) (lf 123158724870216))) (node (node (node (lf 4630618117) (lf 126458065109076) (lf 4630618117) (lf 4630618117)) (node (lf 3154468903) (lf 828747003763834900) (lf 3154468903) (lf 3154468903)) (lf 6510288969) (lf 3260681)) (node (node (lf 1220629) (lf 1103473178103300116) (lf 1220629) (lf 1220629)) (node (lf 105565801250972) (lf 891800694129475616) (lf 105565801250972) (lf 105565801250972)) (lf 1843297) (lf 3260753)) (node (node (lf 121506572181645) (lf 1103500668712976446) (lf 121506572181645) (lf 121506572181645)) (node (lf 125908377182341) (lf 909835988728627270) (lf 125908377182341) (lf 125908377182341)) (lf 1108016365720617126) (lf 7822284264148849655836)) (node (node (lf 12013887651) (lf 891817184522125320) (lf 12013887651) (lf 12013887651)) (lf 14027448523) (lf 958565) (lf 136353669906516))) (node (node (node (lf 95118293049477) (lf 9371954912317672259668) (lf 95118293049477) (lf 95118293049477)) (node (lf 1450033) (lf 7010456384819777716246) (lf 1450033) (lf 1450033)) (lf 1794139) (lf 3211543)) (node (node (lf 12282224791) (lf 1103469879971020826) (lf 12282224791) (lf 12282224791)) (node (lf 864796144030826654) (lf 972867686445547556) (lf 864796144030826654) (lf 864796144030826654)) (lf 123709890896033) (lf 3514795)) (node (node (lf 6375858207) (lf 720652908340805640) (lf 6375858207) (lf 6375858207)) (node (lf 126457663250626) (lf 972881980096708670) (lf 126457663250626) (lf 126457663250626)) (lf 15973761194) (lf 9372062967922403770396)) (node (node (lf 127005875364007) (lf 118754235842568) (lf 127005875364007) (lf 127005875364007)) (lf 1513262256791027728) (lf 17114800375) (lf 9150449851752004452406))) (node (node (node (lf 113261375897744) (lf 134699569741832) (lf 113261375897744) (lf 113261375897744)) (node (lf 34638307680279) (lf 972859989864153110) (lf 34638307680279) (lf 34638307680279)) (lf 1810525) (lf 3227943)) (node (node (lf 118759605059732) (lf 1103475378200330276) (lf 118759605059732) (lf 118759605059732)) (node (lf 106115557105825) (lf 101166210678822) (lf 106115557105825) (lf 106115557105825)) (lf 1859779) (lf 3506547)) (node (node (lf 87046201075363972919820304) (lf 972862187813158920) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 48933166948361) (lf 972891875701358672) (lf 48933166948361) (lf 48933166948361)) (lf 16040911023) (lf 8486529189186280128556)) (node (node (lf 1333122667527847972) (lf 7969660049559096819724) (lf 1333122667527847972) (lf 1333122667527847972)) (lf 14295916691) (lf 136905573990584) (lf 8486403099391829803072)))) (node (node (node (node (lf 1335429) (lf 9150539933640156676168) (lf 1335429) (lf 1335429)) (node (lf 97318390243469) (lf 747674510937079820) (lf 97318390243469) (lf 97318390243469)) (lf 6376071191) (lf 3162371)) (node (node (lf 1812111379) (lf 1103466580496564236) (lf 1812111379) (lf 1812111379)) (node (lf 9076653869361651826838) (lf 891797395594592282) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 140202833862875) (lf 3342661)) (node (node (lf 88521223397525) (lf 1103489672657010736) (lf 88521223397525) (lf 88521223397525)) (node (lf 15235375299) (lf 891809490222497840) (lf 15235375299) (lf 15235375299)) (lf 108203214755541699262988326) (lf 3539327)) (node (node (lf 2617548835) (lf 855780690384781320) (lf 2617548835) (lf 2617548835)) (lf 119860593516738) (lf 2023669) (lf 139651399532616))) (node (node (node (lf 10000375941) (lf 139652607492186) (lf 10000375941) (lf 10000375941)) (node (lf 7449468967) (lf 7969687075554907602964) (lf 7449468967) (lf 7449468967)) (lf 66526426865737) (lf 3244301)) (node (node (lf 14295408787) (lf 1103496267847827476) (lf 14295408787) (lf 14295408787)) (node (lf 8523358271) (lf 8191102056431446442020) (lf 8523358271) (lf 8523358271)) (lf 53332690018337) (lf 3424597)) (node (node (lf 8117414157133615939724) (lf 1103500669115629636) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 8412670170696942895236) (lf 1071965575314260038) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 8121032807) (lf 116558702215196)) (node (node (lf 6778363941) (lf 891820483057057800) (lf 6778363941) (lf 6778363941)) (lf 13893198023) (lf 2007253) (lf 136354475212896))) (node (node (node (lf 94568470151309) (lf 8412724223781565628506) (lf 94568470151309) (lf 94568470151309)) (node (lf 11879702701) (lf 738672809240461334) (lf 11879702701) (lf 11879702701)) (lf 122610379350219) (lf 3326231)) (node (node (lf 12416376981) (lf 1103486372645683226) (lf 12416376981) (lf 12416376981)) (node (lf 9371810785588483047582) (lf 7010555472807673069606) (lf 9371810785588483047582) (lf 9371810785588483047582)) (lf 1013431976714698912) (lf 3359079)) (node (node (lf 14966595743) (lf 76972793364488) (lf 14966595743) (lf 14966595743)) (node (lf 57729259987013) (lf 891820485338775620) (lf 57729259987013) (lf 57729259987013)) (lf 1957999) (lf 1409068)) (node (node (lf 126456052433063) (lf 5682263784414951669772) (lf 126456052433063) (lf 126456052433063)) (lf 15101206729) (lf 17114783927) (lf 125356540198966))) (node (node (node (lf 3288473613) (lf 134700912082952) (lf 3288473613) (lf 3288473613)) (node (lf 11437512784544503578646) (lf 7010483408616565243930) (lf 11437512784544503578646) (lf 11437512784544503578646)) (lf 6510321749) (lf 3244331)) (node (node (lf 6107144219) (lf 1103490771363348516) (lf 6107144219) (lf 6107144219)) (node (lf 869299194305052832) (lf 855775195645329446) (lf 869299194305052832) (lf 869299194305052832)) (lf 57731139018789) (lf 3424633)) (node (node (lf 123705863954589) (lf 747687700647411720) (lf 123705863954589) (lf 123705863954589)) (lf 57729796874249) (lf 16040911055) (lf 123157516910646)) (node (node (lf 1342097980676988962) (lf 6125012663782550487052) (lf 1342097980676988962) (lf 1342097980676988962)) (lf 1744981) (lf 2007229) (lf 136352327729216)))) (node (node (node (node (lf 1597603) (lf 9150611991234194735176) (lf 1597603) (lf 1597603)) (node (lf 846773498580123788) (lf 855785093665898508) (lf 846773498580123788) (lf 846773498580123788)) (lf 6375923735) (lf 3318163)) (node (node (lf 12013707411) (lf 1103489670241091596) (lf 12013707411) (lf 12013707411)) (node (lf 16711688377) (lf 8191093047033168429088) (lf 16711688377) (lf 16711688377)) (lf 140202699612367) (lf 3342663)) (node (node (lf 103914386186389) (lf 134701986414640) (lf 103914386186389) (lf 103914386186389)) (node (lf 11953868501719538221060) (lf 999895881279586352) (lf 11953868501719538221060) (lf 11953868501719538221060)) (lf 135805726941383) (lf 1277980)) (node (node (lf 6644097059) (lf 96764002959368) (lf 6644097059) (lf 6644097059)) (lf 6376005711) (lf 2023651) (lf 1867876))) (node (node (node (lf 13221666949) (lf 126459138850916) (lf 13221666949) (lf 13221666949)) (node (lf 12819243183) (lf 7305631310497920057364) (lf 12819243183) (lf 12819243183)) (lf 15101272277) (lf 3244303)) (node (node (lf 14295408773) (lf 1103478675795738646) (lf 14295408773) (lf 14295408773)) (node (lf 8523341879) (lf 7969786163542802956324) (lf 8523341879) (lf 8523341879)) (lf 12986944728738600517664) (lf 3359063)) (node (node (lf 2214846487) (lf 134703462809670) (lf 2214846487) (lf 2214846487)) (node (lf 6912811079) (lf 7969876249829001691198) (lf 6912811079) (lf 6912811079)) (lf 7047258185) (lf 139648446742556)) (node (node (lf 125355869642914) (lf 936857579513495560) (lf 125355869642914) (lf 125355869642914)) (lf 16040714439) (lf 991351) (lf 139653278580836))) (node (node (node (lf 647215) (lf 8486529217773582450784) (lf 647215) (lf 647215)) (node (lf 11879686289) (lf 7969786155846221561878) (lf 11879686289) (lf 11879686289)) (lf 122610245066907) (lf 3277083)) (node (node (lf 14564139159) (lf 1103473178908606496) (lf 14564139159) (lf 14564139159)) (node (lf 175926223028272) (lf 792724800862027814) (lf 175926223028272) (lf 175926223028272)) (lf 6913040483) (lf 3162479)) (node (node (lf 12819095703) (lf 792714901499052040) (lf 12819095703) (lf 12819095703)) (node (lf 44535120453641) (lf 972885278631592004) (lf 44535120453641) (lf 44535120453641)) (lf 1648378493358686254) (lf 139649520484396)) (node (node (lf 7046750245) (lf 6272559594774731063308) (lf 7046750245) (lf 7046750245)) (lf 1008921229322158224) (lf 13872496543863466164312) (lf 8412724203990356328502))) (node (node (node (lf 5435957257) (lf 16443179016) (lf 5435957257) (lf 5435957257)) (node (lf 105015777091735) (lf 7010501423015074758682) (lf 105015777091735) (lf 105015777091735)) (lf 14832853205) (lf 3424567)) (node (node (lf 120407060603027) (lf 1103503965503078436) (lf 120407060603027) (lf 120407060603027)) (node (lf 4765294659) (lf 7969903258232626429990) (lf 4765294659) (lf 4765294659)) (lf 107598678076773038304034852) (lf 3539321)) (node (node (lf 10805813393) (lf 999889283538255880) (lf 10805813393) (lf 10805813393)) (lf 119311039013063) (lf 140203773452463) (lf 1572928)) (node (node (lf 1417261) (lf 7674539165976971395084) (lf 1417261) (lf 1417261)) (lf 102762974726248130400518164) (lf 69826975227999) (lf 8412724209487914467392)))) (node (node (node (node (lf 2483101701) (lf 9372062992111659581512) (lf 2483101701) (lf 2483101701)) (node (lf 3288719403) (lf 936825695286984716) (lf 3288719403) (lf 3288719403)) (lf 1777753) (lf 3383707)) (node (node (lf 14161207443) (lf 134699570495500) (lf 14161207443) (lf 14161207443)) (node (lf 172627486720026) (lf 747685506053357600) (lf 172627486720026) (lf 172627486720026)) (lf 1144037465621479582) (lf 3342667)) (node (node (lf 121506840682645) (lf 134704134553680) (lf 121506840682645) (lf 121506840682645)) (node (lf 125908377182403) (lf 909834889216999492) (lf 125908377182403) (lf 125908377182403)) (lf 1108016365720846534) (lf 7084369465202851627036)) (node (node (lf 15235063971) (lf 111063023042568) (lf 15235063971) (lf 15235063971)) (lf 7449731147) (lf 1859763) (lf 119860995244116))) (node (node (node (lf 1206980094371930116) (lf 139654620758136) (lf 1206980094371930116) (lf 1206980094371930116)) (node (lf 16040452267) (lf 828753600833699860) (lf 16040452267) (lf 16040452267)) (lf 15101272265) (lf 3178773)) (node (node (lf 3691241495) (lf 1103500666028621846) (lf 3691241495) (lf 3691241495)) (node (lf 140200686117039) (lf 7453340379872779288612) (lf 140200686117039) (lf 140200686117039)) (lf 123710025179345) (lf 3318163)) (node (node (lf 4228112411) (lf 134704670769240) (lf 4228112411) (lf 4228112411)) (node (lf 113263121064130) (lf 891817186803892286) (lf 113263121064130) (lf 113263121064130)) (lf 16040878251) (lf 9150593952646429409308)) (node (node (lf 125355869642884) (lf 972888576092618760) (lf 125355869642884) (lf 125355869642884)) (lf 12396644407632502259728) (lf 8523800631) (lf 7822284278442500816950))) (node (node (node (lf 1695889) (lf 9371981940512506298464) (lf 1695889) (lf 1695889)) (node (lf 12282388643) (lf 8191210135125922136086) (lf 12282388643) (lf 12282388643)) (lf 999920078253867162) (lf 3244321)) (node (node (lf 14564139169) (lf 1103496268653133856) (lf 14564139169) (lf 14564139169)) (node (lf 106115691389105) (lf 909828290939273254) (lf 106115691389105) (lf 106115691389105)) (lf 15369789603) (lf 3342703)) (node (node (lf 1318945) (lf 82470351585288) (lf 1318945) (lf 1318945)) (node (lf 48933703852101) (lf 972886378143219782) (lf 48933703852101) (lf 48933703852101)) (lf 1958095) (lf 116559775957036)) (node (node (lf 3288637449) (lf 7231790286609372577804) (lf 3288637449) (lf 3288637449)) (lf 745555) (lf 136905775325369) (lf 9371972910223507357750))) (node (node (node (lf 11879456909) (lf 134703730999304) (lf 11879456909) (lf 11879456909)) (node (lf 105015642841239) (lf 855785094605422618) (lf 105015642841239) (lf 105015642841239)) (lf 14832803997) (lf 3391803)) (node (node (lf 119857371906203) (lf 134702523793446) (lf 119857371906203) (lf 119857371906203)) (node (lf 5033746499) (lf 999890383721447462) (lf 5033746499) (lf 5033746499)) (lf 1099004218327990436) (lf 3416479)) (node (node (lf 123705863938193) (lf 855775192826560520) (lf 123705863938193) (lf 123705863938193)) (lf 118760746303684) (lf 15973613744) (lf 136352327729216)) (node (node (lf 26941055082509) (lf 7010483400919983849484) (lf 26941055082509) (lf 26941055082509)) (lf 119311307415701) (lf 1720444884563509310) (lf 9371981922920320254016))))) (node (node (node (node (node (lf 548883) (lf 8265096218100487585864) (lf 548883) (lf 548883)) (node (lf 103915460059301) (lf 6494001588452941152268) (lf 103915460059301) (lf 103915460059301)) (lf 9003002017000365523092) (lf 140204243140798)) (node (node (lf 936845490254913676) (lf 16442523656) (lf 936845490254913676) (lf 936845490254913676)) (node (lf 9076653869361651925158) (lf 8191210137324945391642) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 8523620447) (lf 3522881)) (node (node (lf 18143888236557) (lf 1103500667370799146) (lf 18143888236557) (lf 18143888236557)) (node (lf 13624729795) (lf 101166881767472) (lf 13624729795) (lf 13624729795)) (lf 57731273252903) (lf 3408255)) (node (node (lf 123708011454609) (lf 1071947978161569800) (lf 123708011454609) (lf 123708011454609)) (lf 1486237360290619458) (lf 811091) (lf 125357748158536))) (node (node (node (lf 2483200005) (lf 136353669906516) (lf 2483200005) (lf 2483200005)) (node (lf 4228243499) (lf 7010456383720266088468) (lf 4228243499) (lf 4228243499)) (lf 8120967257) (lf 3326217)) (node (node (lf 1243008891726479364) (lf 1103475377126588436) (lf 1243008891726479364) (lf 1243008891726479364)) (node (lf 1564735) (lf 936836690403262496) (lf 1564735) (lf 1564735)) (lf 53332690051161) (lf 3342673)) (node (node (lf 6936696433977169445004) (lf 134702925938750) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 1026937276696404162) (lf 936857586492899398) (lf 1026937276696404162) (lf 1026937276696404162)) (lf 9076870067985174806694) (lf 8265006121918684200988)) (node (node (lf 15235113123) (lf 936853181466918920) (lf 15235113123) (lf 15235113123)) (lf 14027448519) (lf 958549) (lf 139652204838996))) (node (node (node (lf 774704907479523460) (lf 8486529211176512684116) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 4362477615) (lf 8191048005539336503318) (lf 4362477615) (lf 4362477615)) (lf 52232909840411) (lf 3227927)) (node (node (lf 100615985488019) (lf 1103472078994309146) (lf 100615985488019) (lf 100615985488019)) (node (lf 1144019871287656622) (lf 999889284209819684) (lf 1144019871287656622) (lf 1144019871287656622)) (lf 123709622460577) (lf 3391845)) (node (node (lf 10805829787) (lf 747674506507681800) (lf 10805829787) (lf 10805829787)) (node (lf 1646665) (lf 999903577860980798) (lf 1646665) (lf 1646665)) (lf 15973564586) (lf 100067101294636)) (node (node (lf 100067236438178) (lf 122052770775048) (lf 100067236438178) (lf 100067236438178)) (lf 123709085573321) (lf 16712130791) (lf 9371810780636921724982))) (node (node (node (lf 1187857) (lf 134700106678280) (lf 1187857) (lf 1187857)) (node (lf 34638307581975) (lf 6051252716781923729434) (lf 34638307581975) (lf 34638307581975)) (lf 6510321755) (lf 3309863)) (node (node (lf 118759605141654) (lf 134702523777060) (lf 118759605141654) (lf 118759605141654)) (node (lf 106115288670369) (lf 1071957877524906022) (lf 106115288670369) (lf 106115288670369)) (lf 1859747) (lf 3252619)) (node (node (lf 10625756967207516225552) (lf 747685501624123400) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 57729259970569) (lf 999917871512141912) (lf 57729259970569) (lf 57729259970569)) (lf 17114718415) (lf 105565330604086)) (node (node (lf 1333122667527831560) (lf 8191020978444014092300) (lf 1333122667527831560) (lf 1333122667527831560)) (lf 14698569923) (lf 893021) (lf 116561118134336)))) (node (node (node (node (lf 1597573) (lf 8265123239698251857992) (lf 1597573) (lf 1597573)) (node (lf 103915728511117) (lf 7969759128750899150860) (lf 103915728511117) (lf 103915728511117)) (lf 5973270551) (lf 3187075)) (node (node (lf 1812127763) (lf 1103469879031496716) (lf 1812127763) (lf 1812127763)) (node (lf 9076653868811560468630) (lf 936833391868379162) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 123710025195679) (lf 3162439)) (node (node (lf 88521223397517) (lf 1103490772168654896) (lf 88521223397517) (lf 88521223397517)) (node (lf 8338874188302428700867) (lf 7969903263730184568880) (lf 8338874188302428700867) (lf 8338874188302428700867)) (lf 131407143526599) (lf 94568469331996)) (node (node (lf 2885984291) (lf 891809487940616200) (lf 2885984291) (lf 2885984291)) (lf 1695823) (lf 2007267) (lf 1736788))) (node (node (node (lf 11074117765) (lf 125359358771296) (lf 11074117765) (lf 11074117765)) (node (lf 7449600047) (lf 6125039689778361270292) (lf 7449600047) (lf 7449600047)) (lf 66526963769417) (lf 3260685)) (node (node (lf 117108525670547) (lf 134700107366420) (lf 117108525670547) (lf 117108525670547)) (node (lf 35738356211759) (lf 747687705076613156) (lf 35738356211759) (lf 35738356211759)) (lf 53332689952801) (lf 3473749)) (node (node (lf 8117414157133615890572) (lf 134703328591940) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 1026937276495052932) (lf 114361558171728) (lf 1026937276495052932) (lf 1026937276495052932)) (lf 7047274569) (lf 123155772080156)) (node (node (lf 125905692565667) (lf 936856480001851400) (lf 125905692565667) (lf 125905692565667)) (lf 14966972619) (lf 2023543) (lf 139653010145376))) (node (node (node (lf 253969) (lf 8486511200076538052698) (lf 253969) (lf 253969)) (node (lf 12953460911) (lf 828753600967917590) (lf 12953460911) (lf 12953460911)) (lf 121510733439179) (lf 3162395)) (node (node (lf 14563860629) (lf 1103500666297057306) (lf 14563860629) (lf 14563860629)) (node (lf 1144019320927797406) (lf 7305703377987562766374) (lf 1144019320927797406) (lf 1144019320927797406)) (lf 1013431976446263456) (lf 3424615)) (node (node (lf 10671579287) (lf 693635708220506120) (lf 10671579287) (lf 10671579287)) (node (lf 40136939708425) (lf 7969930296323065118788) (lf 40136939708425) (lf 40136939708425)) (lf 69826438291535) (lf 123156845821996)) (node (node (lf 1035927981531652258) (lf 5903624713299868942348) (lf 1035927981531652258) (lf 1035927981531652258)) (lf 123709085524113) (lf 16577781943) (lf 126456051843126))) (node (node (node (lf 5435957261) (lf 134701180551176) (lf 5435957261) (lf 5435957261)) (node (lf 11437512784544503480342) (lf 7305631313796454940698) (lf 11437512784544503480342) (lf 11437512784544503480342)) (lf 6510321693) (lf 3260715)) (node (node (lf 10404368998033204142098) (lf 1103492970386636836) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 869299194036617376) (lf 7969885243834116915238) (lf 869299194036617376) (lf 869299194036617376)) (lf 107598678076773038304280644) (lf 3449251)) (node (node (lf 12953329823) (lf 792723697592205320) (lf 12953329823) (lf 12953329823)) (lf 57730333745161) (lf 16040911023) (lf 125356540198966)) (node (node (lf 11745468587) (lf 828747003226963980) (lf 11745468587) (lf 11745468587)) (lf 48933972254741) (lf 1810621) (lf 139650862661696)))) (node (node (node (node (lf 106663500726404) (lf 9371972920119112007752) (lf 106663500726404) (lf 106663500726404)) (node (lf 846771849111306380) (lf 999900281742016524) (lf 846771849111306380) (lf 846771849111306380)) (lf 7986536471) (lf 3449251)) (node (node (lf 14161191059) (lf 1103492968776024076) (lf 14161191059) (lf 14161191059)) (node (lf 136352328261814) (lf 6494001599448057430048) (lf 136352328261814) (lf 136352328261814)) (lf 140202699612319) (lf 3162443)) (node (node (lf 121506572230805) (lf 134702926594110) (lf 121506572230805) (lf 121506572230805)) (node (lf 11953940559313576148996) (lf 972881985465417790) (lf 11953940559313576148996) (lf 11953940559313576148996)) (lf 135805726941351) (lf 125354795368476)) (node (node (lf 11208532131) (lf 104465953177608) (lf 11208532131) (lf 11208532131)) (lf 7449747535) (lf 2023635) (lf 1884262))) (node (node (node (lf 13221798021) (lf 136354743648356) (lf 13221798021) (lf 13221798021)) (node (lf 16040468655) (lf 7674566191972782178324) (lf 16040468655) (lf 16040468655)) (lf 136903762026697) (lf 3260687)) (node (node (lf 117108525670533) (lf 134702523662358) (lf 117108525670533) (lf 117108525670533)) (node (lf 106115691372719) (lf 792723701350400036) (lf 106115691372719) (lf 106115691372719)) (lf 12986944727638820388896) (lf 3424599)) (node (node (lf 4228128799) (lf 1103500669920936016) (lf 4228128799) (lf 4228128799)) (node (lf 6912794691) (lf 7674737351848366751806) (lf 6912794691) (lf 6912794691)) (lf 8121032777) (lf 8265096193911231774748)) (node (node (lf 1026915284114751620) (lf 972886377069330440) (lf 1026915284114751620) (lf 1026915284114751620)) (lf 16040845519) (lf 8121147447) (lf 139653412798566))) (node (node (node (lf 1216014783430770704) (lf 9150612004428334268512) (lf 1216014783430770704) (lf 1216014783430770704)) (node (lf 12953460881) (lf 792716004769005590) (lf 12953460881) (lf 12953460881)) (lf 122610245001371) (lf 3326235)) (node (node (lf 12416458901) (lf 134702523744288) (lf 12416458901) (lf 12416458901)) (node (lf 175926223028256) (lf 855785095410728998) (lf 175926223028256) (lf 175926223028256)) (lf 15504023779) (lf 3244399)) (node (node (lf 14966579351) (lf 81370839941128) (lf 14966579351) (lf 14966579351)) (node (lf 57730333745223) (lf 8781623064364780814404) (lf 57730333745223) (lf 57730333745223)) (lf 13503584176538181550126) (lf 100067101294636)) (node (node (lf 3288653833) (lf 6493920523659648335884) (lf 3288653833) (lf 3288653833)) (lf 1728595) (lf 1693419988264583272) (lf 9150593966940080570422))) (node (node (node (lf 3288604689) (lf 134702925594632) (lf 3288604689) (lf 3288604689)) (node (lf 101717107859607) (lf 828753601236353050) (lf 101717107859607) (lf 101717107859607)) (lf 14832853149) (lf 3473719)) (node (node (lf 120407194820755) (lf 134701181108260) (lf 120407194820755) (lf 120407194820755)) (node (lf 5033730115) (lf 936839988938145830) (lf 5033730115) (lf 5033730115)) (lf 125909316706469) (lf 3187075)) (node (node (lf 12953329821) (lf 90166933094408) (lf 12953329821) (lf 12953329821)) (lf 119311039013061) (lf 16040730801) (lf 116561118134336)) (node (node (lf 26941055131685) (lf 7969687071156861091852) (lf 26941055131685) (lf 26941055131685)) (lf 119311307530437) (lf 69826438225983) (lf 9371954901322555981888)))) (node (node (node (node (lf 4630585349) (lf 119860995244116) (lf 4630585349) (lf 4630585349)) (node (lf 3288719399) (lf 972854492306014220) (lf 3288719399) (lf 3288719399)) (lf 6510288981) (lf 3178761)) (node (node (lf 12013756563) (lf 1103512759985618956) (lf 12013756563) (lf 12013756563)) (node (lf 12953559213) (lf 792721502327144480) (lf 12953559213) (lf 12953559213)) (lf 9371954918371161129118) (lf 3178833)) (node (node (lf 103914654638221) (lf 134704671424600) (lf 103914654638221) (lf 103914654638221)) (node (lf 125908377215173) (lf 936856486981271620) (lf 125908377215173) (lf 125908377215173)) (lf 1108016365720846502) (lf 7822239228152575868956)) (node (node (lf 11476983971) (lf 114361557975048) (lf 11476983971) (lf 11476983971)) (lf 6375989319) (lf 1728691) (lf 123159530176596))) (node (node (node (lf 1206988890464952324) (lf 8412724220483030745172) (lf 1206988890464952324) (lf 1206988890464952324)) (node (lf 12819226791) (lf 747678908983590932) (lf 12819226791) (lf 12819226791)) (lf 16711950553) (lf 3195157)) (node (node (lf 1252030385236402194) (lf 1103503964563554326) (lf 1252030385236402194) (lf 1252030385236402194)) (node (lf 140200686117023) (lf 855774096133701668) (lf 140200686117023) (lf 140200686117023)) (lf 123710025179297) (lf 3408225)) (node (node (lf 6375596059) (lf 134705073422430) (lf 6375596059) (lf 6375596059)) (node (lf 1035941177416278210) (lf 909831585313407038) (lf 1035941177416278210) (lf 1035941177416278210)) (lf 16040681643) (lf 9371954881531346681884)) (node (node (lf 6912663591) (lf 972891874627551240) (lf 6912663591) (lf 6912663591)) (lf 1513254010252492816) (lf 974951) (lf 8265006136212335362102))) (node (node (node (lf 1433759) (lf 9150621013826612281444) (lf 1433759) (lf 1433759)) (node (lf 12282388627) (lf 855766399552307222) (lf 12282388627) (lf 12282388627)) (lf 999920078253801626) (lf 3277089)) (node (node (lf 101165808402580) (lf 1103503965234642976) (lf 101165808402580) (lf 101165808402580)) (node (lf 106115691389089) (lf 936849888703545382) (lf 106115691389089) (lf 106115691389089)) (lf 1892579) (lf 3482023)) (node (node (lf 53330676293661) (lf 720660604922314760) (lf 53330676293661) (lf 53330676293661)) (node (lf 57729796874309) (lf 999907975907491910) (lf 57729796874309) (lf 57729796874309)) (lf 1958063) (lf 123156845821996)) (node (node (lf 7046832165) (lf 7305577262904345001996) (lf 7046832165) (lf 7046832165)) (lf 679955) (lf 136905708437720) (lf 9371981917422762115126))) (node (node (node (lf 14026940557) (lf 134704133701640) (lf 14026940557) (lf 14026940557)) (node (lf 100617327796375) (lf 882806692369694746) (lf 100617327796375) (lf 100617327796375)) (lf 1008927827197329564) (lf 3350935)) (node (node (lf 119857237680274) (lf 1103500667102363686) (lf 119857237680274) (lf 119857237680274)) (node (lf 13356277955) (lf 8781650069469870669862) (lf 13356277955) (lf 13356277955)) (lf 134155788124324) (lf 3441021)) (node (node (lf 123708011454621) (lf 891803990382395400) (lf 123708011454621) (lf 123708011454621)) (lf 118761216090310) (lf 15973613744) (lf 139650862661696)) (node (node (lf 59926403915789) (lf 7305631306099873546252) (lf 59926403915789) (lf 59926403915789)) (lf 121510330671253) (lf 140204310388927) (lf 9372062987713613070400))))) (node (node (node (node (node (lf 1161964990027153412) (lf 8412670170690432434248) (lf 1161964990027153412) (lf 1161964990027153412)) (node (lf 95119232770189) (lf 828753600296828940) (lf 95119232770189) (lf 95119232770189)) (lf 9003002018649834291348) (lf 140203706269886)) (node (node (lf 1204243) (lf 134706147213320) (lf 1204243) (lf 1204243)) (node (lf 9076653869361651925142) (lf 855768598575562778) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 8523604059) (lf 3547567)) (node (node (lf 15944730714125) (lf 134701583761450) (lf 15944730714125) (lf 15944730714125)) (node (lf 14161600707) (lf 7969849220534656024624) (lf 14161600707) (lf 14161600707)) (lf 61029808136231) (lf 3441023)) (node (node (lf 8265006124671624773776) (lf 891806189405683720) (lf 8265006124671624773776) (lf 8265006124671624773776)) (lf 14698537163) (lf 811059) (lf 126457259802696))) (node (node (node (lf 4630683653) (lf 123159932829786) (lf 4630683653) (lf 4630683653)) (node (lf 7449468971) (lf 7305604288900155785236) (lf 7449468971) (lf 7449468971)) (lf 8120901705) (lf 3178765)) (node (node (lf 10182981046450943836164) (lf 1103486372243030036) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 4362592311) (lf 6494001601647080685604) (lf 4362592311) (lf 4362592311)) (lf 53332690051105) (lf 3375445)) (node (node (lf 8117288054694580748428) (lf 1103490773510832196) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 954873085387358340) (lf 999907981276201030) (lf 954873085387358340) (lf 954873085387358340)) (lf 66527500755045) (lf 9150449837458353291292)) (node (node (lf 8338730055520019054755) (lf 972881979022753800) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 14966989007) (lf 2040053) (lf 139652607492186))) (node (node (node (lf 85771571798148) (lf 9150611997831264501844) (lf 85771571798148) (lf 85771571798148)) (node (lf 4362477613) (lf 720658410730946582) (lf 4362477613) (lf 4362477613)) (lf 12765570287955625001034) (lf 3277079)) (node (node (lf 100066162565266) (lf 1103473178505953306) (lf 100066162565266) (lf 100066162565266)) (node (lf 1144019871287656606) (lf 828755801064947750) (lf 1144019871287656606) (lf 1144019871287656606)) (lf 1013431976714764496) (lf 3424613)) (node (node (lf 10805829783) (lf 792710503452475400) (lf 10805829783) (lf 10805829783)) (node (lf 44535120453701) (lf 7674737355146901635140) (lf 44535120453701) (lf 44535120453701)) (lf 15168258218) (lf 105564659515436)) (node (node (lf 126455515504802) (lf 130849266532360) (lf 126455515504802) (lf 126455515504802)) (lf 14027448521) (lf 16712130743) (lf 8412616117599299239990))) (node (node (node (lf 1140957193) (lf 134700240912392) (lf 1140957193) (lf 1140957193)) (node (lf 11437260579116744491030) (lf 6125039693076896153626) (lf 11437260579116744491030) (lf 11437260579116744491030)) (lf 6241869909) (lf 3375401)) (node (node (lf 118759605141652) (lf 1103486373316771876) (lf 118759605141652) (lf 118759605141652)) (node (lf 869299194305118384) (lf 7305766428382346068006) (lf 869299194305118384) (lf 869299194305118384)) (lf 1876069) (lf 3375481)) (node (node (lf 10805829789) (lf 792721498568917000) (lf 10805829789) (lf 10805829789)) (node (lf 57730333810761) (lf 1071978764487688286) (lf 57730333810761) (lf 57730333810761)) (lf 17114718383) (lf 1490998)) (node (node (lf 1400875) (lf 666609717644263436) (lf 1400875) (lf 1400875)) (lf 14698569875) (lf 208914994790492) (lf 125357211287616)))) (node (node (node (node (lf 1335443) (lf 9150593976835685220424) (lf 1335443) (lf 1335443)) (node (lf 846773498580123812) (lf 7969786150348663422988) (lf 846773498580123812) (lf 846773498580123812)) (lf 6376022087) (lf 3195139)) (node (node (lf 10134659219) (lf 1103472078054785036) (lf 10134659219) (lf 10134659219)) (node (lf 12953526455) (lf 972862188887408666) (lf 12953526455) (lf 12953526455)) (lf 140202833862863) (lf 3227975)) (node (node (lf 121506840682651) (lf 1103500667773452336) (lf 121506840682651) (lf 121506840682651)) (node (lf 1613893) (lf 8191327243009885143088) (lf 1613893) (lf 1613893)) (lf 131407143526567) (lf 100066027552796)) (node (node (lf 2886000675) (lf 972874282441244680) (lf 2886000675) (lf 2886000675)) (lf 5436465227) (lf 2007251) (lf 1785946))) (node (node (node (lf 13221601413) (lf 126458870415456) (lf 13221601413) (lf 13221601413)) (node (lf 11879702699) (lf 828750302298767380) (lf 11879702699) (lf 11879702699)) (lf 123709622493385) (lf 3326221)) (node (node (lf 10537312389) (lf 1103472078725873686) (lf 10537312389) (lf 10537312389)) (node (lf 69823350956087) (lf 7969759141945038684196) (lf 69823350956087) (lf 69823350956087)) (lf 53332287299617) (lf 3490133)) (node (node (lf 1302559) (lf 1103496271203270726) (lf 1302559) (lf 1302559)) (node (lf 1026937276696404100) (lf 999917876880851032) (lf 1026937276696404100) (lf 1026937276696404100)) (lf 66527500738633) (lf 126454307012636)) (node (node (lf 125905692565637) (lf 972885277557686280) (lf 125905692565637) (lf 125905692565637)) (lf 16040714443) (lf 8523817079) (lf 126459138850916))) (node (node (node (lf 385041) (lf 9371972930014716657754) (lf 385041) (lf 385041)) (node (lf 106114751766673) (lf 7010510428015306260502) (lf 106114751766673) (lf 106114751766673)) (lf 121510733373595) (lf 3195163)) (node (node (lf 12416458903) (lf 134700510019610) (lf 12416458903) (lf 12416458903)) (node (lf 1581121) (lf 7969786164642314584102) (lf 1581121) (lf 1581121)) (lf 1013430876934635680) (lf 3457383)) (node (node (lf 12819095707) (lf 720657306387382280) (lf 12819095707) (lf 12819095707)) (node (lf 48933703852103) (lf 936856481612562500) (lf 48933703852103) (lf 48933703852103)) (lf 69826438291503) (lf 125355869110316)) (node (node (lf 3288653861) (lf 6051198665889813790732) (lf 3288653861) (lf 3288653861)) (lf 14027399313) (lf 1144050661371723958) (lf 8412670160794827784246))) (node (node (node (lf 2214731785) (lf 134701314785288) (lf 2214731785) (lf 2214731785)) (node (lf 101717107957927) (lf 7674566195271317061658) (lf 101717107957927) (lf 101717107957927)) (lf 6241820701) (lf 3359031)) (node (node (lf 87421711769747) (lf 1103496268921569316) (lf 87421711769747) (lf 87421711769747)) (node (lf 869298094524989600) (lf 8191246172719034187814) (lf 869298094524989600) (lf 869298094524989600)) (lf 107598678076773038304280612) (lf 3473785)) (node (node (lf 15100813471) (lf 101166075904008) (lf 15100813471) (lf 15100813471)) (lf 114912455614661) (lf 17114718415) (lf 126456051843126)) (node (node (lf 11611234467) (lf 7010456379322219577356) (lf 11611234467) (lf 11611234467)) (lf 102762974726248130400632900) (lf 16376365244) (lf 9150539929242110165056)))) (node (node (node (node (lf 872488965) (lf 9150620998433449492552) (lf 872488965) (lf 872488965)) (node (lf 846773498580074636) (lf 7969849200743446724620) (lf 846773498580074636) (lf 846773498580074636)) (lf 12618104422856315781190) (lf 3514795)) (node (node (lf 10403111059) (lf 1103496267310956556) (lf 10403111059) (lf 10403111059)) (node (lf 4228210715) (lf 828753601639006240) (lf 4228210715) (lf 4228210715)) (lf 1144037465621479630) (lf 3195211)) (node (node (lf 88521223348365) (lf 134703329247300) (lf 88521223348365) (lf 88521223348365)) (node (lf 117111478853827) (lf 104465953521726) (lf 117111478853827) (lf 117111478853827)) (lf 131407143297191) (lf 126454307012636)) (node (node (lf 11476967587) (lf 107764488110088) (lf 11476967587) (lf 11476967587)) (lf 5302214727) (lf 2023603) (lf 2031736))) (node (node (node (lf 1188989885118226436) (lf 136354877866086) (lf 1188989885118226436) (lf 1188989885118226436)) (node (lf 11745452199) (lf 7969714097152671875092) (lf 11745452199) (lf 11745452199)) (lf 14564368585) (lf 3293455)) (node (node (lf 954848892909928580) (lf 1103486372377247766) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 106115691372703) (lf 855785095276511268) (lf 106115691372703) (lf 106115691372703)) (lf 123710025212113) (lf 3490135)) (node (node (lf 6375612447) (lf 1103503968455868496) (lf 6375612447) (lf 6375612447)) (node (lf 12027736546106405347394) (lf 7969885257028256448574) (lf 12027736546106405347394) (lf 12027736546106405347394)) (lf 13282196222757368004680) (lf 9150539909450900865052)) (node (node (lf 125355399856260) (lf 108858631045128) (lf 125355399856260) (lf 125355399856260)) (lf 1712209) (lf 8523800679) (lf 139654620758136))) (node (node (node (lf 1302673) (lf 9371972933313251541088) (lf 1302673) (lf 1302673)) (node (lf 864788446912544912) (lf 7305766419586253045782) (lf 864788446912544912) (lf 864788446912544912)) (lf 120410684874907) (lf 3178785)) (node (node (lf 14563942549) (lf 1103486373048336416) (lf 14563942549) (lf 14563942549)) (node (lf 175926222913568) (lf 882806693175001126) (lf 175926222913568) (lf 175926222913568)) (lf 1876195) (lf 3285391)) (node (node (lf 14966841503) (lf 936831191234035720) (lf 14966841503) (lf 14966841503)) (node (lf 48933166964745) (lf 7969930297422576746566) (lf 48933166964745) (lf 48933166964745)) (lf 1958119) (lf 8412616112101741101100)) (node (node (lf 7046832167) (lf 828743704692031500) (lf 7046832167) (lf 7046832167)) (lf 696403) (lf 1693419988264583256) (lf 9371954895824997842998))) (node (node (node (lf 5436088337) (lf 134703328296968) (lf 5436088337) (lf 5436088337)) (node (lf 135802102669479) (lf 7969741122048971030554) (lf 135802102669479) (lf 135802102669479)) (lf 15101305045) (lf 3522871)) (node (node (lf 86871888846994) (lf 1103512761596231716) (lf 86871888846994) (lf 86871888846994)) (node (lf 5570601027) (lf 8191327237512327004198) (lf 5570601027) (lf 5570601027)) (lf 134155788370116) (lf 3219847)) (node (node (lf 15100813469) (lf 792724797103849480) (lf 15100813469) (lf 15100813469)) (lf 972891882211819716) (lf 1949904) (lf 125357211287616)) (node (node (lf 26941055131661) (lf 6125039685380314759180) (lf 26941055131661) (lf 26941055131661)) (lf 117112149942421) (lf 1720444884563640414) (lf 8486529200181396406336)))) (node (node (node (node (lf 1409392645) (lf 123159530176596) (lf 1409392645) (lf 1409392645)) (node (lf 4228259887) (lf 1071933684510949388) (lf 4228259887) (lf 4228259887)) (lf 5973385289) (lf 3211529)) (node (node (lf 14161240211) (lf 1103466581033435156) (lf 14161240211) (lf 14161240211)) (node (lf 12953559197) (lf 999900283084193824) (lf 12953559197) (lf 12953559197)) (lf 1144037465621381278) (lf 3211601)) (node (node (lf 121506840682637) (lf 134705074077790) (lf 121506840682637) (lf 121506840682637)) (node (lf 117111478853765) (lf 999906881764573252) (lf 117111478853765) (lf 117111478853765)) (lf 1071983720075411622) (lf 8264961085922410414108)) (node (node (lf 12013854883) (lf 122058139484168) (lf 12013854883) (lf 12013854883)) (lf 7449731143) (lf 1108019663920054450) (lf 125358553464916))) (node (node (node (lf 1206988891270283277) (lf 8486511196778003169364) (lf 1206988891270283277) (lf 1206988891270283277)) (node (lf 16040452263) (lf 792714905257377812) (lf 16040452263) (lf 16040452263)) (lf 16711885001) (lf 3227925)) (node (node (lf 10671546515) (lf 134700241584150) (lf 10671546515) (lf 10671546515)) (node (lf 140200551833775) (lf 891802893152731172) (lf 140200551833775) (lf 140200551833775)) (lf 123710025113761) (lf 3440993)) (node (node (lf 4228112407) (lf 666609712007053320) (lf 4228112407) (lf 4228112407)) (node (lf 126457260597442) (lf 936853183077679166) (lf 126457260597442) (lf 126457260597442)) (lf 15235375275) (lf 8486529180390187106332)) (node (node (lf 10847144912193109418018) (lf 114356189265928) (lf 10847144912193109418018) (lf 10847144912193109418018)) (lf 1513262256791076880) (lf 7986798647) (lf 8412580088802280210486))) (node (node (node (lf 1695903) (lf 9371981942711529554020) (lf 1695903) (lf 1695903)) (node (lf 100067571941522) (lf 891795196571336726) (lf 100067571941522) (lf 100067571941522)) (lf 990912328639266970) (lf 3326241)) (node (node (lf 118757994446996) (lf 134700912672800) (lf 118757994446996) (lf 118757994446996)) (node (lf 106115691323553) (lf 972878685722574886) (lf 106115691323553) (lf 106115691323553)) (lf 15504007363) (lf 3359091)) (node (node (lf 10625612834976808796176) (lf 101165404733448) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 44535120437257) (lf 8781650087062056714310) (lf 44535120437257) (lf 44535120437257)) (lf 17114718439) (lf 126455380754476)) (node (node (lf 7046733833) (lf 7453151215494289850380) (lf 7046733833) (lf 7046733833)) (lf 14698586323) (lf 136905708437688) (lf 9372062982216054931510))) (node (node (node (lf 11879587985) (lf 134704670638088) (lf 11879587985) (lf 11879587985)) (node (lf 105015642742935) (lf 891813891624452122) (lf 105015642742935) (lf 105015642742935)) (lf 1826911) (lf 3375425)) (node (node (lf 119857371898002) (lf 134701315325990) (lf 119857371898002) (lf 119857371898002)) (node (lf 13624713411) (lf 7969786166841337839658) (lf 13624713411) (lf 13624713411)) (lf 1892455) (lf 3473789)) (node (node (lf 12953329809) (lf 936839987327189000) (lf 12953329809) (lf 12953329809)) (lf 118761216090308) (lf 1704112) (lf 1638472)) (node (node (lf 97318390292645) (lf 7674566187574735667212) (lf 97318390292645) (lf 97318390292645)) (lf 9003002018649834406084) (lf 140203773386943) (lf 125357748158536))))))
set_option maxRecDepth 524288 in
private def p22312 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x32461d2833a991f12bc0b04c8d874a0f4a645c1210bdd322603e8123008d321e17e8326990b004c1944c838b4e17ba5f7c6c317dd32061f680a698e7040405b4c5585fa0d0a622c02d008d30ee179833698730e941a14c2f822e011a5d0c3cb0afd2e5e2ff82410595162620b86b70b112e2e016870380fa011a37fc07d00911bf617e832a823b047408f85ee86070c0c180859e8df704f436146f997d62fca37bc39507790a2e04083d285070a0c2cb828a8deb0e8461c46ed80662e2a372c07318a91b761c98c3a8db7022c61746d98b4e2e5a36bc13318e518c61c886308da70da45d044f18b4613c21f9c5a507e50fc62d283f08bab16842ea45d98b4217621f7c5a507dd13ce2d184f289db168c27644ef8b4613ba366c6ed0d991ad637686b48ce71bb433945e78df6179a31fc6e50c7d1b0e37a8c448c171bd430546958dea1b4a343c6f50d291a1634386848d831b0c36046b78d861ada357c6c30d5d1b3e36e86ce8d931b74364460f8e06183a365c7030d9519f633e86da8d4b19f4352468b8cfa1a2a35dc6bb0db11b4635d86d08cbb1b5c32e40078dee001a344c6f70d11179e37c85e68dc71bfc2f346df8dfa179a2c4c6e30b11183e36f8588800f183c003460b8c16001a5f9c08d17e513e62d484f8880316ac20044fd8b5213f227dc5a909f5101e2d58406880716ac20143ff8b560ffa202c5ab0809177e2d385de8bc3169c2f04c7f8b8a2f025cdc305173531f61208c0098f7138c00a4127853a083a092c1270bda0492612c13b04ca30925c8c4bf172131e634e83be98ef12f463ac14b093d19b62ac86068ca719b4329469b8cfa1a6a326c6f50c9931ce04480bc98e300441964c6f82a21912636c4af077531ae0a3806298d3004c1964c6781820282632c05700b61282624c083074a018a322c0830c670e9c031405580aa18cc3728645189202f2631c2d102bd3186346861c983330640b24c5f85f60e1262ec08318b51a5e37b869698b708bc0314c5984a6018a62bc23100c531561af83ba98a7005c01e463780aa18dc35d86d90aa931461c782fb0c630d4c19b460d80aa18343184c4f86e60f4a31cc63900a93136167825698970a9c0af4c4984c20712623c6210d41311631880548dc31bec37085889887128c1e04c4185fa0fec1934c3f84a20baa61ec01d06ca00da61dc4ad078130e62fa8554986f065c10946938cfa1a4a61ac02d040e30ce0cb81b0986308d42bb4c2f803201bc08180370c7a0292616cc1105ad2fd60ca8bf49857019c01c8c29806e309e310862a984b023405e4c2388ca0f6c24084489843120442b4c1f84660b22603c5a1180d307615582d28cf71bec33d4c1b80de04cc0af80bd183318d432d466d8dae19b2317c6a50cfa18ba60bc3a5182b0bf419d4c1380f6082c12b4bfd80f6082c5fe4c118dd61a0a607c231038930362ea8c0b8bce1ba437d86f88cd31b743344be780aa2f9c01b46178c2e1aba604c23117c11afe35f84b2980f16bc2ea46b98df61ae2375c6ed0dd5301631b805498070f2c26746a98d6e1b0c38446798df61aa230dc2d30c3619e22fdc5b9090a17ea5bcc52716f11c06381870117ad18f631e86f70c3d30061d480628cc71b943314bff8cb6188637286208c531bdc3144bfd805a01125fdc63300a91a3e372868e97f30e8c03146118c22015231ac6e50c89184630886348c831bd43204bf780aa2f9e5f3861c97eb08f413881c48c8f1b5c32946118c22191c05e4bf3827202f2327c6f70c9d1a3637a868c97e30b7c1644bef8cae05825f6c05704ad2fae32086f50c39199632c86138dee18f20ddc6130cc906ce0d9800b03752fa604b80fe97cf1bd43184be580ae01641664be3847a2f860ca81c497bf2dcc2e94bdd85fa0cfa5edc00d16ef004c0d842c78b5e2dda162c2c700ba0b1233bc55f0c05186630c867697b3067c0d0859e8bbb169c21a85dc8c2f185c3784bd78b5e17ea5e2cbc50cf1185637586150d060b4a306c60d0d3a0ef25eac081030d16f62de8333082d2f4e0cd80148c37186c33f4bd18b7617ea5e7c67f0cdf1c0c3374bcd887e2f025e5c15d05a92f261db85768baf16842eb46ab8dda1aaa5e3c5c30c052f1638186e6978701fc12b4bc18b4e17725dfc4170d4e1ace38186b2977b0954126806297770a7c2f74bb9847207c25dbc4b10d7f1bac37686be89ef16a427b4bb58b760abc1344bb38b4a107c1eb83ee976300240088326975f065c10281f0975b0ec45c74b85860a2e125d5c8250a6220825d4cba9137a0d444da4ba9974226fc1aa89b2974f015c02d8498974b0ec40aa849897470a742f74ba186ce0d3c4db4b9f8d222e7636b86468d8f179c36386ed0df9066e0cc819b0b3d2e6e1d5833a9733170c24b4b978bba17141a14b958aee15fc11a8b93876a018a5c8c3a7171f052c24c4b8d871e0efa5c5c011016d178e2d385e29713169c2e185e0970f01740c34b8587560e2a5c1c4c30bdd2e0625b85ee89370bfc5bf44978936017c24b4b7f87460e2a5bec2a10bdd2dee0ce81f096f316842ea84ef0dd21b1637d86c4878b0f141e6806296ef17545bac5f916e71b9c5b8c7030e0110b62d08535085a17625b7c5a10b6a175a5b6c3e107c600525b5c259054e0a625b4c19d046e0732223c46509020f6c22341e3837a078a2e9c5a10ba5) (ReplayFast.packedGroup 6 0x2d2e0ea8af0968f2d1c1af836516b12d1e5a3836b169534761b289268d6f16cc20b86b71a39374608480690075373e2f882ca994f04246534a6d86a229b201ec1fb00790efe35283be86ab0d541b089aa9693373c5a4836d1695373e1b1836516b524c66e6893106c6249a6e6c34d06b20d5c5a94dcb95f207545884dc986ae0d641a98b629b8f074455f4dc583ce2daa63cc701180d2f5e4db834913612d5e3618c788c1f183c1b4836b16b5183e5ab836d16b1064e374867907e506460c981910c1d2c7630b85d294db0d2c4d6499389aa13e2330c9931305148e34b866089db134c276451f8a46164c28f49fd869a2c724f8c209036125764ae8a6d020e27f24aec109020627c24a7c5a90bdd25362d785f692870aac5eb49419282253c49f8105129925064a08943020e25724a0c1090206250264dcc9b014d266658c89989b8719e435e846b0965362e00e8037062a1a2430f4c618a92362a177c29d04a20bba58cc35306be2c625b3c3d707dd2d7e1798c6096bb1a241894afd8b862f02577cb5d15f62bbc2808afc96bb2d9c5ae850316bd2d9e282850716cd37061578bd11b7f0b4c6dec6850e15264e0e7899292db17bc23d832692cf075c4b6496592ca075c4b34a9583b2078454a4a3f88ea17ba4a9ca3f12a6076451c4ab183aa07445584dbb89aa14824fdc5eb13f514fe29e853f0a352a7623d83fe95372a740ea8a9a9b7315ac6dbc4dd0a3536d617f838a9b67172c301445388a603fa6d8c141180936be17f8033002936b622a8b849b57088c0df4da980660ca419683fb06f9369e04d80c69b4b044469c4da382f617626d0c55f0b92180261cc37b18720dfa6cfc479099536762e582b90c09366e0a48d5a9b3316bc2e94d2b862234aa663ccc7025134d626b8c9d1a6a15026cbc4d509ed34c627c84f7006a34c26cac4d703da150a18cc31906420052638c00918e1364e15782d49b2310cc6964d8f92f22b5c1a68ad89b1b10e42f046778b9219da6c5c1ab09e536262e185de98a717142ef4aa183060bba541c0eb184529ee2a585f894d716cc2eb4a2f8aae15e2511ca2f144604144eb4a318b420acc16349fb99ee0852371c6e30d9213b2135c26b0c3217524f7c9ef14f628c408389fa93df27bc53546198c321bca50bca831542041450b4c27802e00dc6138c5293e7042408189f2944b15642bd49ef944a04244f74a7b820604144ec4a01820e2802520ca7b1426041c5204d87846e06740e34d85987a360e5f580bc9b0308c46be4d7f834606942cf4d7d832a071a6bdc6ff0542011a6bcc07f05ca095a6bbc3990d8535d60f08ae29ae7053c07b4d718b6e17e26b7c07f1adb05240314d6b80fe35a60a580629acf0ecc1a04d65845e07fc6b1c19703e11c0638086e6981716d42e945838b42302c5b7426d810201e44f0426784ce160c1364d61802e00ea6afc445070935761198256988f311c1de4c81804e32026adc23900c5356624d89de8c7b0d8c1f6863d006d355e044808d139518f631e80a6897312e408f81869aab001c30f4d53806a00526a8c5cd0b3d353e1cf8501066d35360a68097018d0cbe1d5832e9a97053c11c82c29a9301ec0244d47887a178a6a2c4d309dd350e1eb841d07e1350624285fb09661b0438446ab8d561c1a69fc4770bdd34f623b83fe9a77171c2ef4d39812203da69bc3df07fd34d611d8bae865f0c1419e4325864a00341974d33806a0cba698c2ff064d34be23284b29a5b11cc1ef84009a5719e436284ed0b0a0fba694c3df0809349e03f84c702962e52692c59909f213dc01a8301064d348e26b85409a431af42584d1f863a13da68ec6f10bad346e2d785d69a3308e41644d17816a101268ac4db09b20052689c3df08b131661258c5882d7159c2b2806302d60f442654d118ace018a0bdcc1105a905ae0bd816b00c5343e05884009a1b10846824d0b89ae13e2684c2510af5341e2ac86029a0b302c2eb4d038dd6175a680c3a707a2018a67fc07900c533f600481b0994b0bf41b8833a950b057c6528038948b00bc0234a43948604e467e4a43948a290c0a08a84948b04fc09d8143148932e60408cb899fb04f409d8a5a8c67052c040863299f7007c0348cf90dae19043134cf9821200e267bc5a9036d33d626e854099e711e40964c61803a0d3419b8c61006d33c60a6809701ed33be21d84cc99db04fc13280bc99d701b4011803c81f703dc07d809f08b133a6017804898f7139463d4ce788861262672c3a7093d144e0088093012a0d0c286c50d0a26167a671c47b0bdd0b8e17185ee99c30e9419e4cdf86e60d0266ec23300fe0b7c12b4cdb8902058266cc3930d85332e00b8cca99af054c0314cd585c217ba669c01706be32f2668c369199f00dc666c6250d4a0f02665c10500752f3e5e782d29993041c01d4cc780560122662c56f0c01330e16d82c29983135c27b4cbf8ab2151265ecc93006d32ee03083d2997312fc0c34cb7872a1b0a65ac157058532ce0158046995f01ec0168cae996308cc0ab8644995f082c0244b9382ae2e4a656c55b00c532ae04780c6995300d41934c7d82a631f2653c16100763296314865899470c0c1954ca187620d0a5c9c2411725327e1d88340993b135c2a34c9b8c7e18aa64cc2fd192f0ec419d4c958c9a03b2649c61f0c5200ea620c0331881)) (q (ReplayFast.packedGroup 6 0x26423d6c23f038d1e6e1e983a90af11e2e2d78b748ed716bc5b945f985661f0a211c02f084516f60ed81cf12f1108e15085a909f213644b6403f8ab63a740f781ed09ae00fc27c8d65040e13dc18c816700c60f3c741416781de02a40b38124807f16a41508e190ab6155c74e81ef03ce152c26b803f1906342c231847b1aca081c27b8d250afe0c3c5d883d300ae020407f8125014634ec12f859f0b5a1e643b985f90e0a1c1c33d86790d6a16f42118b6b0ed5108e20e84230f0116f61f987810f421e6c1ed84870b7917e615585f8885b268458281d515c500fe2d482a119c600fa0c9c47b16da00540568400807f16a41508e190ab6155c74e853d09ae07cc27b84f9040e110420f881d006a0c9c17e82f11aca2ec41878101007e10b42bf83d300ae020407f812501461e5c2d78192885b10b440d852d10c110b6404842d07b214ac428442d8d5e1bc43d6842d0f1500fe50e8b1116b600fc5b041938bae064c4044eb18186037a757c16702b13ab62ce82849d570aac14c498995922ac44c44ea984be0c0a3ddc2b30f753a9e33987069d4b11e46414e2f812602542cf417382e638ba751c14905913a6674c8ac903b22622750c151093d00fe1cb806b07063a1c01f4e9f938630ac50e4e9d8542135c2d48547075e13dc17f8a3f07152ed60de8bb490b306f442c4e9b87ce116a74cc1d703c225e270cc4790bdd253670c894c9d2f110406f4e958b2a0ffa749c05900ae0b2a748c23305953a3e15782d29d1b10ec60146a98b721aa42fb4e8b9b7a17e20b5c47902d618026f8c47b0801137e26f8df08d531aa420c465f8d4a197a306c0770c19387e2d78e1e9a0717ec68187068c5f18bc1dd455f8abe36842bc8e89996215da743c6870c4d3a16058843908013a0e0b980848a1306f42844e81875a126273fc3110efd39f627b8035036139ee21f8afc96eb2dd42eb4e7980be0f4a73bc3b5093139d65b88a7a994f16846534e73887e3972738c31909ed39be27c8e6d89ee00d45bbcb77064d39ae14885de9cd339a422f4247848e3702686c46b0f192ece02d849e963b16cc58e8bb2904f16cc686481d904e20726a8c0e9024921065db85d6901f002c0098326901716a426a8d50901314ac29a8808900b091c169441f883e1074212880a883f2014210841e900b21042138804883f107c407480b8846202a734c3ad093d1e9e24284810f4d3486053866502c1111e2408d21088d399e23d80b1086e101a732c59507ea2f026dfcdbf0bf1398e290851d1cc30ecc19d4bdf890a10945ef4855883a2152022c02b0089397e21c8e5d8526178a72dc2af0bf513862e684e10b3d381623d8e049a0b16846824e598b5e16c441c4e579736147a72ac4370801394e0ae8d929ca31e442368712903b2074232881e9c9f15242f3446788ce1e3a413c46708d6209a726c58b0b1a146a725c3cb19dd392624285f696f3134c2d88b789c8f16c43b74c31986215fa69dc2911a7539162158b6e9c87170c3004e418a9615da71bc5b11c6d38fe2a582430af938f64c9851f0afa2ea4604430b802600341854e3b8106095a71cc3cb0aed376e12183b70afd1cb61d7806286170c2c17f8dda8e571cb4395846d103d1cb6235846f0e5938861d18e209c6f149c2ea4dc3885220b242ac4851b86350a41ec41d10a91b1e212883c89df1b1c2774d038b5e340a71ac2a71c3538ce0a782c89a431ae46904c2d985a175a718c5bb055e17e2717c16700c515ee62c857a9c5b0c2c17f84f69c5706940cb84f89c3338643834e29829a025c07c4e2789aa1b4e2e2851a8c1f183c3694e25801a06da711c58b0bdd38861d7857a9bef37dc0724e1f8e02175a70ec4850965386e0bd8b6e9c331bac6034e17828a018a70ac5e70dd2301a709c145030d373646f893d095a24e2653c5af1a0931b60398c6c953701a46534a95952a2a6a289c06f02c10b961d98512807b01fc1724021804200f2536c35914d92d266e68b489bf701b401d44b9829612e26b7c2331add33e600f8cf899a701b466946dd80ee1b7262fc39718bd30ae00b8c2a858f1684163419f833e37ea6f7c38f1bdd37ae0a88dea9c2305446ee4de380f6378a6e8c01f1ba1383e1578bd0972f055c5cb4d4388d6350a6bdc07d1af532e60a58cb888a705442294baf84722eba644c02b19112dee11b8b7a9c1b0ed4705c23b00c538261d88ca49c0f0f7c702c0b10809380e21784c69c030ae46d94d458a5206ac2a48d449bff08c40e54dfd801e00240db4dfb84de0722172c2e5030d37e60ca81c897d72fac01b4df79956039a6d5c07d009512761da81570bfe1272538c18f1b55280601880b693eb27d45008a709b9311dc2004ba98b9a135428d460f8c1e2ea2369c60f137e1b4c4e1460f9b92183a229c09f08a531b61b48c6c9beb17b40f78214836b065c0da4df387be116a6f8c4e100292f7e2d78bdf0bed37be17a83849bdb00a41ae84eb062937ae1d6845509391c3638681ab0e2937a623c8b7c9bcf06540e64de58462071a6f1c203005e01121ecc46707b20fba5b9c5f716e6175a653c01f194d185630a85d8877f05841df865e9bc3155c28f4ddf8402095a6eec45501f1376e0d884fa9bb316ac2d38440950b01a45424dcf8aaa0b6c6e749f58212040c4fa4dd78b2a2f026eac4131381374e2ca859d0519) (q (ReplayFast.packedGroup 6 0x17a47a0c3cd0302133a79fc5cd05193cf626e85428a1316fc2844bc78ab215dc5e385789e273c4c6ff85789dcb13742b4854299c716ac1508ce2990b002c6424ec5876a3b12569c2b30b6a14ac4ba8619180d2ad62e485690a3925d60de8ee48cc32ad43308974956b2b4c0ea81d115692b4e55681db15a5058e25681629c8716ac23985ee978f390c6588bc69a4302240998d209e77196c0b04f0d88f63c32756c03307fd2efe5b383d7177d2abe1598259053129a626e8aae93db3ab453489ec9e7311ec2024f378aae33d2756c10913d927ae084810313d51fee2ca8eac8f831fec15987c09b7b16fc0de8ed8946f0e941a0461b96d60a9c30d4a339d861812516cdbd1b2528ae2188bc0944328844ee49f993f22742513c9e31456041451b4a219466041451349f99442041451649ed93f2040c4f64a69820e29a23d8c1ab0f611d163b681ab0e893cd60ea8a0a9e67006c01b4bd98396071c13b8bd89e63005c01c4f2f92ea0d5c55f4f2b89ae3caa796c08d01d93cae75f86449e530a7c0954d7f9afe07c2793c3ad1b693c960998ee09e47110c07c4f219afe2ee278fc36f182d3c7617d8397066d3c6e00b80369d5311dc21980e70992037c200828f02aa369a4c8c47713213a960048ea48537096414d4ea580220ca260cc01300223aa2527c133183202f2524ca4f14ba074c5244c8f85423a9211bc077191d06760ce823703893c6642988450852217278bc3ab060a0d0a78ac4710916116a789c23f039534be2408d2e9c0708fc6f346178c2e29aa6edc38f0779340e01a8e63038206c235ec4251a051ac623b83cb1c050b5e35886790d0a1af416b8ddb09693c461d6838a9e1f137428e4f0d96da0ffa710ce210ab61502176c16d056e0bb2785c38908b130fe14e8c3e9e1300d47594f0788423b5468d4f05888a29d2781c14501ed2fc60a48bf09e030064045810300de35460768d51006d3bfe1b78c989dfb0d8c65e41a583e206942a04efb895604dc2894ef9812e384231ec0190c793bde25d881a9deb01f41d18047001a0e2a779c4d70a853bc62ac85789ddf15642a14eed88e637ca775c47519052fae03786d700322faa774c10101ed0f7604483dd0831343e23d8d0e9cab11ec0588e549dcf11d45dd4ee584b209a2771c3d7082d3b86037815f17fe00da76fc43715bd3b7623d8bba9db7104c5704ed984b20a9c1344ed784a215e276ac6e91da719e45b34e858a2e1eb2035c47b1d0900860358020897301e425c4cf980d233e274dc4751d3534de2398d368deb08b437a4ed186be007401b4e4f8b46393a124c24f0492018a75bc4711d6d3b3e2e485730c0511261ed80eb08913b361e88ec29d9700cc1934ec9830a3b0a763c4331b9105ee0bd85d49a231594688448f891e3312762c2351ad53b0e15e82bb00c53ade24584ca9c0f057423684b28e031c046cc45258a862dec2924b31969226bc59889c29b23158c2be44d98b2a165c050431b89b20c6c27b4d518c9e187a679c5150b3d2d5614f817d19e52cce23f84c88ffb055c16443e387460f4a185c3df07c603fa01fc03f08f60c2a3efc4db035a13e2185c30b0542253a057c7df0ff900fe18582a1129e33040578475061600fc1858327035e342a01fc2ff007e348a27dc0b102ee10cc264812508a61002185c30b166633f2233c4670f190c2e1858b5509f6106c0588d2c96ab107c27d4b5188661322599c30b15ff02c46c8430b89ae0c2c27c41f583ea0b4a559c15b1aa1111e232844689f713ec3cc4aaf8aae150a27dc797155e135c27d8cfd1d6e2aca557ccfd15fe0c8c26b8aae95ff02bc3b94ab39c0e0c2a557c4f91866150c2a582ab0f152836412846b1061280e5a88b3283f707ec57f8a0f03f22aca0fdca0303ea07ec5064a03940607dc5574b5196a217d45aa4ec1854e1dc274dc0f31d3539b60308e6c9d7f08bc11a85429d7b135c4c985571d7735942a14eb9845e07c275bc47b19f939e602b8e7896eb135c5ba84f89d2f01745f64cfd99fa342a185c30b186639f626b8eb49cdb016c12b40af8b520a7c70c829f0b52338c0574dfb804637ea057c29f0b5202bc2f744238b36066473e40af82ea108c057829f04a2084c175823905de0a3c16680570f3533f626b8e6c961b053c07f40af9a162c3405781b10026136c19384f6961b11d46858423024a2bcc07f814d1d2d2bce0078cfc93772bcc4dd81d516193ad601a84f69d670bfc00a4e9d85fe38841c5430b89ae150c2a3855b06160e2a5b0c251042d2cbe184838a90c3135c4304285850a034c146442396c2108c597802d0362136c27b4dcb9b96270a741c0ef0252051c05047df854e1f7a6a4c2ab05a92dd66918547032e2872574cae9160e07544d34b618b520a8470c804108462d8427e4b31869626d2597c42309f92c5658a8b2f0bea2cc25b9c0f108b51e9e3d3879096c3082c3cd4b0981860562582c5cd10a2167a2fcc2ab0bf11aae35583f29563006401b45bd8b7a25bc5588aa88fdf0aac3f74ad18512026c2cf4423805e108c6a48423131215fa50ec5470aba07c24c8c433099d214612d8850931300bc37f496d82aa03922dec5bd1311218674e854290a3097400a481b874e0f4a211c4230416010415085a91c321e6e3cd857e90132c244d481d515d51f0e3e18ad103c226023e1c1d703b2) (ReplayFast.packedGroup 6 0x6445046fd8dfa1c2c3e8892d124e1f8e1ac88768fa30d1433047879b0e360410a470b8e161bf433183450b5216ac19289288e1716342ba87590dfa0d143858c1710ed1c2e1d2834506761d240ff87870dfa0d142d485ab064a1c2a3c3c6fd068a16a42d5832512591bf6331858d04a207cc3c3836306ca24ec49c87570aea09843e880d301b2036c37e88ad11be33ec3ac889a8fa31e1c1b289208f93030c62447878f0e22123e3c29510e51e1e1a588790cc60d142c6887d0aea1dbe5cd85408eb3080c2a147578b4e3d4a3a4c013001a27ea385c1df11d11bf64338365117d198e331835d06be2212339c02f0df9198e1a285a90b560c94496836b10ed19862d485ab064910c62e2842d8aae3c3a211c41515722b8c0e889a0882b10540ec81d312dd105655481df12f110466ff819d14d10fd60b784cc85c30b841fa894703ae25121fac1d903c22812170ca111e6a252a0cfce990859062e5e385a70072062c5c0819e83f72a544b2896883bb108c0d9418b8072062c5e08bc70976067a0c8c953032225540ea8a3c8373027407b41919472075c4a8418b832200e41d3847f178e164c2d685c50b8e067c0f28c9f097e12ec68085e302aa055c24681dd0a86151c2a585751e4e0e2c6988013002200340e68d7b01be0a4c05b8101191e06e40c58b3103f61d5c3ac85291d3d062e1708411082a0fd4155818b1c6229243838673081a3b640ea89a285c32d241aa866083bb00e45e3819f0976178c2c981e507a207741708dde87731f4415387f083bb171c2e28b690e16064401c8bc7033e12ec2f182930af214f42a585c70b8a2da464f8b75064a06cc1dc8b31169207744b883611e5d07760d98b6903b9064601c8bc70cc610c40c84663874e2f045158e7913e110c601c8bc7033e10c45e38039033e164c0f28d01091a17142e385950bda169c1ff849b0a82151c2a585750cc62e8c5ba8c851439198e5b486630e170814333c66703bb19840ee81df03a625da333c661154e259a331c5ed07fe10040198b69093630cc5ba83b90cc2198c29987ae8cc714b433043b9882210541dc83f590320fd440a44158f920fd43e344118fc61f841fac5290cc10ee671887050d8a1e1c3c28d450e91079675f81bf8aba15e20cfc3a71cf2127a0c8c5a70bde390c23b8b98831717dc5e2870a80731dfc2bb8557193e183c21c85770aae327c1dc803903160d441ac860f0322176c4ce41918aee155c64f83b90322055c01c818b06b20d444d2857f186225840cf897f0a0a0994735876e832330c42bb855b0aae327c307896100c62f1c4c34039832215dc2ab8c9f077200e41ac835112ad00e60c885770aae327c1dc803906a6256a0c8c5770aae327c30789610ab630c45e38155130e018a0c5c5770ab615fc2ab8c9f0772183c4b0803906a62f1c0c589a91726055c4d9418b8aee155c64f83b900720d4c4b0857f0c1e30c40c5826513060fd44d0418b8aee155c64f83b900720d4c4d0857f0aee155c64f83b90c1e156c61889611ad600e41a98969026601dc441839104860fd44c1822917f60ccc20884150cc606fc0c581910cce079201cc5770ab630c42bf8557193e183c4b08d6b137e2a945968a5f172a2e4c097815502a22cfc5308a8d151600e450d802f1356304c56081d107ea2bd201cc08d00de005c0828a6d007207cc6268c1a951709841328f1315e929b6315862d0c6a19746258bf294bf15fc2bb8557193e183c2ad8961178e015c4d9c2531365261e6328987093d25862bb8557193e0ee45368961169e0d344df496186a60d1c4d843b992c215dc2ad857f0c1e26dc5a38bc7077231644d9c9f1136600d4685832493e310c424f49b3864a2ddc68543b992c22d644db8b470c1e15dc2ab8c310afe05540ab814b02a2297c5458b2907ea2bc41dc81d1006a2afa1fac5a7033e0fd45ec43b980e604bc59d8aa3011a08a413289b3184a184450c86350772041479d49b380ae26ac6098dc6935730fc0244961978e183c4f889b306ba26ac4b0843d092d25864b089878aee156c2bf8431091a31644c385391ed525865e3857f0aee30c42ad8ca319063a844b0498796ea0c924b0c9611c1e14f44c3849f02ae0a5c4d14f6b9a620c92707c45f093e16542cc80570bbe151c1498dde93e315fc2d38b4713e217bc651c3f915120c9459acd0b1603359464e4a8988963c9a4f8c5770ab60dac5a38bc70bda10f44f883f5093e125c0ab8151166a117c544853d052e2c024f8c3251a1600d4407857f13e2342a0cfcd811a16067c0e6800b00260caa0cfc5a70b8e177c0e3819f0016328a601c47902ee3a325e2c68518390fc61eb842107e1289e5b78bc516d527d64fa8a26885f10bc6014dc9885e3722516ca2d1c1d3da61128610947307640f08a389ecf165c2cd851a9ecb0f2c21d837c954f07640f081df154d28860338c26937314144dc49f7820e27da4aec95d144125ae24f847108bd259e4b3896a9ec704140b04f61842a3d7e03d80469d170aac7458d489ebb11b42f34f5b910a24e41a989329eb306547424f5788aa2e3a7aacb5d0c3d3d4e14a89208f5301cc667474d8f5206ac3a64f51841606ca7a7c5ab0f393d360398ed08f13169c3c44f4b8b6a05ea37ec5a90b561bf27a4c5e91a4d3d1e76285769a4f0f2c5d08d2718053d161e7857e9e87)))) (q (q (ReplayFast.packedGroup 6 0x16ac46888e9111e30ac08081091142127601980b685e304ac2d485ab041623a401782f106570bfc19642f18256082c474802f0406238c46880290bd216a42d5858f049623b41c78647006e000400c88a1016e044408088c508be0a5c192832b065a04c44738e8d05fa0bc432a863901da089c22288f7093a23ca178c8eb0d260bc2323c38f0c3a189434686a50dba31b447988f11c120cac47582f198a223d427f8505038e2382095c215049609440f9801d0d8e04ac10588ef06be00dc31086250d420bc46ed88ec85e3082c47782030052092c34986a50dba23cc1d6864705e223d2323c44308aa191c46242f187162e1400982f111d629a40e38391066e1d6628288e08c8f04c42d580371e02187431188a10c9a197401580b7020208dc07688f1011a0334457412b83e6094412582150d8e007401485e90bd616ac3238897111e0d7c0ff8749006e189435286dd11321d641da8ddb112a0e2c2218455111604ac0988f01140222223acc6f71139191e01481f30dfa00743ac864711dd1d6600e85ab006e30ac30f8101021218a45008ceb11551b1e00e88d111b6304c1af888d0c8f30a467542158b1a15d410a86c711a1085637e85750b1a162c12586470a3a146c1d28c5910060dcc2c68759042a06546048cf700623ac210ac5eb03e623c410a888f033a30ac08288c5018631bc457840b11e5200e2c6876e8da317d440146478aea16343238d870a85191e2ba858d0c8e1b1e0ff85428c8f23d40ec88e0865716a42d5800b18d100a62d485a704a609440048dfd00521b1c047809106560a5406a80a904c2191c45788c511a22fcc0378b9d0c461bf478d8047111d191e2d485ab18e200a419586c70152035400482530da2191c0ef892c8da301bc03380471119191e12885a706560a5413086c70122023c01486470da11be60ef88be8c8f077c32346d184a2169c195829504c21b1c06c8091011e00a446686fd11761be4799464786c63ccc30e86410be722fc5f988ce86571b1c014800904a60cac037806711aa30bc448432b8d8e023c014825104a616a46fe88e5003617cc62c8647071a004400485a70b56039446e891b12a60cac48b894706be2552323c38d0152035c0c3891d09460f243f0891a8be7017c363808f0b5237f44728029001e092c2f98157123e00a4125800f0d8e023c2d48dfd11ca024446485f31ade235403788b5010e00444a386230c8e104c082891911220d0c1018a688c8f04e4323865d19b603b22f9c58b0b220a1c0e285f28d8f00a42d48dfd010e16442d3858f04a21b1c09780bf0142051406e829504c21b4445088af11a2006405e806f0deb2e7431186fd006d1b46125800f0d8e16442c780bf0142053c2c582510b4e00a40a280dd052a0a340e384ff04c20544043801b0da215d437e86f50c3a3ccc037870b83be237a37ac12f0c821a5405e88c1116e1bd445e46d18d8e16442c780bf014209442d38029028a037414a826102a204bc36880870bd216ac4a284cb08820d1438580371b0622e240cce850aed1c2e36385910b1e02fc0508029028a05442f585e91d06094c1a2870a8d8f1b4401485a91bfa003c12588190182034c36348198b5237f401486d118b223744a2838d0022002440c88ef114200644a8838d0b52169c2d5832b11d20d7c4aa8ed0903300a43688c5911ba25141c685a70b56006c40c89530dfa00dc4aac6250d4a310c22049538052006c1c68951868a24de623803690331b4462c88dd04a622e44a5892f0826206449b494b876615da4a3c6fd1e652516039806f11b6036c48d48dd8b4e16ac1e383c908811b4636880290b5237f447881df1275220e09f81d1124609c447e46d1883600a4129824b0da2201c03185910b1e02fc0508815828a037a403c5a70b560f1c1e4841e8da3106c2d48dfd0bd214dc25184cf098e35ac1d8838d0da2033c3f888a11156006c3f047f180321f84497840d11711f860398cd08da3106c2d48dfd001e038c06086c7838a23942f9c1d111f514de2d385ab0a6e107421287a28a6f169c4418f4e87870ecc1a1402984a2094c00485a91bfa021c008800f0b56092c43687c704c20304433802910fa15d437e8885078621ac09980bd0c921b442f983cb065a21dc2758537038e074c4374537910a16a42c6858b0b5613fc28d853706e621fc331cdc30d8d17ce00486fd110a16a46fe886d002216ac195887709d61e121e1c575110e22143e385a91bfa21b400480110b16169c2d5824302b618cc440860107860cac43b84eb102a1f8440988070be6108461643c38182162c2c883c71ade05cc14380d50fe100a62d585a918e20f0c1db82510f8e030443382610b5237f44368087001e07cc43b8029110a15dc7628881028202f4321862919d6218c1018871031a001c17981d310f23a1443743c38cc621ac12887c704c2021c46e808f0122219c4348139017a192c35283c28f8f169c3e343c380ee0f0c257887f01b221ca46ec3b704a2094c40c886510d6220436e86a10c6a21cc2d3829504c2030436b8866910710843d5470b8b5237f4441801b0e15220e03985a91bfa00240f98883006e187c31286290d4a251446e8cf9008e22624a2c3930779220e45681df114120662c8858f172a05540a880a08fe316442c787f1028e051405047f1830e1f4621d8f488e17) (q (ReplayFast.packedGroup 6 0x21be02e85171af92066434893f10f627741cf881910dd21ee49f887b1033065440c487b811a21a449f886f072a0e6c4f089df10320c14097805f00ba24fc5f082611b0a276c1b7833a90df0234097805d00a921a649f82270442274c4ea8d651031218e28b83c282a7054c063481983be273a403c21f045a27544f480830752315a1f4c40d017a278c09980db13990c0e13e859f0606026c5b683e890070e3c1c1c2f507051fc60ef89e68fc3128c0b247dd85b62e5a3e4c1e113cd1f1e0ab85ff0a7a25ac25047c1826a087c36147bf844a2fea3a4c749019e275a3dec0d313ad1e1e10e822313aa31744e94785875217fc25d849e8e9324fc07382750e1727440ec89e68dfb0c0c6a946f999ce37ba37ac27513ad1b1e13889d68bf3075c4f345f38d76154a289cd8713a5131e150804102590ef62008d0f1a710cae4f68a2285631f0415387dc850f1f6c15387f884e70aac15987be84170aac3e040af8bf202ba0e8c2b30f790686037815e825711d45b9403d8026068427c832c804b00f4012886b03a2036c067887f10ce10342058879025622020e8c03d10e504ae0a583b118b1009601e8251004a09843e3408985e6353a014c391077900960ad803d04a207cc095802504161f1c43e886700ee04cc01480dd10ca09c467d808910ea218c10188711ed20a5c1c6839310d231640a888808053094401e820b10ce009443e87c703a204ac014858b0b2217ac129824b01b20a1c158832b0f0e071c1398013071a0d0a195c1c110310ac62c585910416094401e87c703a203641438867004a21f4014825310f20e44139812b0bd61e1c012828884e704cc03b85ab04061e240888871020221a40468bf30c2218d4113865b110e05845c984ad1101082e0e8803d04150096095803d0b1a162c12582510aea0094139851b039609d443942738f921f1a012c6fd03a200f401283730f0a2212012c57503a204ac01e858d0b1616442f5824b0a3636043c381c7039606240128273050d009606c886710f221b4432802501121b5c321800705e60bec43b832b10f509ce138887283a309cc0e842898aae15da0e8c15b03a20392139c12b02b600f401485e90b4e094414a827504e221fc06f8875051209cc2678536851316ac101878910e2044414b886884e700f42ba815b10fe17a42c6858b0bd61e1c28d88031d1a14da10ac3b31d0a145c0098342825700f4437803d02560744105c0d310e5074601e815b10fe14dc2f484cf09920f240aa8c58825704ac01e858b0b22169c129825103e6074414a828d10ce218c67d886501b2085443f85771726082a10ac87f1962082e205888083a300f42c5859104a20a243e3412b841600f444281d310d900f601e806f042a09442d38295056209cc13882610e9204ac01486fd1e66187432081d10b5622c436b8bf31146231c0888788807b085412885a7052a0ac4138803d0256074446942b1807a04ac38582150562034c26386f90255131e095821505620364363806f025609442d38215052a098400d86f50dad0ac63a4820302560ac40ef890685631d242d38251042a00f409582950562131c06f85ab00521e24088851311ae0a5c46145138b4e094410a812b052a0ac4263851303be2492289c749007a037c2d580290f12044428982971199144e09a87490b4e094410a803d01be16ac01487890222040414a826102561f84289865b03be18d42f947e1894614da263c0cb04ea1f82158c03d04a2169c10a8295025617a405180df1d6209d462c82b10a6e201c26742b183a223f201ec2510b4e085414a82610e92080c09580290bd2162c2c8825301aa036c067803d094605bc0bb888b05620a3462b838d0792131c1d887f11176220c4918935011201cc7b48904856309c4158488b914a222c781889e91170a5c45382710fc30744451403d842a094406d87490406094c29b89050fc200f47098149119a0a5c49147e1840624142c6824b021a233414b89231dde2fc210ac21502551d2637e812b03e628840ef889a8d8f077c45642b183be074447f421583be2482095c6fd042a01cc158812b04961f8436388931da2189435283bd071a0e4c6b588988d8f0ac436387488fc308540f98073184d085637e82b10e9207fc2c687e1042a225a3f0c1f314411d2615881f3111e019c37e8c268c8f0e4c178c4a90fc10ac610582f10e920ac41a2835f0ce623a2158c74905e2191c105812b04a6092c445810d022e2314450801901160edc2bb83b31d8a00dc67f8c6b1ade23cc30e812f115e239c1c986410d860ac405e488b8e920bc4323820b0406238c09580290b56092c3c488a10032222c005888d07663b147428cff11e6238401b812f0726088c5fb488d8b1a150a445c253008d1d2617883b70c8e082c095825311d60d4c3a488f511160de43c24789805602da3c2c5a90f1214c43c2488b86a6082c19588ed148a040408681171d8a231445088f301160064222813d1aa11d265e482f0865700bc2d485ab06550bc610582030b1a0bc2323c20b0406163403982f191de08562ba85428257092c128812b00de019c4688c13111904ae37e812b042a16a42d5824b04a20bc44778929182607fc01a874906590bc609580290b5607cc17886470d8e23644498c2b0202042450088a88d8f07fc3a485a90b56195601a832c8c8f) (ReplayFast.packedGroup 6 0x1b420ddc09f046a018c0dd8281927e07640ef89d11b02273a0ddc09f0376278449f83af13be0ecc4ee8c510d2618941da89e506d6221c28c89d10a2a00dc49f80551112007400d89db139e30240ca86fd04fa0a02164c22117f50b0e1c88347187509961d889e71032027c62b8dff01062784001c9d704c209d413889c900062762118c87d13aa221c4f0809f046231244ee806f139a272420689e301b6275a118c93f10fa27541188882847b0d646a7421d826e35da0ddc083111902ee04f8895046a191202ac011037627741a889cb00aa0e341ce839713ca14444ef405580aa274416489e50376277416189c9013e10344f180bb110e21f428789e113aa018425d8869046a08bc24c89e913a6141c538852310c502ee0dd89dd0586272420689e300aa274416489e506a2272c043821d026604fc05d89cd13b212f42ff893f0d7627a44ef850705f608f431989e10c621a445ce83e913ad08f625e805900c231dc5c782bb01e6384a10ec05513a209944ec821d04661e1a10ec05513a208f44eb826104ca276416489e5043a027c31c867d037a17e44ea87dd05b60b2c4f442658586272402a89d1043a021c1328610847b0b0c32489c880ab0b244f28055043a08c44ea887d0586272411e89d9027e18e434d88630d86195c030809f0f922734168813f0fc21262431c351139606ec4ee844308aa317c4ef47c980aa087411889d510fa0b0c4e4823d13b204fc31c869b00c20b244f28351139606ec4ee840d13c612f435d8b8f13be110c62f40558586272416489e50a1e0874043800f00aa04fc4ec800f112517fe1da85ff18ed1aee1d68f568bfb0eb4288c4550715143e04f8065110e018c1d389e085930b0c4e481bb05910d4635d850f13d20d444e882c3139204e40dd89dd043a021c04f82350a2217f4031808313c20e444eb84130c22279413082650fba27622fec50f13d20b0c4e481bb13ba0ed42fe46bb93aa0d443e4450f86a2274416189c90a1e1aec4ea887d10f624fc132889113b11aee287822f0466274c14b89d88a1f143c1a889d10f0e0b0c4e4835113a221ec4eb826513b206ec4ee839f0272087460286bb10c6141c04f8dce90f706ec43d89dc90c706ec4ee839f0586272409c821d010e0984308850f8376277416189c9013e0194443806313c20e9c2fe4351801e0d44287887d1bca2752287c351112e003c431850e912f06ec4ee809f073e0e741c889e913ca278411f8645112b001449f4351801e0d4411e88938d8e07121a8c35113cd21ee1cf850f8586272409c864886a3276407481bb13ba0b0c04f887b047e0d441c683910a1e018a1a8c2c3037603a443d823f0a2213fc4e4813913ba087404f86390d26104c4f283b500c6143c1a8833705f6277c14b853d13a521ee26c8f670a36166405041bb90f6274416189c9037609944ec893f1122098404f89d70bf2330c4ea4891846607544ea487b927e06ec130800f181e0012434c2c31392027c658808313b2315c13289d0837706ec1d889e5058627241c68141074a27844438649810e087430841bb927e14ec4e88005001e027c0dd823110d106ee16189c9010e21ec11a8231046608bc4f489d113b2274c4f3850314e206ec3248cec90f70b0c4e4821d010e027c031806500fe2734099861090d3144c4f48517038d218e13081c88f9317e44e847878bf22752161c2c30f0e2754118856e8f0f1f2449f46f589fe3c5a161c2c30adf274429dc9e70a33076449f4511813e0194443806307522782161c6f5058508ae28885190b3d087610c800f043a08ac0e2450f93c2020c434422b8a7627a428789dd043a027c444825d0ade15a42b5822b01360f9c4e484a10bfb104c4f2456f843a086400781c68a77087410c800f038a08b429d89d88a1f0874287887b043a0044116886313d114ee363821c8a1f087410c82c3801e0712140c413139108ae2878cf2843b274410e89d5013e0864140822913b2018c11189d3045627a4008800f11122ee412782c31a3209742ff85fd0ad2279404d83c313920b2620989dc850327443c389e10446274c10e89d50452276411589e9009e0864043809f11120ed44f2856f059a2fc4164826104ba273416782db0a7612b45688281149e27222b7c22b0ade27a23c3c22b13d2027c1d487868bfb17f429d859e8c9718042aac5930a810b2e16585f10aa9144e1ca839f13c231244ee40058f922752001c13f110e000c325861d0c421a3432080bd000a22444f4821513ba0e4431887bf09fe144a325c887006e0dac4f34003827e221c0018001003602f44e7864b0c6a360434984ff0c62277428b89e911230e541168bfa911f0e3c1dd488d846a3002445c06f006d221e039893e813f24fc4f3809f110707644e8487d80e224fa43dc6c713b1027e4f3893f00ba077c0f089cf13ae27545f08d7d04ea272404f89cd1af207fc534486f86e62e6a04fc93f00de04bc02e8889013e27a443481df139e275c0ca8be11b0221bc13b826f04c213fc28789dd0b3e0d6420989e502a2272c6ab8bf31b0a192c5ce89db0d26188c37e803707ce000c318833713c20e5c6ac4869903224fa04fc93f013e20660f089d4813f24fc0378819139605444f283a110d204bc02e888903be273c4eb819517c2104c6c0827704de2774288859f013e1bf44ed8bf71879))) (q (ReplayFast.packedGroup 6 0x122c2c7858b0bf205aa4d5c559091625fc4d2866d0b2a172c7778d4b1e2915ee0c18eb68a4b1374292448f891e34042bd41a5847206944d58f2092ef32fc4bb8eee939715644e4cef1139215da325c5590aee3bc432585411962164c68349c98b9636cc4d9ccb10c0126ae2ca8b2f08a233124d4c3e51e1600524d2c471091616642c984590a7225fa4d1cc7b0b3d26860c48d5493332f2c70382a508fe19b24c3c439178125fe245860092ef138c78849758b9a0d0a4b9c08318ad25c61db884092df37a4024496b88e217ba4b4c4731a51259e0fd810905c1259622180ec92c3104c52841f5854e07d45b54129825235ec092493f927e296a35fc4250d7d185e210861710bb11bc42e495b826e058242ec42116cd205e49f8a58885f11dc2174813902621742998816902714b4294881292af15042a3823b1afd255623d840692a7164c68f495189b6065427c4619854e25d430c88f0928f2e6c79b4945928a041c0828a34928b000c08189fe86071804166427d84fa247c181445188a20eb459747ad953e28540828a808c871eb46f28578862b190c3448314927f24fc209840b166d24fe59c840d168124d65238a5d05a22952492c0b30805247e2cf83e587ce0f9400a491d803e332204ac09514010a4614885c71b19088e01681b6831f063c11181ea865f0dc419744e589ca07bc2a1491b994e0d9c3e4491987ce028248bc14f0371215e243885681d312041ed8c231a5e1064074815b017205623a9c1ab0ea52366092812d08ea2c3210dc21b17f50c6646c87df0631241e204840b14ad1cc61508730920b17b421d8d2684bb097463340eb81d6233a47ec2a7179e36f2478c5b10a56175246ec2ab11b923b6241828691bb0b546088c0691b3236427b48db83ce3cf205bc011001a02da46ccd15035e13f2390c7df1ce11c6e390871b0e5123565d8849c8e370acc38d48d382b62cca467c2a705351c8615582a70e4123360ae8d4891932dc46b848c78422361c33348c382ba3a2a380c7011a3508961148225158d07365b481cd047e3bca460c295033d0a1e1558e1e84e709cc14348bd8132054a349c69308bd02ce05580b3002922560988894838f02040e348bb82623c02332c01d0cc91e160ab8784917316e472448b783063aa22afc55f0ced228e0ea8d748fe30dcc4514513886e1fc21e6c3cd0a25148e1488522916b137455a48b180ce3c6a093c251024d22ae21d8f4285db0a3c17648a988e6344a452c14d17d1209e03e8a448b4b169441344fb88f213ea270c25b09c1228e1d28748913f15042a383b31c15227603c8a4491330dbc64643e988aa0fa244bc03117a522560348f62912707dc798489185423ae231bc02f05fe0ca22fac14f1ab50b6616c85ee81130d2c0444143828617d431b488d878e158419c8e3c9113266459246c78d8e085a443c4391bae01aa441c485100d21f62df897490f709547a246bf8d7e29aa434c2510d8e2d82431c5c51c4e36ec4c9823f17c102160208084909b0dfc62a837c90330f7c72a480782ba28b23f8c0b3063e100a3f0c31707fd1f762198d0e8f93168470a450989a614220e3c3a9038d1ef62d58d3e8e0330446a442db853a0b6a22ec137026a1c0207dc0fb08b9124e2498063092a28ca249c4931989097e04c825e8f0f3d1c2bf4749898a0a2a396caf314011c2e563829715a90b9e17386048e07168460646e184b21b82268c4d10b0229ec2a144a78556329c68d8e1f0de6129c3428d488dfb109453545fb855617ea368cbbd01751b1e0d98c37036d1aee63d85468d3704cc0b0459b8b36097412d8e7085cf0ba41738ec50c051a4e07b80fd02a211621cdc39b07051a462ac8e008ccb0d8c77d8bff1115192611b8665190118f6045863c8c8b0e646af4635853a390a318c09101f1184601587028c13151c2ffc3af1b6917e6246812a8adf39f4685453f955607644b9453b9e6e29a45c2853e8a4710fc28cc5c70bc1145e128857e8a2b15746564513830233ba288c23f0e59143e1d68d68898f121442643e982a23a021a8c7ad0a850b6e12882e68593106c6874281833a2e1428f42758a62215a136c157093d09961c981430d85071e1208d6c838b2eec12b41bb80ea0b2205dc29f05d5027e03b8cd880ab00bc75940059ae62ee407f8475098d000e2b78005127e027c0e289d9043e201c4ea89e100060a02002c0550ade06ec49f8005139e09b405d89dd127e0e4c1ca89e513d2145c13240bb87220e7c1ce89e113d202ec4f24005832a06ec02c893f038e00140dd8059013e020c28989e113d20e4428b89dc80ab015429d89d1038b1b1c49f8be304e9015649f870b038a275402a8281927e302413ac7f1139d071602a893f03b607540e289cf032a27420e2c1bb00b224fc0ea81c513a101564ec853b00aa2742136c9e10106076c4ea41a1897a1aea02ac26104ea272409f81bb00ca24fc3618bfb0cae18d402a82810009015613a89c9027e06ec49f8055013e27841368083139a27545f982d113963ba40d042cb832a1bf2140c003127d09d63de8055013e1d240634231868a2e6a0ddc9e7127e07844ea89e7037613fc14041bb927e015404f8889037607640ef828113a2273c4eb8c571812065413b827517ea0e3413782310dfa276c1b282cb16be2772165c9d913d20ec419c89e50c12) (q (ReplayFast.packedGroup 6 0x5f423c8b5501223ca2237c71308de1e322b5c437080210dc3f080b28acf30ac4d344b5890a12d2077c0ef017e3aba26dc29d09b6049a158c4210dd9082e10582b08ac327e44f589f714cd14d62da8e46898f121c263451d8a6217442b044f59a1a1e420bcc05900ae016c0bc82cd0da1050e1d0814289bf122c48b860487eb01f410943cd828a2d42190cc19064d02060408e1684fb289c3fc426f89be1472074c9cb01d104b601680310259070e15f85671b6503ce06080a901e5059e1f2845881d3070c074816704de09f418c8e3900220f0c7b241c381d2059c137827d07960c6471c859b111a070c06283cb079a10ec0ab89ff06f909f6074816704de0f2c5d0827d1d2e0c8c26b843b06410c8e1e5828884fb03a40b3826f079621ec13e805f07e909f6618806302e2342c5ba8bdb071611c4191426f82ce03a427a8477063609bc13e87df16da02cc7634323891a132a137c009064615ac137427d81d213d429a827c8ad70c6c2d484f70b32164c4ef4535863617346cb899309aa340a27ac27d01d2365c26a853505fa155c5d4435187a20f2466b4321909a0df402d856a8303361c1a8416789ea06040748167063a399a0b3c7f309ea1adc074818119820c8418784d70cee0c644308d65186a07b40b381730afa156c04246779cb21dac33b85d70dd219e461985430a961d045b387a48e8319dc78389d90e8119de400852b0ced2006295882e89eb060407484f509230c7421b849089eb1adc27a876b884210943a044f58ed603a43f984f50d6e39642eb86f10d820c3c39588010e821e944ec84850a9612c42a183b71aca15f2400ced50bad1fce68580e88ed7330407447418a5620fa39ac3c70e0314542bb42b7851e0adc06182828ddb109442146b781d206046cb859b0b9a16a426a83210d6e1f7c48f853a8d6f03a40c089931b2e0c846198a688d27108439a453589ee32a427c44fd9cf22f5226dcc450425124618d84f70b32136c4924181830209f629a852b100109be27e84f9064634520e3c48110b5070676b8517038e0b6a0c0c5d101d200fc6cb8993006a13542e6826f0636398c0e0818084df00d426a85cd0b52203c1938d2508820bf46dd880b0dda09f413780e28583172c16084908cef11ac4114571886e34b42b88d3683270c5c0c9456d87ca11822b5cf17113d15862958f1887eb0f2c0c184e907ea33bc1da89f08a37002402444198a621062274c1831d1910163198c3e81d303a42988404896b215c42544198a56217a202c52b10650f762988535102103a607485cd07b90fd65de857e87e3331c79443dd94d2155c2168ed716f50f562f6869284ff015c5d94275853a21a2138cdc9080a11cc24b422b8b560f7c2cf40e98aae15dc2e68db713c603a421b85cd06de34dc29d41c398b215fa0c0c5ab16da2c12074c9e3140a070c074822b0abe055c0b9818100b62e52115c55713c603a4115805b00be0f1c5ca422b8aee19dc4f180e907960f5450281c30302052c0aa897308fe173426e851b06e6279c1154181893e1284031843b03020f120b9c3c7079e018a074c0e913c636840b983cd0aae0fd42be4173940a03a413f82710386278c6d085cd1d4613742ab851b06e60392078ced30e0903a66d089e301d20f3450281c1038615842d985cd07ba13742b58a690aae146c0f8857d0662090c62c80f10e5609d40b9856c84eb1cac2eb86f30d0a17445d583d712321adc2428c1d0fe505ce2d985d70dd219e44fd827502e62d9c682815d09d21d02078c0c301e10f762e6853a82e730b44fd408582e6018c62c808481d3278c1e583c7140a070c1e78063018609842b083b701d203c43958da10b66175c37886c107ba27ec13a84b502ba1c621eec9e30b6615841e585d70de21b041e38a0503860f3c03180c304c217341db80e901e21cac26e85571e6e146c4b9837306de280c58a826f0b3e115c0ac815b096a329c27487010fe503c60788eae81d3368409785b30bae1ba437386f10d721acc36083dd04ea03a441543dd8b6617442eb86e70d661ba433c881d07e21e9c1ee43f18f4e1daa1eecbab07e20f5c5b383dd082e106405e8b9f011115861ea83cb079b0f342b08576940b173421643f5854a16cc1ea85d70de61a1412183f51c821e2a2b6c53110910fd616989fa87ab17445d585311b850f361e5843b079a15dc1fa856c84570cc411583d50d6d28066d4837893ff085479f49fb8a621fe24f8c4b70aed27b617e8e6093d3127c0a8845e93cf09bc0724223841e088c10949738aee15e44b989e5804a3a5a4f1c5310a6a1ffa4f0cead0801277e44b840493bb055c03149198b6634142748f068ae711ec2ce8851063e345a1e2c471099e132424683c48ae30c5c059448989120e1c22c40f381e62462173c5730ae2018a15cc2b905cd276e15b806293b31214212876a93af38c471f8e8e93ab10cc23b84c88907120c5164977833a395a2b6c56d00c515ae2b58db9075633d20d2c559034a341a4aac5ab1db9204629588108fbb15642bb41a5834a25da173c5cb051e0b9a27dc059170d1246248860488a703fc794412988f613ec3ee80b1086605dc4aa84cf099200bc229812893a716cc38149d18472341a4e7c5591dad15ee3368ecd0af505ae14f847502d617ba4e6c5590cda18042ca85930b96116c6a58eee82d7) (ReplayFast.packedGroup 6 0x5c6603879902e206ca0d5c767030a06a40d588b70f2906ae2938e3709a620b40d5878d0dd21bbc36286cf09e20c443bf83cb1a12152c284448f830a06a45bc87948867156471c4407835606ca0c2cd0b030a1e4a16ac6bd0fa5073e18f8406830b10cc0938185039e1dcc38987990f2215640ae8db3054a0b5434186eb0abe38dc3ca44338b4a06160c28433091e073c07487990b96137c23489d2891f123c0e74433830a073c0748c070de61a143738b7108ee049c3b984330a35061642e8185039e049c38980e90ee61e643c687910b9610a40ae86b71a0d21760c285a5839e03a40938c070de61a143898773119a1e420c2c46f039e061424785a50f19123e2a4874b0f320b062e582c1091d06160e780e9180e1b9c5b886e90cf2049c389877310ba252446e894302b61e340c2847f1c9610ac3bf4949980e1b9c5b888dd1286056c3c6847f1c9639fa42ec1cf01d2301c374867908e2252442e878c9293073c0748c070de61a1409387730dce2dc428d878d087639fa26fc5ab07be269426f448f8ab2070c2478600839f14c40e787670b6a1754374867b024e03ac4d586e2923b110c5c241cf8f32049c2e88295123a14c42d78c070dce1bcc33786850ece0abc74782c51db2073c55b491d824e1dca48bc1e71d55234e3ca855f0f311f5e35e87908dc71dcc3b387910e2616d40ae85d51e961bc437982af0d821a143cc86df884a26622c0c5a10dbe160437140eb8ee61d9c38980eb0f1d08e602e82390ff9159618888d28a1314a428444db92a61772164c2c9083d050e1168142857b094426d4127824e09363258ef10ab2094412682550aee2fe415e86030cda162c24a87d682e33b5c2b28171187e3b0c1e885168bf3245c76b855707b9122623c84890bf1106620c87f98aae3b5a093c1270f3106ae2d587f8824f247429881ab09de049c0f38c070dd219ec5578766922f09445d044ef851e07020d5c1ab0f31077e2778702835706ac0ef891d0e9625244aa80e9180e245c3744949835616ac23b8bbb03be24740d5874b01d2301c37486c518c2393c18784690e9f10cc69b41ab83be24743a581ab01d2301c37484f51c9d06ae3a580e9180e1ba4362854903561d3c6a283230f29202e5cd880a923b342c3c941df9a16077c2988792916f0c8c40741df8f32342c0ef88b70f2616ac2d08c070dd220b43c88f5d1dba1c4a48bce511c9d22de3cc8d0b03be13d448e879283bf077c3cc474f8d8a249427941df8e9e22dc3a58c070dd21b1468581df105a318418785af086634dc48b474f9a16301c37486c50e9e1d2c3c98c61124a11e427449259cfe1e323e4c42b1a551d3e492874f105a11bc3e44925980e1ba43c9846f1c9d22de05888b6923b20b43e440bb82ea02ea32fc65f0db920b62a4874a8f831f0441648d388562c720b3ceb302cd19de26b85470bfe3bca28dc94311a63522229c51b08a50fc60be8479053e0fc2229c17d08f219dc22949198152037a1f7c42b07dd06163c683d90f1d05c60b88184922f11a438148d982a2018a419c0e701c6051c063453f88560f620efc7cb180e1ba433d8ad3155e079c534883283a714fc0ef81d313010a062ab8a6905023cda45ec1d9159d18260f786088c0f0ea41d38606908f384c06f42bb85763b3a135c5b504b209aa41ec83d108d227e4a881c89127156465f85410b26213a446ccb90f0d222606380de8e77036c40e47378e76107439b485b857a03da427c9d1111105be21d884f02dd0f162c9859510b60f12444c5591112341a414c1ef10511f5e32581a50fae164c7774545961a03fc0a8860689c7150c2a284e30715222665a860090d3283c4a481d514111ff628a8542878b38cc3fe845a82df018c0b783c490b7090411c854289df160427747d78ab23bc42bb8eb900262dfa0d2c559034a18020e8c7d7055607422fcc5f900c5215e6b38a370aed028607a80a0909f10ec2f68f40909725b46fb484385660aac3dc483f87ca116a3fac5030a022b9a186c5950b260c323ebc7f5054e1f5a3adc8210a921d6a414cf61041d1eee414883f108d0ee61dc82ab0f7520fe188883490530c4441244ef8b4613ba409cc21109d1f86734845a8f830c4440f436790261f841b6836106ce26b21aacb3116920d543e04823951e2c0c14b8b42903b259c0c848138fc2204c1b1835b137d204e4d88369169d204646c82ea8fc31f84408835d06be270a408c9bd06ca2d8a407c5571e6e25dc534480b8aae1492400c1e103b22c3c6078af68383070417747f38fe625e23fcc477174514163fc85030a0a2caa3fccad90a022b923e3c7c712fa14044c247f395b20d4c56e47e196a62d341b589ae830b061468847c78a0626e2001c019002e000a0b2c06f02c91f065a48bd68f3b22243ce89fd13391b2e36586a68f3b2c641a3899688cb20a4232882e8dbf175437586de810b05cc0424781884e10843c0476b884210943ce44df89be167a3a3c1ab0e8d0ef603383bc87bb0f74409474180da247230cc5b10c311bb6033889280170654005416380ee058a26fc59709bd09ee13d88bc8c1318242a146df8b461b7a002c14f00091b461da87c6877b008c77e409f80ea1f0201ec137013d002e005803c86170c2c1de4163826e058a234c71308d21e3a349c4250d251ade1528da289bf167426f8f148cef))))) (q (q (q (ReplayFast.packedGroup 6 0x3304685803509ae16a40bc8213123e065c1678d4d1982342c17684d714d23bcc3fe855d0aea04bc0a38de703f6057c184840909c5057e0e689f503220b8418484e300d2007c1ce815f1dc2195c04f898e82f3084c2d4859f013605e2109c19904bd038e03e8cc106ea025c5e08d0b053e0e8c6da83cf05da135c68f80350b52038c1f2891f0562116c2b38d0b0bda3bcc2ba821303b9159e29e851d9aca15e2071ccc11a16147426b85a90336065c22b87fd02b2038c0b682948a3b00d417f84d70b5238bc00a8897093a065c22b8eaf0ff90c2e6858195032e13442ba8ef285db00d46748c45035a05a20e6c9a716860784583409780fa0f3c26b8d1f19820dd41b78d0b006a0e8c6da829f0502165404b81cd001e065c0d68ef30ffa01242ae8575025612741768145029a037a176c5950256116c2f682770612138c2048413104625640f08a5284ef31ac17582ec839b0dbc6f08375074636d478481cd03ca05cc05f827685db1eac268427782b213642e780d50bc5073607a81e502e5025e6048195145e073203eccc11a160e8c6da829f09ae16a47b5874f05160f7c77682b100fa06547848091012e2f8413b80dc80fb342c14f83a3198236d426b8f6b05da16a41ef8eed0562171c140803f07a6020c03e8473051639e428e894f0b8e3bb40cf827903f604dc239819f051e0b840fd8261061634e4151873b032207cc398801f19f603a449a8a848a4b07ec40e819105c2007c64d8cf88a3b0e8c14f83d30106138a176ccc105fe0e8c2d484d71a1636d47b583df053e3bb4158833b1bc20f4c04182810b9e0bb4271c7c3138a2bec0ea8b1285db10e47768d4d05da0c2618484e3136e075c4be44e383c22d2a184cb0b131a076456642ed8812104c528895903aa294a158c59f03360274784429f89ae0a7c1408ce503ca340214fc3a3198236d422a8d0b006a2a2418784d708a211fc14085a900ba052c0aa848d1cf20dd468f83090af2152c2ab894f1af60ac46f382ed053e134473983b9083a0742268c80909a207840ec8aca89a3262c0eb897a853f134414f8ae908d70ee40e8846b01e23b043be44d190d20d143958e73054607cc2688a17077207440fd80f102ba1df2268c71b0acd0bb62e7819b1e1238bc06f42b1929e347c02e85a90b36167c2d685c709a20bb46be82a3024a028c1588dcb15d203a450687b70bee1aac3f744d18b52166c2cf85c71a3e06b461f864309a20ac629f80e9129a0ac2268cdcb15d203a43db849585561dea184ccc11a1600d426b85a90aea17bc2a181b1840a38ac0d842818cda15641d68cc10aee15e46da84951e5509c603b83c083270e5c5fd40b58e8e1dda056c3df016a064c00a816906e202b4138422b850217342ab8f370b5608ac184838919c61492115c5cd09ba13442b9822b082d134667185cd0a390a064078819050112ce4cd899f088a257a20bc53b0b9a0a021aac36719c20d520dfc19703e235940df43d78ab2192c77887dd01060e8c1eb84171dde164c4d98d06882f08bc62d8495139a11d46b1818487af192c3ee83a31de215645bf84e300263ae219ac587122e134218ac3d70b6e11ac242841d117203c435487050e0e1c2433c86b50d82350c20b84b3004e1b5c19a831490bb14a4269850a909f13742a181ff0365204e1c786e490230d1c014480b803a00dc7a6806f153112d625a88128fc3241c49f4211833a37fc10847d79bae100a3e4ce7901ee339423047ab903a1c6a3a7c05919751b8e23a87e08d7703a416346b79a32307c10946b1928a29bc4a289f3145102a605481868cd302dc61c42b790f6342c26b818103ca0adc304c1730e0117e618e84f48abf0fec0724181832a0602217c3cb0abe10ba2d2c5cd14d22dec21640b5816a0c7c79c452589ba255c5c285248b330c443c6455f8f0e1ac2078c0f1117114fe3d5841d0f4506962e581a48893121c224451d90163cda28dc1ef02d111be73388191caa0c7c2cc860916d90d461e8823906a1064e0c98f0c8833203c1ee424d8b2a16642374179852a20ca0b4c4751d3626a2020c0410ba2139c0b485f909bd05a602080eb09ce137c1268ce31dae05e42a585570a2a05a461f82a50a3a1e2c20c4453802638921f8c3f108a603fa020c4e7008205f64e7848e8083139c07584df04a2049c05d82a5008205e43cd817d04eb152c163879882fb37f414f82511a1213941e381b70446010c0188d9b102101066fe829f04a211e40be8de9025a163c2c68cf704ea388400984e503de01042ae86bb09120e2a26fc4e7091f06cc093446f909e3bba203ca0b0a0e2862202cb3b0a0e2baa14ccee5033a22d20d5c1e71dc903ae27380ea82e30c4429f40eb8ece05c43b980eb0356149c46981e3855e1f5a0d5c0eb02e21b8a075c0eb0a4e14bc3ca83230efd03ae0b887730ece16d42ea86e90cf603ac6e28a6881d71dcc3b385b50baa1bcc34286e716e21bbc33486e90d8a06140d4879509a613c407583cb13ae1e640f18243144903ae18786e90cf61dfc188878d0e9e03aa0b8c53102e239443b385b50baa1ba4727874b0ff205c472881850ece16d42ea86e91c9e1d2c14e867b04a206ac3cc8a251716084c0f381ed04b20a6415284050cd906ae3ca8ad30ecd05c6298848f035606140b886e90646101c3bf846f0f921e32247c1ab091d) (ReplayFast.packedGroup 6 0x2b6c1c780590202127418b877e80b304d41098add046e071432d8ac9059e01ec503402180b601646b58ac900ae33fc5038979053e22c430f8629039a0164510802103e607dc5548ac7033207c21aec44306b90d6e0e685970b3a016447d81f303ee0d6a1aecdef15b50d6e6bf8ac6865f25e414f88b105d9071604f81c4862b09a451d430b820a110c12bc63114e9073612b8a07039a2b644bc821315ba0e4414f8065188e22c2151ca0712f2005c1098add07220a7c03282cf0c561a6435083bb09462e9c221806500ae374401d8c5f0545095e4bc807b04ad07360e682ed940e01ec0cf41cd853e084c56e806512f20bb437b8ae5039a3c5c184cddb15b507361098add039a0a7c03288fb0a1a114456d838f0776128c2b4827e85db0b3c35041cd84262b7457081cd095a2a5c0eec07f03b90b5e0648a4c859f0a7c31088b0856f204c34f869710050736570821315ba0e4c14f82b70d4218840e68ac900f60b2e1148a06856f0a7c1098add00ca0eea158c03d0d390a7e1098add00b60d1414f8adf06b60d3c56b8c1515b10a8e51d826915b50a7e1098add00b60a7c571835d194a2b5a14fc2130fe50a0e1ac8ae285030d94571427986da2b8a134c101020a29d40488ddc84cb28840fb853d158d097e09b813515c21e1456a425d8826033452642579aea2b22114c8b112f1084e04181dd959207364518978838b1a7463641bf915a17ba021c2a1042e083c021851a835b06fc534419b80de2fba0c8c7e1102d05fe17a86451d0e00ea0bcc3a713b905ce221849682bf06cc47a81598f621d4207ac5bb04d23a9c5e840e389aa17147318be100c208fc19d8e26812b025416d40db856621f2050c4090826298a04bc43918fd025614a817f187d000e03e8e2d00060e2c02d805f0e01000e03e857f1d7a0254001844f00fa16a404b80a10a2e3b9c66a82e30e5a33c406e40a1812e0254001845700720a046f582431c5a01f42d480a11d36359406181dd1cda135c6608cfd0a86167c2a580db0b9e10fc42640db8b52167c2d6834509ce09842e38f1706fa106c06d8825107620dc18a883081b703a42ea86e90cf20c3c2fc8b670eea1e941558614818706bc0d6801481430254001844f0b52028410485ee814302540018e9715e603da04bc0950006113c22b828100fa16a404b85770a7213dc68f80a11dce33541718cf10abe0372050c209054601ac01f40978006113c4a7409580fa13e429c85768007135c27c84d709ee00e403e82810b52000c2f68577012e0ebc776845b1a6216542ce83e705120b2c78b80951ba61fec069837c812b15dc2a58c31041217b418780a1012a2ef41be841b08d502562ca8caf061e015c74b81c519aa0b8c04a85df06560314061871f05661cf2061c72b01861cca062c6930e6d030e15980f10e3902862ce85950596028474b8cd5018902865de8bcd052a0312001c07d050216a405083af0bde025c721844d051234c40018bbd018639cc0b685cf02b2084c2cf40c5932a2b540ec8b1681870a2415b400380fa02841d782891b02390c69885a90bde113451f80390e56025c27b8caf0502000c0f9872118b202fc0ac80c3018a1c6c12e80d7109903161a28c5506fa036c4ca8c2b1425030e0ac80c318aa0df406d80d71481030e0ac830f18aa056c1be841b087e036c14181d10772185c5b382d70ef5000e03e80a11c5a0ebc1448d811c8634c42d485ef089a28fc01c872b012e08d42a58caf09ee090c140825717863a5c0328af3006a0c3c2d48015093a066c0628003018e25d42e3837d0836030a001c9ef0d6225042b0800304520d1401b861d04ca213406987ac818b12741a2830f1486037406f85db08360cbc06189ef0d6225042b0895d000608a41c88be68187030c06282ab0e650316391872901e21c92061c0c30e4e1ca435e872481870b4c33f872f11921cca050c07d0aed025e228844b1a1601f414085a90aee253c29c82090a7a29a46c0809702aa028466a828303ba167c2e78e73031502862258d0b00fa30c44a7820917da025e1d680390502127a01cc07d0aee14e414083af09ee36d401c8d310b5224144b540398aee0ebc618857f007201fc3c38e171dd900e62bf84f9085e15dc2d4896b041211c41d784cb091a00e45de803f054501f61d184d719820a7c6da807d079611c41e88f6b03ca3bb41e68bf880fb330468583a31b6a0a7c26b807d012e030c2e680e31e120284047809103ca05cc0ac80d50c860a0a050c59509ae166c05081731d7e03d2050c0c5014103d61e780f509b2031428a857881eb0f3c26b8cc11a1600d407a81730a2a1ff46ca8c3281c7025c1d18cc11b6a01f4685829f079e030c2ca84d71a3e0dd40078195032e3bcc3fe857502561274071881505020a7c03e8cc11a160e8c6da83cf05da025c26b80c30b9a171c2ca81970ffa04ac0ca8ef30aea347c007849d02be0dd40c882e109c6041c0bc882314f2075c53b417999820dbc204830882bf342c66081971de615d40ca837506de0c2c18484e30812208c0748743056e1252071c279033d030e6608d0b006a16a426b859b079e167c48f8195032e374c06187fc812f0e8c26b8d0b198236d417f8035012e038c03e837517820f3c68f836f068a0a7c2d4815f1956023c065805d002a1c8444b849d032a11340e2819e82bf)) (q (ReplayFast.packedGroup 6 0xa41a281010222281c00080e4822301dc458861f0c523582000c10112f20714570800715be2b740148345022229d409882370cb61964310864f111600040768443174a0df20e2c00715be2b7401481c5020225e40ee8229152d07760ee82d684530d1432f8efa83bb001c0e6c40b15bd07160038adf038a077454b41c595ba001c56f84a900520d140b2c97902431b7409b80770d421a8c15886210cba22c47998165140e09145548bfd159102367a686250d4a1b92029c9790c423d32022c30f000e0dfc014403d800a32ca003cadd00520d1420d80d7019a2a5c4bc8a4d02422b641b88ad715c63d3430e8687008a2b8401e8a75000e067a022cf4d0c4a1a9425683930dc900f61d883e902a21be456d40079e9a187c344861d0c82007456c813300ee001447d88f9011a2fcc2e08045007a1b0c5708395071e2b9456d8b9305ca0c1456a826300a6001c0c48015006237b4554405385ee0be42c440459e9a18743208bf30c4a1a9400e80050432014c0228ad504e212b457083b113b9011600282ad044a3c940808105140e080c022412181ae2a5c0668a4d026625e456e807700520d141c8841315c2071453a81230c562fec0e68ac90242332c50341cd800a06ec10f8ae517262b52091c9790c42048a0e2c97900520d141f4815115b6071431088b1140e067c211811117f9071600286a10326086403183b50389058e6598a06824722c4503819f024332bc2114029845200a407cc0d7152d00a609080050452024c05b80cd149a00a464881cd15b100a64bc80f915ae2b740b18ad715ba3d3431286a500de00a456c8b9b061104864bc825701f22b5c080812315ba04846698a068247095c4bc806f04f604860908123190509ee07c8ad712f200740808005140e00ec3158621116232346c7425b8c4230f457142578452024c220422995be024c20f80f915ae2e24114821b15ba125c22189791e9a18743438def15b60eb463a896d093d08a65708adf03ba102463f8ad90682178402f85c71bed0776064840b149903e607c8ad903ba2b7c114840915c108a60ee809315be107c07c8ad9081a293406485191095086e5c483a719ca31d44b641dd81260334526844101f22b64209818b15c1073640d8eda83730d5c4bc40f9812600cc643409381f22b7c0dc81cd15b20774526809305fa068e2058c9715c1024e4bc809315ba03e456f81b9039a2b6456b8d370346084e7a686250d4a204c0cc41dd81f22b7c0498add03ba0da44bc41dd81f22b7c0498add0372073456c821315c212a40588b9b03b9084e64c8d371749077656d8ae1115220347148f04839b03e456f809315ba0d3c0dc840d149a032454b84af0f0506e607c809306fa03e4049837f01620d1407c809315ba00141fb83fd062e2914503897900da22c431286a503720f0c0e2c6f715c906e64bc80170ad62b7c00288fb067213840dc864715c106e6425814b18ea018c15d8186834712bc2548a97175a2b820cccb9b15b5058e1af897881f310dc1fd8ad701262b741f580f915b22e6c4bc8adb06be00747a682f51ea903e61fd8ad701262b741f5834705e625e400e8f551e99024e0028093191a206c56c8ae104ba2b8456c840915bd024e0498ad701f22b6c17a83eb000a0d140588cb3140e008c189868b0c4a08a207cc00507460f4c76f800507460f4c049841b1a6e2e1420d837a812700141fd889915be2b64002840d0812293457081551956339428a89c880f715d456440799e3e2b62032cd6f0af901660688a4c80430e541c98ae51d8a2b82002c2ed000a2b840ee8a97026e084c56e84ad07260a7c03283bb0d4619740b080591476077454b802100ae0404082825680b3084c56e800515c2077454b84ad07260a7c032801f021218bc01d40218042016453a8079140e04140838a97147601fc03d80310b7901ee0e6802100b229d403c8a07020e28ec04980051dda31ca03cc005039a01647768a750042040403c8a97020628ec049878880b3008408081cd00ae06e2010c059140e008454b807f159225e414f835b185500860028ae1026e084c56e84ad00ca00840b0405984262b740028ae10726073403d807915922a5c02c827b15aa0b440b1809f0cad01661098add000a2b8403c8a97095a0194526869b0043196c310832e800b073414f821315ba01940108a970346001456b89791016007430e861f0c461934314865d01f229d40cc8dfb1dc2058450384a300f62e9c564844305a203b456a808d00b106660cc82ec81f3001456b829f042600844bc880b0c3a1a1c0e281cd15ba015c04e80f91c220d720ccc00515ae0a7c109802112f2202c30e8687038a2a5c0e68add00ae04140cc8a7515b6027407c84431bdd0716080800515ae084c56e897919a60bb2002c00512f1068e09a813315aa016613d8a4c800b008402c800501c906660848314813322ec53a4005839a008454b8e0915b20a8c03d8ac900b22934099821315ba0e44032832f0c42086c56381a30b3a015c04c8ad503762b94368809d1b4a001204cc021152e382456c82a300f62b241098add0722027c30e832e80b3008454b81cd053e084c56e806504f62b5402c8a3b01ce0064704803715b218741c882a300f6027c5644059839a015c04c80c704b609ec56a8021152e0a7c1098add006603346d7885115be) (q (ReplayFast.packedGroup 6 0xd5c45d403d8886126a01dc15b0002106c070402b80ea318a011c02305fa128c56e8001147625e400c807300560cec1c68ae306d6333a015cadd12f201cc0008a3b0032128c002834506e200dc31186250cba1a9401583c1071a0e5462a80630ac62b92015cadf094600a457084cd0816051c5264029800228ec0aa814b02a2293454b8a7502061a6a011c02315ae128c56e8979056e2b6c21d8b9a80472b5c56e84a312f20dfc109401781ce00060008023002e00ac526808f00522b7401d897900a200f201dc4770192133a014c03b15b20e9405c833b00762b640148017004600041838d3d016d02e61e580008057005c56f80230002128c00280b9012229d406b802b15ba0114311865d08162b8425f8cb3152e2254503402b92f202e401d8ad900522b5c47d802b072a0b9457240d780522b5c00b8adf06c625e205cc0b901ae005c07240d78046000400280d715c212fc56e897900a2058a06bc017039900f63c48a06803b0074445403b802e2b7c0148ad70692008c0028cb3140e00ec56d803d149a25e41de88b10c3a102434380c915c2317c54b8155061500f600b840d15bd00ee00280231966281c00b8adf007a005c56f802915ae008c4bc840915c23be401d408d829e2b52014c01715be008c00084a300522b640468add104e281c06b89791162188c204840d0cba2b8452684bf02aa2a5c44a8d3914e9035e0148ad9002e06e456f408d80522b6400b8adf004600141a7808d0d42188465982ca811b00a456c801715be0d3c1c889790002128c03983ba805325e40148f1f15b900a606b8a070052014600b8adf06d222c431286a50c46197403380230002128c1dd8393072a0e3c5708ae515b638441328a75159222540108a968053008c0028163011e29340488a7502720bf400b8adf000a23ec028834506de25e45718add00ce22c4014861d020a2a5c2058ae102960ec4172806315ca086465b4051811e293400b81a315bd005e0468051002e310456b4017800225e406b8a07002e019c07c8add098a12ec54b8ae102222b6c1cc82f5022629d408d825b0d31046e0488adb00460e1408bc44301f9044e082817e822302340288b9a81f30144046897900560e3c0cc40d7800a008c659408d92f22b640468add0fe60e440158ad700e6008c00084a3000a29145038ccd1161023600084bb15c2097456c405188760002015c00109460232011c8fb0002008c5038005005625ba011c0010202008c56b897901ae2a5c0288add01f20442028c11714ea044c06b8a9712f2008c56b800108f2046c56f83fb06ea014208dc0670202128c0028f1f15b20d5c458861f0c4618a432e81611df604d45708ad5074e17d46588119958e1bb4564411781ae2a5c4bc802315ae000425188950cb61884458834501f2045c13c8ade822f00041fd84bb1d962b8406682fd149a042e2098ad881f311e42678d9f1c121fca06bc10100020b5c03e84bf098a0734570407d92f22b745718029802e0dac0144051929e0c92011c02300ce25e2011c00100462b7c0288a4d0202128c4bc8cd315ba131454b869b04b6196a028c07d0047035c526802312f200ee53a800109460d8c45886230cba22540648a968047040401d8ad90692008c01489788077042c54b802302020004251803b0c4e18b4343865d02c2014409b8ae11b5a0e0c56d40d78002008c08084a3007618b432e869b012705dc54b403187962e6a014c8b100ce324a000c03100022a5c08d8119000f23ec2f74001800e2b5c01480310002281c034802302020d1465e897880f71dac29f40018062035c0004031800a32cc4bc8a0700520d14458861d15c61a340008031000e2b5c0cf8423198215d4572884f01123c5c56c403180f600c403ec0cd15bd00c60188a07012601ec03e80010062281c06bcc8911f6322a03ec08f0f1100c6571807b000e106c014837b12f22b5c56d82f500020d141de88b100ce18745108d8b0d0e07cc27384eb155200c406481b5152e2b1c08281f7073629d45648ae5029a08d4624407b949a2b6c03d807d15bd01ee000802906e62b641cb897915c6001c56b834508262b8403d810101f202a600e8ad900de04cc7928c3d16be187428286c30f0a0aa456a407b800200a41b98ad9072e2b8c1a280450c3a1a3478e85050f0a2b5406b8a97013e01ea03eca4d000e000401480930836102c57083a700fa03943198cb918ea0aec334407d92f2106c0038ad702020ef4503811701c901164bc88b1033e108c5fe8a06800f0004014837506de2b7c56c8007007b10345264007800200cc0498005011e001c17f83a318f60cb403e823919ad001e002802900020dbc56c837515be001c0a6840915c20e9c031849f03863532003c093005200040648a9706de2b641ba8adf14ea001c4138a07020a10240628ae10a46212a003c00500520004064836f15b20dd456f840915c20e9c0aa80631096126424f82bf08ea1fec22f4001800e00041be802880032b740228ad70002001c56f84af152e0714570814b0066001401e40018002032452681c515c200040a5804515ae00cc0038adf000a103456c803d85fa0ec46508c750b92018c17382bb015209ba000cadd152e01dc0e28ae1000e00a41a28979000200f450388b10222039431281550d4a09a44478ada800325e456e8a97000e) (ReplayFast.packedGroup 6 0x39da010cadd00ee000451d88110206022c01386a10c7e029200fc15b000e2b6c0028e0915ae007c56e807700420d144bc8f4d004718943528dda8043001400f8023193e314c010402993d2125a010c3b106760c1c00680050002007c704844112d23ce424c804702a2281c195807c803f0ec425d8c4e800f008454b800715ae007c56e807700520eac1d68ad915c200b41a38137095a05840808164805300c400f8add00422a5c0008a3b005600a456c8b851b5a110c53a803b917625e2014c979003e2b74015803100422a5c0008a3b0052128c1f486db14e900a600f8add000e2b5c7a686230cba0e440188021152e01dc0008a3b000a00a40318219007629d422a85fd094200446888544807704c4081819a8063008454b801f15ba01dc0038ad715c204dc256802d02c204044bc835f024100b60038ad700a6196a015c00715ae0d141a38b9b15b1007e0108a97003e21bc0154021800e2b5c00f8005005a281c01087f115b225e4571803100ba086428a8ae50a0a02241cf8b5f009a25e434780e517f500c600f802107461fc456c80050a1e31ac5708413149900860038ad7000a2b744bc80731e9a18740188ad907560084031850f1c2e05245708a7515aa0e4c37d822d044a14f45724021803e2b740188ad907563c5c0688a4d000e2b5c4bc8f4d0c42017456e897900e6001401d8ad5027e36440108c5b0f7e2b1a01dc24100c900c600f80590722007c0038ad712f23d343108073000a104c57084bd07d2143c53a821902722fea016c007005a0d145cd8d8e805b00040038a3b005a29d40838979185607cc047402d803e034452681a115c200b4085886f003d00b600f80d1149a06845708141000a2b7403e806d0202104c1c98ad907562e6c70b834504322fdc0224007803e000451d8007140e035c56c802d00fa04240838a9714ea0344526841303422b82016c01f01ae0e8c1ba80c8800f0bfc00f802f005a001c21b832c800f00bc002804719d21f7c02a80311b6a11d400340318062007c016834506ea2b7406b8ad902461b541c88ae3005e001402383ad075e2b8474d8ae50a0a147c2638550800f0014674802f000e011a018c02f000a011c67488fb1bd100b60178005008e33a417f8ce3064d007e0168ae1003e281c1c080ed006100b61d680011476014453a808b003e281c56f800500e22b5c016804b009204040068979190218f41c5863b009a110c64a402d800228ec0388ad7004e0eb40288a75003e281c56f800503e600ec006802d071625e4554844306c622ec54b850f043207b4563818d03d619ac31080ed006d00ee0388ad7003e281c0028047020200ec54b811f000d00ee0008a3b15be014453a808b190218fc098864915ba02dc0aa803a800f0a840034071803e281c00288fb19d22a245be8a4480a32b7c0288ae108aa01c4526840d017101c602880e115c101461c0805115ba25e4039803080a3007c5038381000a23ec0288ae1011a113c07381011b5625e4018807100de2b2454b82e3041a2e0c70940e7811a115c00f8a0700a22b8456f80e7025605144138a9712f2199456b40e7800a007c50380e7008e002407b40e7803e281c0288ae10702043454b897900de00c2046c05115c22b7c5c280e680a311540a885fd002203fa00fcadf000228ec00f808d152e01a4084811100fa2b840288a7508aa126c56b83ed01c2293469084a307d1038622a88a480a3023454b811115c2000451d810900fa2b7c04581310076055405b863f1902014456b86590936193c4b240b78cb602da046cadf000228ec4bc806701c22b641ab88b101f229d4083863d011a01f401e8ad681f30e0407c8ae108aa2e441c080f915c2038456c807d02023be40898a4c81c30e0407c8ae112f20c1411880e08227104c57084551c2200447884111870203e64bc8067006103b6571897901cb01c45648caf082900c656f8adb000228ec4bc80190062191c56e4099800228ec0a3814d01322a5a018cadf000228ec4bc8019000a0e8c01883d3068a00dc30e86950816039452640e788122b62072c3a315be00042048ad901ce001463582190aba2b941d086f50aa500c656f840900622b62070c8b1170a17f4221808d14e9035e1b88b9a819300ac3a48a96811b000451d81070116187430f864d0c520234076408f800228ec53a810712f2019c00c808b15ae334c31e8add15be21bc56c8d8f05e630ac4588ae30c3a1a34305823d03122b9429c81e903ca07c4563408d800228ec0838005027a04ec5708ad5075a366c6b78118805725e40648ad9000228ec03780d70c3a188c346865d005604040848a071dea1154570841319e22932015c00501c22b5c571808915ca15d412f808f15922fe4015808c81c30e8c00282ff06ea17f41e98ae10946256a06bc06f000228ec00c8ad9050600da064c001147629d40458103026225e400c806f0192196c32c86210c9e00dc076803d1b1d03264bc806f000228ec53a81310206106c1d183b7070200140b084a307a60d1422388ba80a3000451d810315be01444bc40b7800a2fe41d180b71592316c119870a816f000451d808b026219440768443000a2fe40478ae5016e02e65c28ad8816f04c41cf81ba811f08d41208ac900562b52028c001147604c411b8add00de3bec31e8ae115ae3bfc24d8ad90886)))) (q (q (ReplayFast.packedGroup 6 0x3dac74e8179029e37ca023c4d70b523afc59a80471c7213dc2ad85ff02de25aa023cb3509ae342c27b80391ed61ef45d78ef30ab615d46b78990808b39b4710403b8a3a3bca018cebd145d00b63a987b28057056447240278e1a1d340ae80b480470c0c1f885950911008601a8329086a195200fce6d1d2e316a00ec2ab0d7500661578dbe802f11e40c240079daa1bf2002c48b12fe0904302400192f200741a2800114760064002801715ae0dbc56e8073006e189435280070611005e00e834512f2005c54b88fb003e187c011401f800228ec00f8adf07da25e40038adb05ea007400c834516b9007e00e834512f200140038adb06e60dc456e801f15ad00763bf802115ba001400e8ad712f2005c54b83630fe22b7a011c8b1140e04740224021803a2b5c4bc835f0efd00760008a3b12f2006400282fd1e3e0cec56e838d07622b8400e82f115bd007600282fd067639845ee8017152e034400283b115c23c7c56e838d09fe2934010801d033d00864bc807315ca2b1c11385f31b610076572800507622b844bc807309fe005c54b801d02862b5200ec05f05be337410082031b421ada002c017152e00740a38ad9000e00040028023004e2b7c2048ae1005a061c0108add074e2e446728d2d17120314761802b01820ae43fd83d48057005c54b8147000228ec00280c71a9a002453a8107008e281a010cad9004e2b7c00e8017152e008c4bc8357000228ec00c802100e62b5c01b861f0c5200c46a68a750e8200aa018cad9004e2b7c00e8017152e008c4bc8357000228ec00c8073006e187430f86290d0e008456b80c10056005c54b801d028e2b640038adb000228ec3a08a751e46317a016cad9004e2b7c2048ae1002e2a5c0038adb072e128c25f8add069e25e40008a3b00321ea2015c89d140d009e00b8a9701a20072011c017152e007406889790202005c54b8ad900022b7c1ab840915c2008c004883302ee05d401587fb004d00ae00b8a97003a051c015802d140e2b74017802115ad008e56c8adf08122b844bc8017152e008c0bb8ad915be0d5c00b8a97003a051c0188da7003a026c0008a3b0032040400b8a97028e001c56d8ad905f61fec0158a07021a00b453a8add011601cc010803715ae1874180860b03120052018cadf0202005c54b82c91712086c24b807d0dc604345034023802e2a5c0ba8ad90046005c54b801d028e001c00080311b4e35346f8803b08ea117a01dcadf08122b8424b8b8900f500c600b8a97003a051c56c8adf08122b84011897906ae000451d80190202001c56d82fb0182009c3fd802b140e043453a808b005a2b741bb8073060200dc4d08014805b339415f86328057005c54b800715b62b6417d839700fa22c45c8861d08861a1c1c2402795b22b7c2048ae10202005c54b801d028e009c503807d19ca070c31940278002005c54b8ad915be1024570897906ae28ec00c8101000e2b6c1cb810d097229d422f808b17222b7403980370c3e189430986a5014e10741dd4023802e024a00ec979149a2b64209840d15c22b7c1418001147600640038adb15b20e5c00e8add00e624da010c00715b6007e7a680730045007600b8a97097a052c56c800715b600145c88ce508862b8c62f86991a221a3c2828f1c802f005c00e8add095a01dc0038adb073204dc5ab801d0092281c0108ad7003e005c56e84ad00ee001c56d8399026e009c01589ed15ca08841138ac9158e378c08083be805700743f98621003a2b7403b800114762ac44bc4027803a005c56e84ad00ee001c56d86a11719007e010801f15ad00860038adb002e007456e84ad0055007e1a2801d0092281c00b8add095a01dc09b80050246196c00f8160803b005c09b800715b6000451d802115ae009c016801d00620d141b9897915b201bc01b8621032500c60168017000e2b6c0008a3b0062281c0348dd1043a189a018c02100762b646c7802d000228ec0108ad7004e005c09b800715b600c40c98621006e25e201dc00511f632440068c8d008e35ec70c401d95be001c56d802115ae005c1cc8137003a00b64bc802115ae0a04010821900022b5c00b815b000a00b456c83a500c600ec06e402d809e001c56d839906622d7c2098a4d005a2b242ba850515c500ee0038adb029a3c1404c402d800a087c1108ad518fa2b92010c02112f22b8c1ac8078804300840168a75007605344bc800715b6005c1cc8137000228ec002801900de00dc30e86230d0e087432e821902c2018c1d28ad905f612041c2403b802e29342098078805b005c0038adb000228ec222803a8043000451d81010212209c503401f8202291200ec97906c601bc5fb801c802f007c0ad8016803f2b8400f802d0fe62b8401080051ded00b60168ae08093000451d810900f900c60378978805b00843bf402b856e25e2010c02b08760082015c345000e2b6c00f8ad905f60e5c0008a3b000a0dd456e897915c601dc00c8037024618743468641066e14145c98ad5026a027c3df8ac71c1a05440aa8a75149a022c0818f250c3602f2010c345000e2b6c00f8ad9072e000451d800515ae00841d3897915c601bc5af8c3d0a0a187412f86c30432018c0a8815514ea293408180a88043007c56b800715b62b7403b8ad915c6008453a815110221a8434f868f0d2e0b0c6f785050886) (q (ReplayFast.packedGroup 6 0x24202fc05f00b61cd2052c5a90b4e029448a40bd8b5209240d9402b8b52169c0d9802a814b02bc04a82728143009404fc9e50b4e0a542d485ab0366239405a8745002e3a4401682af122902762d485a702bd0246624894a811316a401281b30b4e15d4247883702b2238447a850311ed021e1af892c810b22bc5f588a080e7056c4ea406f89a60acc12c85b7037a14a406d80f50ce219d437086cf081e142a022c42500e5005e00b855900c9005e2c585930b9601bc0488087002e37a4075806b00721ddc3b684210109005e0378039010e01ac03780050b26162c2ac8eef0a8202241e58a250366011400b8185071617bc00988908113164c77781e700de021c035800508ce172c3c08089105a160c3b3409180de00e42e187a31042172c03780050b1603ac048847916fa1dfc3ad852f08ce16642c04091886601ba042ceef03ce289a037c5cb010e01bc04285cb00d6164c77780a70117079c044c76d144e1dda043c5c30f2d02162e1807a80d7029c0be4051976e1762026c7c70141012e02680510526397c739804b0bbd014602680a71a760b1405e404d89ae1f7c02c85a909f213dc024804d0bda0824028808500d6059c1f2809d08b2247c2e183c5000501ae2bf806b09f1021602884f9009a082427b857f0bda01243ef883f00d7126c69a4051831613e402682090afe15e41d4854b09ee0a842f68059061e030c3ef803909b60dd47a284f518fe2bf45e086430b2a171c18c82c50112000c22f80290149013669d808500d6014402c84f909ee013473d82c50006021c02c84f700a201ac042804d179a0c643ef85c50c8639ec16280030b2a030c01c8375079e209c0448461111a027c16281fb09a20b8438d83b9020a107453c8a7703ae2a3a044ccf10122211a026c04909f200e42d4804d1a622ec41938c190b861f24043cb010afd02160358051007211f4641406b80d6388c4c3406b89ee0fe463f805109f2012426d83fd0fbe190c02c8e4306360fac01c81f3011619dc0438d65040e15fc27e852480a3012427b85a91a7601ac02885c31cf60c82028c03909ee01ac69d8eeb00b2125c1628051010a0222052c2c509a20ee420e80f1014a26ec41589c1088a258a042c1e50076156c04280ef063102263ef8c7f0c8601641628039092e012427b84f901862ec464388611aca15fc73c80c703220ee420e808880a334ec27b806b09f201243ef85a9087e014419386431832176c062c8611aca067a035ce6500d5030e01c879080cb15e43018e890c01016627780590072019202cc03900b103063fa8404817b000c5ba40bb89ba3cdc2ab8c7f0da621bc14440b99aba1e6a05bc1b3030902a65348d0b07b9029e2ac803a814b02940ea81e115f1029645e8b108143260c4db8507138d027e1ba85750aaa2f0204dc3a711b101de2d98076813310f472e409580d21d2c0758ce300df010c3bf878d09ea023a021c04300821dca021c043012a38dc373866f0dd2149c26985b101d60404034806f19c61d52037c67b0b420a9c5b588cf1db21b84135818f07b6194c0374095808603ac034822b08de1d7a021c5310ed61764373866f00861d9c6de8a2703561e52021c76b0bb21bcc34286e716e201a404a80eb0b6601043cc8843058e31e40bd82d30a9611fc0ad824309ca010c3d340958ec21d7472d87548127152c23f815b04861394021c2a108ea010c0968168811f14bc2b2406980d2024c3cc406980d2049c0f984e7036501a63b980690b4215242f387050d02329c6a4894309561e42034c09500d2023c29385490132026c696822b08c9026e04a80b100d1026620d8d1b0dce2dc404c408f8b5e17543738b710a92026438140698b5e023c2a480eb01d201a438186e716e21c4404cc791094e12944a1409581261e6427a85490ba201ec653409381261a44020409383e60f5a047c08f035204040c2408f820203ac074854903be11b43c8408d856a276a045c0c310520052044c089011a022c0508b64811b37544ac408b83b22584400408996b62bb40ec89b480fb183c5ee836680f3109c3ff407781d21752039c5b30ba61bc43608e1d17be121422e854f0a9a183425840719bf20842037c1391e5901b6155833480d303a4603403b8076342a031c8590fa901660e0829300b209447a2806280cb3b5c28b83a90e9e39e41458c3f0ab20b32031c0650176018a032ced70a2e07041288c7d05ba33043cd806306320dd448c40638a2e3b5c68581af07521f7c14e82bd0476018c29e816d129e30fc23e81790bea15b202cced704a212443cd80950ab22f9202ac491007d014e2ab8431082215e2028cd9710c60dc417e80e31325008e2038a1e800b26ac245857b000a122c6ce847100c2016c02f81831d6e0e8c30383a9004603ea002c48b08e201440b5805308b20e1c238848b00a205ac0298459053a17bc2c58605000a25fc2498ec90a7a093c1fa8eb680a716541f3885b0c0901462388f150b1e2e8a027c2090af101361ef8d248097164c73740499d6a13e2023c4bb0afd00e62b780470afe0f4426b84f7174200e42f6847908e211dc26084c3096e291402488d501be0d4426b81e51a1628bc6be85790a2a3bc47108b0904ed012626b84f7176203f201cc4d71a1616a42f780390362151a01cc0470af215fc1e8851509ae079427b8ba10072) (ReplayFast.packedGroup 6 0x16e2d785b50f89015e3bf80430a5e01043c78047002e1f9421581710d5e1bc46cc8c0b0f8901466f48094808f010c04a812901d5010e02087e70f9616d40208019008e010c05880790bae1ba433d8893049a381431b82a71c6a2acc14d40478f661f2c0f187cb00820064094804380821dfc02180190ed9010e3f38101002e1db43d9879f055e10ac7228e1b1c3e1e2c37386f3026e0e845b886851d1e01d41108e5b17dd0106020879280531e743bf4025980e1ba433d8a31155e152c46d401984c203ac3f38019003f06142ac80651de2164c75d40198032098407587b280330094157826101d6174401480430032090c00f8807008e2e8420c4047945e214a00fc02500520064121857904c203ac15780250052010c00f8e530032090c2e8855707ba2e84429401f855e16d433f8e75003d00662da8e8f1b8200642a5801f84c20abc02180eb0ba2011c1ee8e39003d011e130880f0d061bac5b785f104c203ac2e88a691c7212d40158571032e0612021c0eb0e7e203c19186bd0e7100a601282af0b6a17541638c790de61a1416982210742364c09b80750aa619f431c40258a5616d42ea86e70cde1bbc36782af18f206f45da82670b0e104c285401f9106214a003c58b0052341c2c885eb0052007c04283cb00f60e9c01280070b16339463a815505d60a34021804710e900a603d801f010a0f3c1d3858d02ae356c3fe4025803e02141e78007005200942888578804b014402b8007003e02141e5807b0bd6055c0a5887505d60094021402980ae007c04283cb00f60e9c2f4858f0051015e2d5801680a316ac00b8025010a011e00f83cb00f60e9c1a280070bd6339424b8c7504da054422182eb0086235c46585371176248c45380d90149010e2d485a7015e010c1394025800e15e401285571b0d009603d8085074e007c1e78051047e152c23f80070b5217ac2d38025041e011c074809b02b22314471829711cd011e47a85a90b4e16ac0ac8017008d014612089dc808f2534016401f80a2007c3bf804706c6016a028c01f008e01fc0424047803e106c3bf866110ee0204442401f803e21fc03d8007008e376200fc0850b56005c03d801f00ae0ec42f4858f173612ec014401f8efe01ec23f85a90b4e16ac192801f1262016c1af834d0f7624bc25d84f500a21f0202dc77f0b5216ac192893100f6169c04384bb0881015e2d485ab064a1dfc02d805680f701ec2d485ab064a01ec044808d0efe0d941a68007012215e449981d503b623fc7ac88f48123001c489408d800e242c0f0892c80f702340448085000e01ec048837301a602740f08933082622fa04ec007121a104c459407b810a0f2c2d385ab013a01ec49d409d810a0f2c00385a70b56027403d890e813b078404440919222078449e408d8112001c48481e112410226440808910ce0234205887e811b22040448867010a02341b9841310f102362d385ab088202342d585a708820f244a38cde811b16a42d583cb0efe0c9400f8884811321cc44080850bd2169c2d580d3019e032c43f886b09922194255881f08120fb420f887906de21da043c92712520d4c43b4085800e15fa012c0070b5217ac0ca802481030d841b2887e80ff0e943bf8c1500b5018e6a6808101bd009611181b2800f001c012874a800f16a40f981b3000d016e1b683631259015e49583651275007e00f8d1d10f1007e1a587e2800f015c00f80070efe018c49c889b1eb622143398086803f07cc00385a7003e02a40f9800700ae1dfc44d8989110a24b41a689331922003437f401f800e020c2d485a7003e02142ba80070b1a1dbc726405783e6001c2d485a700ae08bc03f805b1c7615d4726808587ba123c04e407f83e6015c031822f000e1dfc2f485a90bd616ac47a809d127207f400b802d1242246c6bc84f5099e237c251841b01b2117454d81be80c7001c2d485a705120f7202dc00717363cdc51b4057800e16a42d5832500ae001c2c6806300b62e6c2a34063800e1dfc1a6887103f221b202dc8eb03f2240a02bc8e903f22402015c6631079001e1a28063000e015c03f808306fa09540508261004a16a42d381b302b200ac43688d101b2034c0424057800e018c2d4858d0b16169c02d8057004a06cc0ac805f11d6023420885210111015e00380568113169c41b8f130eb1015e012809c800f015c00380e90192016e4f2858d1d7e1822003c0630fa21e44003830f06f216ac00b85b30b52025433184f5076e210424287b2800f16ac00b85b30b52025433185d70dd219e427a805b000e2124044848512e1001e2d585a9012a198c2d985d70dd219e402d84f5000d02262d580170b5202544248e4113b1015e2d485ab002e018c03f8083115609fc1be837909ea106c18780890b6602542eb86e90cf2015c02d800710922764295854b1c9a211202dc5ab09ea2d9c40f4057810601fc02d80570b521d5c6e6824f017a1d3447a40898b5613d407480771b9a1ba4769881e80c7163475f806313ca0244624858d0b16164401282890aee027c78b8343109a08542a3801317720a12031c5e909d217a42d4858b0b4e163c061802500be2ef40d98159011a05b44688411085a23840448f1700c61f744778029095a23ca046c5eb051e00ac1278249011a05b417440c9851e2482061c5a9004a123a048c9e500c2))) (q (ReplayFast.packedGroup 6 0x44004800d009611ec23b8e5d190a06dc01984fd0029007600f8bc10b8a009a008c01f003a2f042e385c51e2600fc23d84770022009e2bb837d07662132008c01f1782171c72e8afd0bc6012c0d9802702e617141e38035123a3c7c36c87d70022035408b804700d2074c162802d00d629cc2228aba80d714a41394069803e397457e82c515862b1455e84ab03a100d61bd800315862b142048abe803b007c5e085c71cba012c0d984770b8a3c4c019874f1c76199a00ac00d001200544138f5f0afd005600f8291009600341fe8477002a3a9406f80331cf2031a00ac00d062e017c2f68217001200341fe8c591bea005405f80de801b0ffc69e8403153a0024006801f00ca184401f85ed18fe1b1c2ba8083178200ac2c9801d146e0f8c186401d86f624742a040198bc6007a006c01f178217141bf80348013007c006800918fe0c7c61c4009801200742014009803e278423d847700120ff401980191cf22f042e388888067007c5e085c50069007600f800d006631fc00e40658096007a024c43707c22db405981ce80732c9c53f8445164500b624381c6804f02d43a6802d0e8a009c241402580862efa00cce5f09f9000e00f8097003200940248019004a0c740014019807201940348375003201ac03680731106221c294871680e7397429487e880db14a4417406b803200c42948838803301a41ba8e5d0096019401c8887003200c43d940198f220064441871480d3019401c804b00620124022885f10a6121472f87f71106091c39f8ce30ec501961488065009614a43e5406585221f3201cc3cb0071016602480450fb100e601c8049008a1eba01bc345006d01561a6877e809314b43bf40458a661dfa021c3330efd010623a878e807f11cc3c7403b803e012c3c940198032012c3f3403580fa1dfa001c529000500c65e3801e805730e400e4003800620d2012c003106d007e00187968033000c3f54017950e2d142228b3c800b0f7c3c740038006005c00c8005003e00943d2804100ee1b9c5b8806500b21e442fd8774804b001400180170ba2015200fc0050072007c03b86e90cf2006400284d70006005c2e88791085200fc27b859b06320c3c1ec80f30f1d007e002801900b2009400c800509ae000c68581810ba20a540624019805600160028792802f272c00b803500d6000c1268e54800700143c9803100b200e43c8800313b2152c01d4003803203a400f80250f6a16c43be80390f221c640ae817b054a11b4660830f00ee1ba435c867900d21e3c2128b670d7e1e9423f8003115100660028043008a1db43d9806b0031011602180250062029c3b887b50c3201643be40438086009429a8031008a1c5c01c805900761e443bc854b118501164788ad30de61c3c342803900b21e4446687648087009400287af15a61db2020c0250ed22b4c3d04031816e00ae68584d70056029c0248b751866000c77982a504e900ae012852b0f2900960028031004a010c1918031000a0094021802b0082061440c8416808301040d6402b808200c40d98031000a00942e8802b024e022c53440418ff2105c2ab8031000a010401282730086137427285430a82079c0ce83890a3e0c8c0228019015a1e4433186bd04f9011600282d50fb5010614c80258b4a29a401285cd00b6155c018853b0af211d44278184804b08141508184803b0d543bf4005803a0014671801d000a010401287730c6a1e3c07580770dd21ae43cc871308d21122020c02500d61dca012c0250082007400287990582338c0754041804a0074002809500ee1bc437986c10d0a1e643c886df19c61c4a012c025003a301c37386f316e21a144a1847f008217ec3c8404180e63522012c01d09ce03a4012842f012900760028041002e1e6403b86e9008a01d40d480e90d8a00743b986e716e219ec036807b09e20f2c492401d808a1dcc00b87990f1a007403b86f30d0a1e444668712803b00143c8842900ee1bcc34288ed050e307400e8d4901261e3a03ac0770dd219e4040877f00ea1e3c0b8878c810306146018075002e1e3c3cc80450f1a1e443b9842911d901d60028185054201d2022c00501d20204128829d002e016c3fc84630f2a1e641478aa1008a1e42040c005053a01dc37486790d8a03a409381a900b6118c2cc84f10f1a16141f7407b80ee1bcc3428c1d1c7e0072034ca830e31001626f8085000a01a43a54005810e0204002807a810f139c0128c03012902063b987990556300c3bf852f0101021627380b68103301c3798685100a1d2a03fcb1f1636111453e4007800e2df203dc007034901e600389a280eb001c51f4065800e37a202dc0070bdd015e162819100a30744105848115dd011e5498a65088a2a4201ac02509ae17440238d0b00a200d41938f6b1a46327479b8e0317b601640ff88c080a333040124047804a011c6858007014e00e426b8cc116ea01240018c330cee11cc02882d917ca1e6a028cb75000600e474980b8808f00942e88059052a029c685880f113e0b140018c9d03fe067a012c047004a1dfc02180510083001c02040518ece20b429785b50baa1bcc34286e90cf61b143c6831109e607d43a5404180a203aa012c043012a03ac02b8aff0efe010c02087e5062210ac04a8057000a016c29785d30dd21ee43f686c5011e179427680250fd1) (q (ReplayFast.packedGroup 5 0x152c0078001000b3c5c2aa8054800301542ca802d09fe152c005800908020004002800715862afc2068a4a800f01940d9804f00b50016016800900aa16542008017062e019450080071d1a01a430880ab0a2600040d48745118e001403881730029002e02a8593005a152c03284ff0016004c008874506f6013400d8019065a0bfc2a040198aee0f1c2bc802f18b2008c0978067006d004e016806508a61954015400b805a0724009800b0055003e2f8804509fe215c0078f130556030200bc04900a2002474a40038092015c0014011955a141c55f400f804e00e4006c00d00ca00f42d1806e801b152c2bc824311f9001e003800900521002000c0cb0001001e06a80008007000c1bd4001804e00640168017000e00640078d4d01a20334019803500ca00340928000801b108c7a8819e800f005c00c802d00c60094032801d007e06cc2298007033e010400c80650042094c0088ce107c6206c006810f022a037201fc06300ca108c00ec1cb039201843a78013190a0072012c019006a019403184f5002e01ac025805d00621e3400c841b0f22010c2dc806d1cfe0fcc3538b710d66006420d8e5b090a009401f406d8e2a220c01e40438f6a1ecc0de85bf0086350c365885c80bb1e343c8870f0072057401888550ee1012e035801700c6028c02e80018002012c036878d0eda016473f8b211a66108a036c1bd0f221ed401f88830e2d017603181cb00ba0372035c02d003100de5fb803680af00241a18c5507c20ffa00ac01500ad007e05d801e80d3221c00f40639a8e007a029c053003d0086010801e80bb005427d4055979a007a028c5dd003d012e6c4801e809310d400f4047802a1dca022c015058900fe00a8778807b00543bb4039802a1d92016c43f003d001600f803f000a00b401c85970bb900e600f81ef18f601e42e285c71bfe069c1048c82806b10e400f4033887a007a016c0490ad500a66eb801e804f34ec00f402580863b8a00ec33d0051005600f8e73003e012c00a878d003e0a4c6298031005a005404c879109ea397420d8025003e00c404c8791002a13d41498e5d08362d9c35686c9004e1e6400e874a805b00544928792804b1ebc3d985b9090a0092013c04518c1007600f8e5d08360bbc16d815b054a350200bcc53003d005672f801e801b003403f4011867e00a2007c1cb0392017400780c6801b12cc02a80388013007c0138bc10b2a004400683fd0bda012c00485e30b8e1714789803f08ee2bf40b9847b1cba007441383c7000600f478f86c7049615d4031802d002a037c6fe815300a2005a016c01f15fa05cc72e80cf00ad009e00f8bc10b2a) (ReplayFast.packedGroup 2 0x7600c43cc80270002011c00f87671c621c1c36685090f2900060298795004e019400684ff0a960004281850100b200b4002806509fe0164294805f0aee3c4c71c800315da1f4c20e87ce800b001442b4001801a15342a784ff0be2))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok22312 : (runProg 6 (evenMask 217) (s22312,get4 s22312 0) p22312).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.H2 := by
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
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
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
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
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
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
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
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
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
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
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
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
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
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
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
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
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
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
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
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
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
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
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
  have Z2030 := (m.sepC 39 (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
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
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2572 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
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
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2676 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2682 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2687 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2800 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2846 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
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
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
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
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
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
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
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
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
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
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4269 := (m.poolC true [25, 37] [2] 0 0 (by decide))
  have Z4270 := (m.poolC true [25, 37] [2] 1 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [57] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6021 := (m.poolC false [3, 51] [57] 0 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [57] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 20] [57] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6198 := (m.poolC false [10, 30] [57] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [57] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 54] [57] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [57] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [57] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [57] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 30] [57] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 43] [57] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [57] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [57] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6409 := (m.poolC false [18, 27] [57] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6462 := (m.poolC false [20, 33] [57] 1 0 (by decide))
  have Z6466 := (m.poolC false [20, 34] [57] 1 0 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6678 := (m.poolC false [39, 46] [57] 1 0 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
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
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [10, 17, 30] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 30] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 30, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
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
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h20 h26 h28 h30 h38 h43 h64 h68 h76 h84 h90 h93 h102 h107 h116 h117 h120 h128
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u43 := posOk (f:=f) (i:=43) ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mpr h43)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u53 := (R u117 Z2719 117)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u3 := (R (R (R (R Z4269 u26 26) u38 38) u90 90) u102 102)
  have u67 := (R (R (R (R Z4270 u26 26) u38 38) u90 90) u102 102)
  have u5 := (R (R (R (R Z4271 u26 26) u38 38) u90 90) u102 102)
  have u69 := (R (R (R (R Z4272 u26 26) u38 38) u90 90) u102 102)
  have u29 := (R (R (R (R (R Z5329 u26 26) u38 38) u90 90) u93 93) u102 102)
  have u118 := (R u126 (R u120 (R u117 Z2800 117) 120) 126)
  have u61 := (R u62 (R u57 (R u29 Z3131 29) 57) 62)
  have u125 := (R u126 (R u121 (R u117 Z3155 117) 121) 126)
  have good : Claims4 f s22312 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z5658 u38 38) u102 102),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1104,Z6942,Z1104,Z1104⟩,Z2185,(R (R Z3258 u125 125) u128 128)⟩,⟨⟨(R u71 Z369 71),(R Z6018 u68 68),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨Z1386,(R Z7359 u28 28),Z1386,Z1386⟩,(R u43 Z2402 43),Z3615⟩,⟨⟨Z652,Z6462,Z652,Z652⟩,⟨(R u65 Z1694 65),Z7668,(R u65 Z1694 65),(R u65 Z1694 65)⟩,Z2619,Z3880⟩,⟨⟨(R u76 Z802 76),(R Z6815 u68 68),(R u76 Z802 76),(R u76 Z802 76)⟩,Z1871,(R u57 Z2939 57),(R (R Z5353 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z5711 u38 38) u102 102),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u7 Z1139 7),Z7055,(R u7 Z1139 7),(R u7 Z1139 7)⟩,(R u43 Z2245 43),Z3353⟩,⟨⟨Z436,Z6114,Z436,Z436⟩,⟨(R u126 Z1546 126),Z7457,(R u126 Z1546 126),(R u126 Z1546 126)⟩,(R Z2453 u107 107),Z3691⟩,⟨⟨Z695,(R (R Z6562 u28 28) u116 116),Z695,Z695⟩,⟨Z1754,(R (R Z7746 u28 28) u116 116),Z1754,Z1754⟩,(R Z2663 u116 116),Z4965⟩,⟨⟨(R u65 Z853 65),(R (R (R Z6846 u28 28) u68 68) u116 116),(R u65 Z853 65),(R u65 Z853 65)⟩,(R u7 Z1997 7),(R u62 (R u57 Z2966 57) 62),(R (R Z5377 u26 26) u90 90)⟩⟩,⟨⟨⟨Z287,Z5772,Z287,Z287⟩,⟨(R u71 Z1175 71),(R Z7128 u28 28),(R u71 Z1175 71),(R u71 Z1175 71)⟩,(R Z2289 u107 107),Z3422⟩,⟨⟨(R u76 Z522 76),Z6230,(R u76 Z522 76),(R u76 Z522 76)⟩,⟨Z1598,(R Z7559 u116 116),Z1598,Z1598⟩,Z2491,Z3762⟩,⟨⟨(R u7 Z723 7),(R Z6715 u68 68),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R (R Z1816 u67 67) u107 107),Z7791,(R (R Z1816 u67 67) u107 107),(R (R Z1816 u67 67) u107 107)⟩,(R (R (R u117 Z2766 117) u118 118) u125 125),Z5046⟩,⟨⟨Z958,(R Z6878 u68 68),Z958,Z958⟩,(R Z2055 u56 56),(R u57 (R u43 Z3034 43) 57),Z5438⟩⟩,⟨⟨⟨(R u71 Z332 71),Z5868,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1341,(R Z7285 u116 116),Z1341,Z1341⟩,(R Z2347 u125 125),Z3500⟩,⟨⟨(R u76 Z595 76),Z6350,(R u76 Z595 76),(R u76 Z595 76)⟩,⟨Z1643,(R Z7594 u28 28),Z1643,Z1643⟩,(R u121 Z2548 121),Z3835⟩,⟨⟨(R Z780 u12 12),(R Z6772 u68 68),(R Z780 u12 12),(R Z780 u12 12)⟩,⟨Z1832,(R Z7838 u116 116),Z1832,Z1832⟩,(R u120 Z2857 120),(R (R Z5267 u38 38) u102 102)⟩,⟨⟨(R u20 Z989 20),Z6896,(R u20 Z989 20),(R u20 Z989 20)⟩,(R u121 Z2117 121),(R Z3120 u128 128),Z5592⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z5667,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1113,Z6967,Z1113,Z1113⟩,(R u43 Z2194 43),(R Z3263 u125 125)⟩,⟨⟨(R u1 Z389 1),Z6030,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1391,Z7378,Z1391,Z1391⟩,Z2429,Z3633⟩,⟨⟨Z663,(R Z6494 u28 28),Z663,Z663⟩,⟨(R u65 Z1703 65),(R Z7703 u116 116),(R u65 Z1703 65),(R u65 Z1703 65)⟩,Z2635,Z3885⟩,⟨⟨Z811,(R (R Z6829 u28 28) u68 68),Z811,Z811⟩,(R u117 Z1914 117),(R (R u57 Z2948 57) u61 61),(R (R Z5361 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z5727 u38 38) u102 102),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u7 Z1146 7),Z7063,(R u7 Z1146 7),(R u7 Z1146 7)⟩,Z2254,Z3373⟩,⟨⟨(R u76 Z467 76),Z6138,(R u76 Z467 76),(R u76 Z467 76)⟩,⟨(R u29 Z1555 29),(R Z7491 u28 28),(R u29 Z1555 29),(R u29 Z1555 29)⟩,Z2459,Z3708⟩,⟨⟨Z701,Z6610,Z701,Z701⟩,⟨(R Z1761 u102 102),(R (R Z7752 u28 28) u116 116),(R Z1761 u102 102),(R Z1761 u102 102)⟩,(R u20 Z2670 20),Z4990⟩,⟨⟨Z864,(R (R Z6854 u68 68) u116 116),Z864,Z864⟩,(R u71 Z2013 71),(R u126 (R u121 Z2996 121) 126),(R (R Z5397 u26 26) u90 90)⟩⟩,⟨⟨⟨(R (R Z296 u69 69) u102 102),Z5778,(R (R Z296 u69 69) u102 102),(R (R Z296 u69 69) u102 102)⟩,⟨Z1210,Z7206,Z1210,Z1210⟩,(R Z2318 u61 61),Z3428⟩,⟨⟨(R u76 Z573 76),(R Z6254 u28 28),(R u76 Z573 76),(R u76 Z573 76)⟩,⟨(R Z1603 u93 93),(R Z7578 u28 28),(R Z1603 u93 93),(R Z1603 u93 93)⟩,(R Z2503 u128 128),Z3780⟩,⟨⟨(R u71 Z739 71),(R Z6727 u68 68),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1820,Z7799,Z1820,Z1820⟩,(R u62 Z2790 62),(R (R Z5196 u26 26) u90 90)⟩,⟨⟨(R (R Z967 u67 67) u84 84),Z6884,(R (R Z967 u67 67) u84 84),(R (R Z967 u67 67) u84 84)⟩,(R u120 Z2064 120),(R u121 Z3055 121),Z5449⟩⟩,⟨⟨⟨(R u7 Z336 7),(R Z5966 u68 68),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R Z1363 u28 28),(R Z7297 u28 28),(R Z1363 u28 28),(R Z1363 u28 28)⟩,(R u62 Z2358 62),Z3512⟩,⟨⟨Z599,Z6370,Z599,Z599⟩,⟨(R Z1655 u128 128),Z7601,(R Z1655 u128 128),(R Z1655 u128 128)⟩,Z2572,Z3859⟩,⟨⟨Z787,(R (R Z6791 u68 68) u116 116),Z787,Z787⟩,Z1836,(R u117 Z2862 117),(R (R Z5317 u26 26) u90 90)⟩,⟨⟨(R u29 Z1028 29),Z6900,(R u29 Z1028 29),(R u29 Z1028 29)⟩,(R Z2131 u107 107),(R u126 Z3205 126),(R (R Z5603 u38 38) u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z5693,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z1125 u118 118),(R Z6990 u116 116),(R Z1125 u118 118),(R Z1125 u118 118)⟩,(R u43 Z2204 43),Z3324⟩,⟨⟨(R u65 Z418 65),(R Z6062 u28 28),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u76 Z1430 76),Z7405,(R u76 Z1430 76),(R u76 Z1430 76)⟩,Z2437,Z3647⟩,⟨⟨Z683,Z6522,Z683,Z683⟩,⟨Z1726,(R Z7728 u116 116),Z1726,Z1726⟩,Z2655,(R (R Z4939 u26 26) u90 90)⟩,⟨⟨(R u1 Z825 1),(R Z6836 u68 68),(R u1 Z825 1),(R u1 Z825 1)⟩,(R u7 Z1984 7),(R u121 Z2953 121),(R (R (R (R Z5366 u26 26) u38 38) u90 90) u102 102)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z5736 u38 38) u102 102),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u71 Z1161 71),Z7073,(R u71 Z1161 71),(R u71 Z1161 71)⟩,Z2280,Z3382⟩,⟨⟨(R u76 Z479 76),Z6182,(R u76 Z479 76),(R u76 Z479 76)⟩,⟨(R u29 Z1564 29),(R Z7512 u28 28),(R u29 Z1564 29),(R u29 Z1564 29)⟩,(R Z2475 u64 64),Z3715⟩,⟨⟨(R u7 Z707 7),Z6638,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1765,(R Z7765 u28 28),Z1765,Z1765⟩,(R u20 Z2681 20),(R (R Z5010 u38 38) u102 102)⟩,⟨⟨(R (R Z911 u84 84) u90 90),(R (R Z6861 u68 68) u116 116),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,(R u71 Z2021 71),(R u57 Z3020 57),(R (R Z5406 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u7 Z315 7),Z5831,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u120 Z1223 120),Z7223,(R u120 Z1223 120),(R u120 Z1223 120)⟩,Z2332,Z3445⟩,⟨⟨(R u76 Z579 76),Z6294,(R u76 Z579 76),(R u76 Z579 76)⟩,⟨Z1614,Z7585,Z1614,Z1614⟩,Z2507,Z3799⟩,⟨⟨(R u71 Z746 71),(R Z6735 u68 68),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1824,Z7812,Z1824,Z1824⟩,(R (R Z2846 u53 53) u56 56),(R (R Z5206 u26 26) u90 90)⟩,⟨⟨(R u20 Z973 20),Z6888,(R u20 Z973 20),(R u20 Z973 20)⟩,(R u120 Z2076 120),Z3071,Z5472⟩⟩,⟨⟨⟨(R u7 Z340 7),(R Z5982 u68 68),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1372,Z7303,Z1372,Z1372⟩,(R u126 Z2377 126),Z3574⟩,⟨⟨Z629,Z6386,Z629,Z629⟩,⟨Z1659,(R Z7616 u116 116),Z1659,Z1659⟩,Z2584,Z3863⟩,⟨⟨Z794,(R Z6798 u68 68),Z794,Z794⟩,Z1846,Z2868,(R (R Z5326 u26 26) u90 90)⟩,⟨⟨(R (R Z1070 u69 69) u93 93),Z6925,(R (R Z1070 u69 69) u93 93),(R (R Z1070 u69 69) u93 93)⟩,Z2159,Z3211,Z5616⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z5701,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1129,(R Z7020 u116 116),Z1129,Z1129⟩,(R u43 Z2212 43),Z3339⟩,⟨⟨(R u65 Z427 65),Z6090,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R (R (R u29 Z1469 29) u30 30) u61 61),Z7418,(R (R (R u29 Z1469 29) u30 30) u61 61),(R (R (R u29 Z1469 29) u30 30) u61 61)⟩,(R Z2449 u107 107),Z3665⟩,⟨⟨Z690,(R Z6542 u28 28),Z690,Z690⟩,⟨Z1741,(R Z7741 u28 28),Z1741,Z1741⟩,Z2659,(R (R Z4951 u26 26) u90 90)⟩,⟨⟨(R u65 Z845 65),(R (R Z6841 u28 28) u68 68),(R u65 Z845 65),(R u65 Z845 65)⟩,(R u7 Z1992 7),(R u121 Z2961 121),(R (R (R (R Z5372 u26 26) u38 38) u90 90) u102 102)⟩⟩,⟨⟨⟨(R Z268 u5 5),(R (R Z5746 u38 38) u102 102),(R Z268 u5 5),(R Z268 u5 5)⟩,⟨(R u71 Z1169 71),Z7096,(R u71 Z1169 71),(R u71 Z1169 71)⟩,(R u76 Z2284 76),Z3390⟩,⟨⟨Z493,Z6214,Z493,Z493⟩,⟨Z1586,(R (R Z7529 u28 28) u116 116),Z1586,Z1586⟩,Z2484,Z3735⟩,⟨⟨(R u7 Z716 7),(R Z6682 u116 116),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1797,Z7779,Z1797,Z1797⟩,(R u117 Z2757 117),Z5036⟩,⟨⟨(R Z915 u90 90),(R Z6868 u68 68),(R Z915 u90 90),(R Z915 u90 90)⟩,Z2035,(R u57 (R u43 Z3030 43) 57),(R (R Z5432 u38 38) u102 102)⟩⟩,⟨⟨⟨(R u71 Z321 71),Z5845,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u57 (R u29 Z1248 29) 57),Z7261,(R u57 (R u29 Z1248 29) 57),(R u57 (R u29 Z1248 29) 57)⟩,(R Z2342 u125 125),Z3470⟩,⟨⟨(R u76 Z588 76),Z6318,(R u76 Z588 76),(R u76 Z588 76)⟩,⟨Z1634,(R Z7590 u28 28),Z1634,Z1634⟩,(R u121 Z2541 121),Z3824⟩,⟨⟨Z754,(R Z6760 u68 68),Z754,Z754⟩,⟨Z1828,(R Z7825 u116 116),Z1828,Z1828⟩,(R u120 (R u117 Z2853 117) 120),Z5253⟩,⟨⟨(R u20 Z980 20),Z6892,(R u20 Z980 20),(R u20 Z980 20)⟩,(R u57 Z2089 57),(R (R Z3097 u28 28) u64 64),Z5494⟩⟩,⟨⟨⟨(R u71 Z362 71),(R Z6002 u68 68),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1377,Z7349,Z1377,Z1377⟩,(R u126 Z2390 126),Z3589⟩,⟨⟨(R Z647 u69 69),(R Z6409 u28 28),(R Z647 u69 69),(R Z647 u69 69)⟩,⟨(R u1 Z1669 1),(R Z7628 u116 116),(R u1 Z1669 1),(R u1 Z1669 1)⟩,(R (R Z2608 u116 116) u118 118),Z3874⟩,⟨⟨Z798,(R (R Z6808 u28 28) u68 68),Z798,Z798⟩,(R (R Z1867 u68 68) u116 116),(R (R u120 (R (R Z2926 u116 116) u118 118) 120) u128 128),(R (R Z5347 u26 26) u90 90)⟩,⟨⟨Z1082,(R Z6936 u28 28),Z1082,Z1082⟩,Z2173,(R (R Z3233 u61 61) u64 64),Z5642⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R Z5662 u38 38) u102 102),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z1105,Z6955,Z1105,Z1105⟩,Z2186,(R (R Z3259 u125 125) u128 128)⟩,⟨⟨(R u71 Z370 71),(R (R Z6021 u68 68) u116 116),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1388,Z7366,Z1388,Z1388⟩,Z2404,Z3616⟩,⟨⟨Z653,Z6466,Z653,Z653⟩,⟨(R u65 Z1695 65),(R Z7683 u116 116),(R u65 Z1695 65),(R u65 Z1695 65)⟩,Z2620,Z3881⟩,⟨⟨(R u76 Z803 76),(R (R Z6816 u68 68) u116 116),(R u76 Z803 76),(R u76 Z803 76)⟩,(R (R (R Z1894 u5 5) u38 38) u53 53),(R u57 Z2941 57),(R (R Z5356 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z5712 u38 38) u102 102),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u7 Z1141 7),(R Z7058 u28 28),(R u7 Z1141 7),(R u7 Z1141 7)⟩,(R u43 Z2247 43),Z3355⟩,⟨⟨Z440,Z6118,Z440,Z440⟩,⟨(R (R Z1547 u90 90) u93 93),(R Z7472 u116 116),(R (R Z1547 u90 90) u93 93),(R (R Z1547 u90 90) u93 93)⟩,Z2454,Z3692⟩,⟨⟨Z696,Z6586,Z696,Z696⟩,⟨Z1758,(R Z7748 u28 28),Z1758,Z1758⟩,(R Z2664 u116 116),Z4981⟩,⟨⟨(R u65 Z854 65),(R Z6849 u68 68),(R u65 Z854 65),(R u65 Z854 65)⟩,(R u71 Z2007 71),(R u62 (R u57 Z2970 57) 62),(R (R Z5380 u26 26) u90 90)⟩⟩,⟨⟨⟨Z290,Z5773,Z290,Z290⟩,⟨Z1182,Z7179,Z1182,Z1182⟩,Z2295,Z3424⟩,⟨⟨(R u76 Z525 76),Z6234,(R u76 Z525 76),(R u76 Z525 76)⟩,⟨(R Z1600 u93 93),(R Z7562 u116 116),(R Z1600 u93 93),(R Z1600 u93 93)⟩,Z2495,Z3763⟩,⟨⟨(R u7 Z725 7),(R Z6716 u68 68),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R (R Z1817 u67 67) u107 107),(R Z7792 u116 116),(R (R Z1817 u67 67) u107 107),(R (R Z1817 u67 67) u107 107)⟩,(R (R (R u117 Z2767 117) u118 118) u125 125),Z5056⟩,⟨⟨Z961,(R (R Z6879 u68 68) u116 116),Z961,Z961⟩,(R (R Z2056 u38 38) u56 56),(R u121 Z3045 121),Z5441⟩⟩,⟨⟨⟨(R u71 (R (R Z333 u67 67) u69 69) 71),(R Z5954 u68 68),(R u71 (R (R Z333 u67 67) u69 69) 71),(R u71 (R (R Z333 u67 67) u69 69) 71)⟩,⟨Z1353,(R Z7288 u116 116),Z1353,Z1353⟩,Z2348,Z3501⟩,⟨⟨(R u76 (R Z596 u68 68) 76),Z6354,(R u76 (R Z596 u68 68) 76),(R u76 (R Z596 u68 68) 76)⟩,⟨Z1646,(R (R Z7595 u28 28) u116 116),Z1646,Z1646⟩,(R u121 (R u117 Z2550 117) 121),Z3840⟩,⟨⟨Z782,(R Z6775 u68 68),Z782,Z782⟩,⟨Z1833,(R Z7844 u116 116),Z1833,Z1833⟩,(R u120 Z2858 120),Z5298⟩,⟨⟨(R (R u20 Z992 20) u28 28),Z6897,(R (R u20 Z992 20) u28 28),(R (R u20 Z992 20) u28 28)⟩,(R u121 Z2119 121),(R (R Z3123 u116 116) u128 128),Z5593⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z5670,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1114,(R Z6969 u116 116),Z1114,Z1114⟩,(R u43 Z2196 43),Z3317⟩,⟨⟨(R u1 Z392 1),Z6038,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1392,(R Z7381 u116 116),Z1392,Z1392⟩,Z2430,Z3641⟩,⟨⟨Z679,Z6502,Z679,Z679⟩,⟨(R u65 Z1704 65),(R Z7716 u116 116),(R u65 Z1704 65),(R u65 Z1704 65)⟩,Z2637,Z3886⟩,⟨⟨(R u1 Z814 1),(R Z6830 u68 68),(R u1 Z814 1),(R u1 Z814 1)⟩,(R (R Z1919 u69 69) u102 102),(R u121 Z2949 121),(R (R Z5362 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z5731 u38 38) u102 102),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u7 Z1148 7),Z7064,(R u7 Z1148 7),(R u7 Z1148 7)⟩,Z2256,Z3375⟩,⟨⟨(R u76 Z470 76),Z6150,(R u76 Z470 76),(R u76 Z470 76)⟩,⟨(R u29 Z1557 29),Z7498,(R u29 Z1557 29),(R u29 Z1557 29)⟩,Z2461,Z3710⟩,⟨⟨Z702,Z6614,Z702,Z702⟩,⟨Z1762,(R Z7753 u28 28),Z1762,Z1762⟩,(R u20 Z2675 20),(R (R Z5002 u38 38) u102 102)⟩,⟨⟨(R u20 Z877 20),(R Z6856 u68 68),(R u20 Z877 20),(R u20 Z877 20)⟩,(R u71 Z2016 71),(R u126 (R u121 Z2997 121) 126),(R (R Z5401 u26 26) u90 90)⟩⟩,⟨⟨⟨(R (R Z297 u69 69) u102 102),Z5817,(R (R Z297 u69 69) u102 102),(R (R Z297 u69 69) u102 102)⟩,⟨(R u120 Z1212 120),(R Z7213 u116 116),(R u120 Z1212 120),(R u120 Z1212 120)⟩,Z2323,Z3430⟩,⟨⟨(R u76 Z575 76),Z6258,(R u76 Z575 76),(R u76 Z575 76)⟩,⟨Z1604,Z7579,Z1604,Z1604⟩,(R Z2504 u128 128),Z3784⟩,⟨⟨(R u71 Z740 71),(R (R Z6729 u68 68) u116 116),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1821,(R Z7801 u116 116),Z1821,Z1821⟩,Z2825,(R (R (R (R Z5197 u26 26) u38 38) u90 90) u102 102)⟩,⟨⟨(R (R Z968 u67 67) u84 84),Z6885,(R (R Z968 u67 67) u84 84),(R (R Z968 u67 67) u84 84)⟩,(R u120 Z2073 120),(R u121 Z3057 121),(R (R Z5458 u38 38) u102 102)⟩⟩,⟨⟨⟨(R u7 Z337 7),(R Z5970 u68 68),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R Z1364 u28 28),Z7298,(R Z1364 u28 28),(R Z1364 u28 28)⟩,(R u62 Z2360 62),Z3521⟩,⟨⟨(R u29 Z609 29),Z6374,(R u29 Z609 29),(R u29 Z609 29)⟩,⟨(R Z1656 u128 128),(R Z7603 u116 116),(R Z1656 u128 128),(R Z1656 u128 128)⟩,Z2576,Z3860⟩,⟨⟨Z788,(R Z6793 u68 68),Z788,Z788⟩,Z1837,(R u117 Z2863 117),(R (R Z5320 u26 26) u90 90)⟩,⟨⟨(R (R Z1046 u5 5) u53 53),Z6919,(R (R Z1046 u5 5) u53 53),(R (R Z1046 u5 5) u53 53)⟩,Z2136,(R u126 Z3206 126),(R (R Z5606 u38 38) u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z5696,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R Z1126 u118 118),(R Z6992 u28 28),(R Z1126 u118 118),(R Z1126 u118 118)⟩,(R u43 Z2207 43),Z3326⟩,⟨⟨(R u65 Z421 65),Z6070,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u76 Z1439 76),Z7408,(R u76 Z1439 76),(R u76 Z1439 76)⟩,Z2441,Z3651⟩,⟨⟨Z684,(R Z6526 u116 116),Z684,Z684⟩,⟨(R Z1734 u38 38),(R Z7730 u116 116),(R Z1734 u38 38),(R Z1734 u38 38)⟩,Z2656,(R (R (R (R Z4941 u26 26) u38 38) u90 90) u102 102)⟩,⟨⟨(R u1 Z827 1),(R (R Z6837 u68 68) u116 116),(R u1 Z827 1),(R u1 Z827 1)⟩,(R u7 Z1986 7),(R u121 Z2955 121),(R (R (R (R Z5367 u26 26) u38 38) u90 90) u102 102)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z5738 u38 38) u102 102),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u71 Z1163 71),Z7075,(R u71 Z1163 71),(R u71 Z1163 71)⟩,(R u76 Z2281 76),Z3385⟩,⟨⟨(R u76 Z481 76),Z6190,(R u76 Z481 76),(R u76 Z481 76)⟩,⟨(R u29 Z1566 29),Z7518,(R u29 Z1566 29),(R u29 Z1566 29)⟩,(R Z2477 u64 64),Z3716⟩,⟨⟨(R u7 Z710 7),(R Z6646 u116 116),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u43 Z1773 43),Z7772,(R u43 Z1773 43),(R u43 Z1773 43)⟩,(R u20 Z2682 20),(R (R Z5011 u38 38) u102 102)⟩,⟨⟨(R (R Z912 u84 84) u90 90),(R Z6864 u68 68),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,(R u71 Z2022 71),(R u57 (R u43 Z3021 43) 57),(R (R Z5407 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u7 Z316 7),Z5838,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u120 Z1224 120),Z7244,(R u120 Z1224 120),(R u120 Z1224 120)⟩,Z2334,Z3446⟩,⟨⟨(R u76 Z582 76),Z6298,(R u76 Z582 76),(R u76 Z582 76)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z7586 u116 116),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,(R u57 Z2509 57),Z3818⟩,⟨⟨(R u71 Z748 71),(R Z6737 u68 68),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1825,(R Z7813 u116 116),Z1825,Z1825⟩,(R (R Z2848 u53 53) u56 56),(R (R Z5207 u26 26) u90 90)⟩,⟨⟨(R u20 Z974 20),Z6889,(R u20 Z974 20),(R u20 Z974 20)⟩,(R Z2078 u102 102),(R Z3092 u64 64),Z5488⟩⟩,⟨⟨⟨(R u7 Z341 7),(R (R Z5990 u28 28) u68 68),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1373,Z7311,Z1373,Z1373⟩,(R u126 Z2380 126),Z3575⟩,⟨⟨Z632,Z6390,Z632,Z632⟩,⟨(R u1 Z1663 1),Z7619,(R u1 Z1663 1),(R u1 Z1663 1)⟩,Z2586,Z3864⟩,⟨⟨(R u76 Z795 76),(R Z6803 u68 68),(R u76 Z795 76),(R u76 Z795 76)⟩,Z1849,Z2869,(R (R (R (R Z5341 u26 26) u38 38) u90 90) u102 102)⟩,⟨⟨Z1076,Z6927,Z1076,Z1076⟩,Z2162,Z3228,Z5632⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z5707,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u7 Z1132 7),(R Z7029 u116 116),(R u7 Z1132 7),(R u7 Z1132 7)⟩,Z2242,Z3341⟩,⟨⟨(R u65 Z428 65),(R Z6094 u116 116),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R (R (R u29 Z1470 29) u30 30) u61 61),(R Z7421 u116 116),(R (R (R u29 Z1470 29) u30 30) u61 61),(R (R (R u29 Z1470 29) u30 30) u61 61)⟩,(R Z2450 u107 107),Z3670⟩,⟨⟨Z691,(R Z6550 u28 28),Z691,Z691⟩,⟨Z1746,(R Z7742 u28 28),Z1746,Z1746⟩,(R Z2660 u116 116),Z4953⟩,⟨⟨(R u65 Z847 65),(R (R Z6842 u28 28) u68 68),(R u65 Z847 65),(R u65 Z847 65)⟩,(R u7 Z1993 7),(R u121 Z2962 121),(R (R Z5374 u26 26) u90 90)⟩⟩,⟨⟨⟨(R (R Z269 u5 5) u38 38),(R (R Z5752 u38 38) u102 102),(R (R Z269 u5 5) u38 38),(R (R Z269 u5 5) u38 38)⟩,⟨(R u71 Z1171 71),(R Z7097 u28 28),(R u71 Z1171 71),(R u71 Z1171 71)⟩,(R u76 Z2286 76),Z3412⟩,⟨⟨(R u43 Z512 43),Z6218,(R u43 Z512 43),(R u43 Z512 43)⟩,⟨Z1588,Z7533,Z1588,Z1588⟩,Z2485,Z3756⟩,⟨⟨(R u7 Z719 7),(R Z6694 u116 116),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R (R Z1813 u67 67) u107 107),(R Z7780 u116 116),(R (R Z1813 u67 67) u107 107),(R (R Z1813 u67 67) u107 107)⟩,(R u117 Z2758 117),Z5040⟩,⟨⟨(R (R Z916 u84 84) u90 90),(R Z6870 u68 68),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,(R Z2052 u38 38),(R u57 Z3031 57),Z5433⟩⟩,⟨⟨⟨(R u71 Z322 71),Z5846,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u121 Z1276 121),Z7262,(R u121 Z1276 121),(R u121 Z1276 121)⟩,(R Z2344 u125 125),Z3471⟩,⟨⟨(R u76 Z591 76),Z6330,(R u76 Z591 76),(R u76 Z591 76)⟩,⟨Z1637,(R Z7591 u28 28),Z1637,Z1637⟩,(R u121 Z2542 121),Z3825⟩,⟨⟨Z758,(R (R Z6762 u68 68) u116 116),Z758,Z758⟩,⟨Z1829,(R Z7828 u116 116),Z1829,Z1829⟩,(R u120 (R u117 Z2854 117) 120),(R (R Z5258 u38 38) u102 102)⟩,⟨⟨(R u20 Z982 20),Z6893,(R u20 Z982 20),(R u20 Z982 20)⟩,(R u57 (R u43 Z2095 43) 57),Z3107,Z5498⟩⟩,⟨⟨⟨(R u71 Z363 71),(R Z6006 u68 68),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1379,(R Z7353 u28 28),Z1379,Z1379⟩,(R u126 Z2393 126),Z3591⟩,⟨⟨(R (R Z649 u69 69) u93 93),(R Z6410 u28 28),(R (R Z649 u69 69) u93 93),(R (R Z649 u69 69) u93 93)⟩,⟨(R u1 Z1672 1),(R Z7630 u116 116),(R u1 Z1672 1),(R u1 Z1672 1)⟩,(R Z2611 u118 118),Z3875⟩,⟨⟨Z799,(R Z6809 u68 68),Z799,Z799⟩,(R (R Z1868 u68 68) u116 116),(R (R u120 (R Z2928 u118 118) 120) u128 128),(R (R Z5350 u26 26) u90 90)⟩,⟨⟨Z1088,Z6937,Z1088,Z1088⟩,Z2177,(R (R Z3234 u61 61) u64 64),Z5646⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z5665,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1107,Z6960,Z1107,Z1107⟩,Z2187,(R (R Z3260 u125 125) u128 128)⟩,⟨⟨(R Z386 u68 68),(R (R Z6022 u68 68) u116 116),(R Z386 u68 68),(R Z386 u68 68)⟩,⟨Z1389,Z7367,Z1389,Z1389⟩,(R u43 Z2407 43),Z3619⟩,⟨⟨Z654,Z6478,Z654,Z654⟩,⟨(R u65 Z1698 65),(R (R Z7695 u28 28) u116 116),(R u65 Z1698 65),(R u65 Z1698 65)⟩,Z2623,Z3882⟩,⟨⟨Z804,(R Z6817 u68 68),Z804,Z804⟩,(R (R Z1897 u5 5) u53 53),(R u57 Z2945 57),(R (R Z5357 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z5715 u38 38) u102 102),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u7 Z1143 7),Z7059,(R u7 Z1143 7),(R u7 Z1143 7)⟩,(R u43 Z2248 43),Z3359⟩,⟨⟨(R (R Z461 u12 12) u26 26),Z6122,(R (R Z461 u12 12) u26 26),(R (R Z461 u12 12) u26 26)⟩,⟨Z1553,(R Z7481 u116 116),Z1553,Z1553⟩,Z2455,Z3696⟩,⟨⟨Z699,(R Z6594 u116 116),Z699,Z699⟩,⟨(R Z1759 u102 102),(R Z7749 u28 28),(R Z1759 u102 102),(R Z1759 u102 102)⟩,Z2665,Z4984⟩,⟨⟨(R u65 Z856 65),(R Z6851 u68 68),(R u65 Z856 65),(R u65 Z856 65)⟩,(R u71 Z2010 71),(R u62 (R u57 Z2971 57) 62),(R (R Z5381 u26 26) u90 90)⟩⟩,⟨⟨⟨(R Z294 u69 69),Z5774,(R Z294 u69 69),(R Z294 u69 69)⟩,⟨(R u20 Z1187 20),Z7185,(R u20 Z1187 20),(R u20 Z1187 20)⟩,Z2310,Z3425⟩,⟨⟨Z531,Z6238,Z531,Z531⟩,⟨(R Z1601 u93 93),(R Z7564 u116 116),(R Z1601 u93 93),(R Z1601 u93 93)⟩,Z2498,Z3776⟩,⟨⟨(R u71 Z733 71),(R Z6718 u68 68),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1818,(R Z7794 u116 116),Z1818,Z1818⟩,(R (R (R u117 Z2769 117) u118 118) u125 125),(R (R Z5193 u26 26) u90 90)⟩,⟨⟨(R (R Z964 u67 67) u84 84),(R (R Z6881 u68 68) u116 116),(R (R Z964 u67 67) u84 84),(R (R Z964 u67 67) u84 84)⟩,Z2061,(R u121 Z3046 121),Z5442⟩⟩,⟨⟨⟨Z334,(R Z5958 u68 68),Z334,Z334⟩,⟨Z1358,Z7293,Z1358,Z1358⟩,(R u62 Z2351 62),Z3505⟩,⟨⟨(R u76 (R Z597 u68 68) 76),(R Z6362 u28 28),(R u76 (R Z597 u68 68) 76),(R u76 (R Z597 u68 68) 76)⟩,⟨Z1649,(R Z7596 u28 28),Z1649,Z1649⟩,(R u121 (R u117 Z2551 117) 121),Z3854⟩,⟨⟨(R Z783 u12 12),(R Z6780 u68 68),(R Z783 u12 12),(R Z783 u12 12)⟩,⟨Z1834,(R Z7849 u116 116),Z1834,Z1834⟩,(R u120 Z2859 120),(R (R Z5314 u26 26) u90 90)⟩,⟨⟨(R (R u20 Z996 20) u28 28),Z6898,(R (R u20 Z996 20) u28 28),(R (R u20 Z996 20) u28 28)⟩,(R u121 Z2126 121),(R u62 Z3191 62),(R (R Z5598 u38 38) u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z5680,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1116,Z6978,Z1116,Z1116⟩,(R u43 Z2198 43),Z3318⟩,⟨⟨(R u1 Z398 1),Z6042,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1393,(R Z7390 u116 116),Z1393,Z1393⟩,Z2431,Z3642⟩,⟨⟨Z680,Z6506,Z680,Z680⟩,⟨Z1706,Z7719,Z1706,Z1706⟩,Z2651,(R (R Z4921 u26 26) u90 90)⟩,⟨⟨(R u1 Z817 1),(R Z6832 u68 68),(R u1 Z817 1),(R u1 Z817 1)⟩,Z1977,(R u121 Z2951 121),(R (R (R (R Z5363 u26 26) u38 38) u90 90) u102 102)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z5732 u38 38) u102 102),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u7 Z1149 7),Z7069,(R u7 Z1149 7),(R u7 Z1149 7)⟩,Z2259,Z3376⟩,⟨⟨Z473,(R Z6162 u116 116),Z473,Z473⟩,⟨Z1558,(R Z7499 u116 116),Z1558,Z1558⟩,Z2463,Z3712⟩,⟨⟨Z704,(R Z6622 u116 116),Z704,Z704⟩,⟨(R Z1763 u102 102),(R (R Z7761 u28 28) u116 116),(R Z1763 u102 102),(R Z1763 u102 102)⟩,(R u20 Z2676 20),(R (R Z5005 u38 38) u102 102)⟩,⟨⟨Z897,(R Z6858 u68 68),Z897,Z897⟩,(R u71 Z2018 71),Z3018,(R (R Z5402 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u7 Z304 7),Z5818,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u120 Z1217 120),(R Z7217 u28 28),(R u120 Z1217 120),(R u120 Z1217 120)⟩,Z2326,Z3441⟩,⟨⟨(R u76 Z576 76),Z6278,(R u76 Z576 76),(R u76 Z576 76)⟩,⟨(R Z1605 u93 93),Z7581,(R Z1605 u93 93),(R Z1605 u93 93)⟩,(R Z2505 u128 128),Z3787⟩,⟨⟨(R u71 Z742 71),(R Z6732 u68 68),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1822,Z7808,Z1822,Z1822⟩,Z2842,(R (R Z5201 u26 26) u90 90)⟩,⟨⟨(R Z969 u67 67),Z6886,(R Z969 u67 67),(R Z969 u67 67)⟩,Z2074,(R u121 Z3059 121),(R (R Z5459 u38 38) u102 102)⟩⟩,⟨⟨⟨(R u7 Z338 7),(R Z5974 u68 68),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R Z1366 u28 28),Z7300,(R Z1366 u28 28),(R Z1366 u28 28)⟩,(R u62 Z2364 62),Z3522⟩,⟨⟨(R Z621 u5 5),Z6378,(R Z621 u5 5),(R Z621 u5 5)⟩,⟨(R Z1657 u128 128),Z7614,(R Z1657 u128 128),(R Z1657 u128 128)⟩,Z2581,Z3861⟩,⟨⟨(R u76 Z790 76),(R Z6795 u68 68),(R u76 Z790 76),(R u76 Z790 76)⟩,Z1838,(R u117 Z2864 117),(R (R Z5321 u26 26) u90 90)⟩,⟨⟨(R u117 Z1053 117),(R Z6922 u28 28),(R u117 Z1053 117),(R u117 Z1053 117)⟩,Z2151,(R u126 Z3209 126),(R (R Z5607 u38 38) u102 102)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u69 69),Z5697,(R (R (R u65 Z34 65) u67 67) u69 69),(R (R (R u65 Z34 65) u67 67) u69 69)⟩,⟨(R Z1127 u118 118),(R Z6998 u28 28),(R Z1127 u118 118),(R Z1127 u118 118)⟩,(R u43 Z2209 43),Z3333⟩,⟨⟨(R u65 Z422 65),Z6078,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R (R Z1442 u84 84) u90 90),Z7412,(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,Z2443,Z3661⟩,⟨⟨Z685,(R Z6534 u28 28),Z685,Z685⟩,⟨(R Z1735 u38 38),(R Z7737 u28 28),(R Z1735 u38 38),(R Z1735 u38 38)⟩,Z2657,(R (R Z4946 u26 26) u90 90)⟩,⟨⟨(R u65 Z840 65),(R (R Z6839 u28 28) u68 68),(R u65 Z840 65),(R u65 Z840 65)⟩,(R u7 Z1987 7),(R u121 Z2956 121),(R (R (R (R Z5368 u26 26) u38 38) u90 90) u102 102)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z5741 u38 38) u102 102),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u71 Z1165 71),Z7077,(R u71 Z1165 71),(R u71 Z1165 71)⟩,Z2282,Z3386⟩,⟨⟨Z484,(R Z6194 u28 28),Z484,Z484⟩,⟨Z1584,(R Z7520 u116 116),Z1584,Z1584⟩,(R Z2480 u64 64),Z3719⟩,⟨⟨(R u7 Z713 7),Z6674,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u43 Z1779 43),Z7777,(R u43 Z1779 43),(R u43 Z1779 43)⟩,(R u20 Z2686 20),Z5014⟩,⟨⟨(R Z913 u84 84),(R Z6865 u68 68),(R Z913 u84 84),(R Z913 u84 84)⟩,(R u71 Z2023 71),(R u57 Z3022 57),(R (R Z5411 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u7 (R (R Z317 u3 3) u5 5) 7),Z5841,(R u7 (R (R Z317 u3 3) u5 5) 7),(R u7 (R (R Z317 u3 3) u5 5) 7)⟩,⟨(R u120 Z1228 120),(R Z7246 u116 116),(R u120 Z1228 120),(R u120 Z1228 120)⟩,Z2336,Z3449⟩,⟨⟨(R u76 Z584 76),(R Z6310 u28 28),(R u76 Z584 76),(R u76 Z584 76)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R Z7588 u28 28),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,(R u121 Z2535 121),Z3821⟩,⟨⟨(R u71 Z749 71),(R (R Z6746 u68 68) u116 116),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1826,Z7814,Z1826,Z1826⟩,(R Z2850 u56 56),(R (R Z5211 u38 38) u102 102)⟩,⟨⟨(R u20 Z976 20),Z6890,(R u20 Z976 20),(R u20 Z976 20)⟩,Z2083,(R (R Z3093 u28 28) u64 64),Z5492⟩⟩,⟨⟨⟨(R u7 Z342 7),(R Z5994 u68 68),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1375,(R Z7322 u28 28),Z1375,Z1375⟩,(R u126 Z2384 126),Z3577⟩,⟨⟨Z638,(R Z6394 u116 116),Z638,Z638⟩,⟨(R u1 Z1666 1),(R Z7625 u116 116),(R u1 Z1666 1),(R u1 Z1666 1)⟩,Z2596,Z3866⟩,⟨⟨(R u76 Z796 76),(R (R Z6804 u68 68) u116 116),(R u76 Z796 76),(R u76 Z796 76)⟩,Z1855,(R u120 Z2914 120),(R (R Z5342 u26 26) u90 90)⟩,⟨⟨Z1077,Z6928,Z1077,Z1077⟩,Z2164,Z3231,Z5637⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),(R (R Z5709 u38 38) u102 102),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u7 Z1135 7),(R Z7032 u116 116),(R u7 Z1135 7),(R u7 Z1135 7)⟩,(R u43 Z2243 43),Z3351⟩,⟨⟨(R u65 Z430 65),Z6098,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u126 Z1541 126),(R Z7442 u116 116),(R u126 Z1541 126),(R u126 Z1541 126)⟩,Z2451,Z3689⟩,⟨⟨Z692,(R Z6554 u28 28),Z692,Z692⟩,⟨Z1752,(R Z7743 u28 28),Z1752,Z1752⟩,(R Z2661 u116 116),Z4956⟩,⟨⟨(R u65 Z849 65),(R (R Z6843 u28 28) u68 68),(R u65 Z849 65),(R u65 Z849 65)⟩,(R u7 Z1995 7),(R u121 Z2963 121),(R (R Z5375 u26 26) u90 90)⟩⟩,⟨⟨⟨(R (R Z270 u5 5) u38 38),Z5768,(R (R Z270 u5 5) u38 38),(R (R Z270 u5 5) u38 38)⟩,⟨(R u71 Z1172 71),(R Z7105 u116 116),(R u71 Z1172 71),(R u71 Z1172 71)⟩,(R u76 Z2287 76),Z3413⟩,⟨⟨(R (R Z514 u3 3) u12 12),Z6222,(R (R Z514 u3 3) u12 12),(R (R Z514 u3 3) u12 12)⟩,⟨Z1589,(R Z7537 u116 116),Z1589,Z1589⟩,Z2487,Z3759⟩,⟨⟨(R u7 Z720 7),(R Z6702 u116 116),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R Z1814 u67 67),(R Z7785 u116 116),(R Z1814 u67 67),(R Z1814 u67 67)⟩,(R u117 Z2761 117),Z5041⟩,⟨⟨(R u20 Z926 20),(R Z6874 u68 68),(R u20 Z926 20),(R u20 Z926 20)⟩,(R (R Z2053 u38 38) u56 56),(R u57 (R u43 Z3032 43) 57),Z5436⟩⟩,⟨⟨⟨(R u71 Z330 71),Z5855,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u121 Z1277 121),(R Z7263 u116 116),(R u121 Z1277 121),(R u121 Z1277 121)⟩,(R Z2345 u125 125),Z3472⟩,⟨⟨(R u76 (R Z593 u68 68) 76),Z6338,(R u76 (R Z593 u68 68) 76),(R u76 (R Z593 u68 68) 76)⟩,⟨Z1638,(R Z7592 u28 28),Z1638,Z1638⟩,(R u121 (R u117 Z2544 117) 121),Z3830⟩,⟨⟨Z774,(R Z6764 u68 68),Z774,Z774⟩,⟨Z1830,(R Z7830 u116 116),Z1830,Z1830⟩,(R u120 (R u117 Z2855 117) 120),(R (R Z5261 u38 38) u102 102)⟩,⟨⟨(R u20 Z983 20),Z6894,(R u20 Z983 20),(R u20 Z983 20)⟩,(R u57 (R u43 Z2099 43) 57),(R (R Z3118 u116 116) u128 128),Z5502⟩⟩,⟨⟨⟨(R u71 Z364 71),(R Z6010 u68 68),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1381,(R Z7354 u28 28),Z1381,Z1381⟩,(R Z2396 u102 102),Z3613⟩,⟨⟨(R (R Z650 u69 69) u93 93),Z6434,(R (R Z650 u69 69) u93 93),(R (R Z650 u69 69) u93 93)⟩,⟨(R u65 Z1689 65),Z7631,(R u65 Z1689 65),(R u65 Z1689 65)⟩,(R (R Z2612 u116 116) u118 118),Z3876⟩,⟨⟨Z800,(R Z6811 u68 68),Z800,Z800⟩,(R (R Z1869 u68 68) u116 116),(R (R u120 (R Z2929 u116 116) 120) u128 128),(R (R Z5351 u26 26) u90 90)⟩,⟨⟨Z1095,Z6939,Z1095,Z1095⟩,Z2180,Z3255,Z5652⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u3 3) u5 5),Z5666,(R (R (R u1 Z18 1) u3 3) u5 5),(R (R (R u1 Z18 1) u3 3) u5 5)⟩,⟨Z1108,(R Z6961 u28 28),Z1108,Z1108⟩,Z2188,(R (R Z3261 u125 125) u128 128)⟩,⟨⟨Z387,(R Z6026 u68 68),Z387,Z387⟩,⟨Z1390,(R Z7368 u116 116),Z1390,Z1390⟩,(R u43 Z2413 43),Z3620⟩,⟨⟨Z657,(R Z6486 u116 116),Z657,Z657⟩,⟨(R u65 Z1700 65),Z7701,(R u65 Z1700 65),(R u65 Z1700 65)⟩,Z2632,Z3883⟩,⟨⟨Z808,(R Z6822 u68 68),Z808,Z808⟩,(R u117 Z1911 117),(R u57 Z2946 57),(R (R Z5358 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z5725 u38 38) u102 102),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u7 Z1145 7),Z7061,(R u7 Z1145 7),(R u7 Z1145 7)⟩,(R u43 Z2250 43),Z3372⟩,⟨⟨(R Z462 u12 12),Z6134,(R Z462 u12 12),(R Z462 u12 12)⟩,⟨(R u29 Z1554 29),Z7490,(R u29 Z1554 29),(R u29 Z1554 29)⟩,Z2458,Z3707⟩,⟨⟨Z700,Z6602,Z700,Z700⟩,⟨(R Z1760 u102 102),(R Z7751 u28 28),(R Z1760 u102 102),(R Z1760 u102 102)⟩,Z2668,Z4989⟩,⟨⟨Z859,(R Z6852 u68 68),Z859,Z859⟩,(R u71 Z2012 71),(R u126 (R u121 Z2992 121) 126),(R (R Z5396 u26 26) u90 90)⟩⟩,⟨⟨⟨(R (R Z295 u69 69) u102 102),Z5777,(R (R Z295 u69 69) u102 102),(R (R Z295 u69 69) u102 102)⟩,⟨(R u20 Z1193 20),(R Z7200 u116 116),(R u20 Z1193 20),(R u20 Z1193 20)⟩,(R Z2316 u61 61),Z3427⟩,⟨⟨(R (R Z545 u67 67) u107 107),Z6242,(R (R Z545 u67 67) u107 107),(R (R Z545 u67 67) u107 107)⟩,⟨(R Z1602 u93 93),(R Z7568 u28 28),(R Z1602 u93 93),(R Z1602 u93 93)⟩,(R Z2501 u128 128),Z3778⟩,⟨⟨(R u71 Z736 71),(R Z6720 u68 68),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1819,Z7798,Z1819,Z1819⟩,(R (R (R u117 Z2770 117) u118 118) u125 125),(R (R Z5195 u26 26) u90 90)⟩,⟨⟨(R (R Z966 u67 67) u84 84),(R (R Z6883 u68 68) u116 116),(R (R Z966 u67 67) u84 84),(R (R Z966 u67 67) u84 84)⟩,(R u120 Z2062 120),(R u121 Z3048 121),Z5448⟩⟩,⟨⟨⟨(R u7 Z335 7),(R Z5962 u68 68),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R Z1362 u28 28),Z7294,(R Z1362 u28 28),(R Z1362 u28 28)⟩,(R u62 Z2354 62),Z3508⟩,⟨⟨(R u76 (R Z598 u68 68) 76),Z6366,(R u76 (R Z598 u68 68) 76),(R u76 (R Z598 u68 68) 76)⟩,⟨(R Z1654 u128 128),Z7598,(R Z1654 u128 128),(R Z1654 u128 128)⟩,Z2560,Z3858⟩,⟨⟨(R u76 Z785 76),(R Z6782 u68 68),(R u76 Z785 76),(R u76 Z785 76)⟩,⟨Z1835,(R Z7852 u116 116),Z1835,Z1835⟩,(R u120 Z2860 120),(R (R (R (R Z5316 u26 26) u38 38) u90 90) u102 102)⟩,⟨⟨Z1023,(R Z6899 u116 116),Z1023,Z1023⟩,(R u121 Z2128 121),(R (R u62 (R (R Z3194 u30 30) u61 61) 62) u64 64),(R (R Z5602 u38 38) u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z5691,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z1124 u118 118),Z6988,(R Z1124 u118 118),(R Z1124 u118 118)⟩,(R u43 Z2200 43),Z3319⟩,⟨⟨(R u65 Z415 65),Z6046,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u76 Z1426 76),(R Z7393 u116 116),(R u76 Z1426 76),(R u76 Z1426 76)⟩,Z2435,Z3645⟩,⟨⟨Z682,Z6518,Z682,Z682⟩,⟨Z1712,Z7727,Z1712,Z1712⟩,Z2652,(R (R Z4937 u26 26) u90 90)⟩,⟨⟨(R u1 Z823 1),(R Z6835 u68 68),(R u1 Z823 1),(R u1 Z823 1)⟩,(R u7 Z1981 7),(R u121 Z2952 121),(R (R (R (R Z5365 u26 26) u38 38) u90 90) u102 102)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z5733 u38 38) u102 102),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u71 Z1158 71),(R Z7072 u28 28),(R u71 Z1158 71),(R u71 Z1158 71)⟩,Z2279,Z3380⟩,⟨⟨(R u76 Z477 76),Z6178,(R u76 Z477 76),(R u76 Z477 76)⟩,⟨Z1560,Z7508,Z1560,Z1560⟩,Z2472,Z3713⟩,⟨⟨Z705,Z6634,Z705,Z705⟩,⟨(R Z1764 u102 102),(R Z7763 u28 28),(R Z1764 u102 102),(R Z1764 u102 102)⟩,Z2680,(R (R Z5007 u38 38) u102 102)⟩,⟨⟨Z909,(R Z6859 u68 68),Z909,Z909⟩,(R u71 Z2019 71),(R u57 Z3019 57),(R (R Z5403 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u7 Z305 7),Z5827,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1222,Z7218,Z1222,Z1222⟩,Z2330,Z3443⟩,⟨⟨(R u76 Z578 76),(R Z6286 u116 116),(R u76 Z578 76),(R u76 Z578 76)⟩,⟨Z1606,Z7584,Z1606,Z1606⟩,(R Z2506 u128 128),Z3789⟩,⟨⟨(R u71 Z745 71),(R Z6733 u68 68),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1823,(R Z7810 u116 116),Z1823,Z1823⟩,Z2843,(R (R Z5202 u26 26) u90 90)⟩,⟨⟨(R u20 Z971 20),Z6887,(R u20 Z971 20),(R u20 Z971 20)⟩,(R u120 Z2075 120),(R Z3069 u107 107),Z5467⟩⟩,⟨⟨⟨(R u7 Z339 7),(R Z5978 u68 68),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1369,Z7302,Z1369,Z1369⟩,(R u62 Z2367 62),Z3572⟩,⟨⟨Z626,Z6382,Z626,Z626⟩,⟨(R Z1658 u128 128),Z7615,(R Z1658 u128 128),(R Z1658 u128 128)⟩,Z2582,Z3862⟩,⟨⟨(R u76 Z791 76),(R (R Z6796 u28 28) u68 68),(R u76 Z791 76),(R u76 Z791 76)⟩,Z1845,(R u117 Z2865 117),(R (R Z5322 u26 26) u90 90)⟩,⟨⟨(R u117 Z1056 117),Z6923,(R u117 Z1056 117),(R u117 Z1056 117)⟩,Z2157,(R (R u126 (R (R Z3210 u118 118) u125 125) 126) u128 128),Z5615⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z5700,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z1128 u118 118),Z7005,(R Z1128 u118 118),(R Z1128 u118 118)⟩,(R u43 Z2210 43),Z3337⟩,⟨⟨(R u65 Z424 65),Z6082,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u29 Z1461 29),(R Z7413 u28 28),(R u29 Z1461 29),(R u29 Z1461 29)⟩,(R Z2448 u107 107),Z3663⟩,⟨⟨Z689,(R Z6538 u28 28),Z689,Z689⟩,⟨Z1740,(R (R Z7739 u28 28) u116 116),Z1740,Z1740⟩,Z2658,(R (R Z4947 u26 26) u90 90)⟩,⟨⟨(R u65 Z843 65),(R (R Z6840 u28 28) u68 68),(R u65 Z843 65),(R u65 Z843 65)⟩,(R u7 Z1990 7),(R u121 Z2957 121),(R (R (R (R Z5371 u26 26) u38 38) u90 90) u102 102)⟩⟩,⟨⟨⟨(R (R Z163 u3 3) u12 12),(R (R Z5745 u38 38) u102 102),(R (R Z163 u3 3) u12 12),(R (R Z163 u3 3) u12 12)⟩,⟨(R u71 Z1167 71),Z7078,(R u71 Z1167 71),(R u71 Z1167 71)⟩,(R u76 Z2283 76),Z3388⟩,⟨⟨(R Z491 u90 90),Z6198,(R Z491 u90 90),(R Z491 u90 90)⟩,⟨Z1585,(R Z7522 u28 28),Z1585,Z1585⟩,Z2482,Z3722⟩,⟨⟨(R u7 Z714 7),Z6678,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R Z1788 u3 3),Z7778,(R Z1788 u3 3),(R Z1788 u3 3)⟩,(R Z2687 u56 56),Z5019⟩,⟨⟨(R (R Z914 u84 84) u90 90),(R (R Z6867 u68 68) u116 116),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,Z2030,(R u57 Z3029 57),(R (R Z5417 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u71 Z320 71),Z5842,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R Z1229 u84 84),Z7258,(R Z1229 u84 84),(R Z1229 u84 84)⟩,Z2339,Z3469⟩,⟨⟨(R u76 Z585 76),Z6314,(R u76 Z585 76),(R u76 Z585 76)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R Z7589 u28 28),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,(R u121 (R u117 Z2538 117) 121),Z3823⟩,⟨⟨(R u71 Z751 71),(R Z6759 u68 68),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1827,Z7823,Z1827,Z1827⟩,(R u120 (R u117 Z2852 117) 120),Z5252⟩,⟨⟨(R u20 Z977 20),(R Z6891 u28 28),(R u20 Z977 20),(R u20 Z977 20)⟩,(R u57 (R u43 Z2086 43) 57),(R (R Z3094 u28 28) u64 64),Z5493⟩⟩,⟨⟨⟨(R u7 Z343 7),(R Z5998 u68 68),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1376,Z7328,Z1376,Z1376⟩,(R u126 Z2386 126),Z3579⟩,⟨⟨(R (R Z646 u69 69) u93 93),Z6398,(R (R Z646 u69 69) u93 93),(R (R Z646 u69 69) u93 93)⟩,⟨(R u1 Z1668 1),Z7627,(R u1 Z1668 1),(R u1 Z1668 1)⟩,(R (R Z2607 u116 116) u118 118),Z3868⟩,⟨⟨(R u76 Z797 76),(R Z6807 u68 68),(R u76 Z797 76),(R u76 Z797 76)⟩,(R Z1866 u68 68),(R (R u120 (R (R Z2925 u116 116) u118 118) 120) u128 128),(R (R Z5346 u26 26) u90 90)⟩,⟨⟨Z1079,Z6933,Z1079,Z1079⟩,Z2171,(R (R Z3232 u61 61) u64 64),Z5638⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),(R (R Z5710 u38 38) u102 102),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u7 Z1137 7),(R Z7036 u116 116),(R u7 Z1137 7),(R u7 Z1137 7)⟩,(R u43 Z2244 43),Z3352⟩,⟨⟨(R u65 Z431 65),Z6106,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u126 Z1542 126),(R Z7450 u28 28),(R u126 Z1542 126),(R u126 Z1542 126)⟩,(R Z2452 u107 107),Z3690⟩,⟨⟨Z693,(R Z6558 u28 28),Z693,Z693⟩,⟨Z1753,(R Z7745 u28 28),Z1753,Z1753⟩,(R Z2662 u116 116),Z4959⟩,⟨⟨(R u65 Z851 65),(R (R Z6845 u28 28) u68 68),(R u65 Z851 65),(R u65 Z851 65)⟩,(R u7 Z1996 7),(R (R u121 Z2964 121) u125 125),(R (R Z5376 u26 26) u90 90)⟩⟩,⟨⟨⟨(R (R Z271 u5 5) u38 38),Z5769,(R (R Z271 u5 5) u38 38),(R (R Z271 u5 5) u38 38)⟩,⟨(R u71 Z1174 71),(R Z7126 u116 116),(R u71 Z1174 71),(R u71 Z1174 71)⟩,(R u76 Z2288 76),Z3415⟩,⟨⟨(R u76 Z520 76),(R Z6226 u116 116),(R u76 Z520 76),(R u76 Z520 76)⟩,⟨Z1597,(R Z7550 u116 116),Z1597,Z1597⟩,Z2489,Z3760⟩,⟨⟨(R u7 Z722 7),(R Z6713 u68 68),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R (R Z1815 u67 67) u107 107),(R Z7789 u116 116),(R (R Z1815 u67 67) u107 107),(R (R Z1815 u67 67) u107 107)⟩,(R u117 Z2764 117),Z5042⟩,⟨⟨(R Z943 u3 3),(R (R Z6876 u68 68) u116 116),(R Z943 u3 3),(R Z943 u3 3)⟩,(R (R Z2054 u38 38) u56 56),(R u57 Z3033 57),Z5437⟩⟩,⟨⟨⟨(R u71 Z331 71),Z5856,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R (R Z1282 u90 90) u93 93),(R Z7276 u116 116),(R (R Z1282 u90 90) u93 93),(R (R Z1282 u90 90) u93 93)⟩,(R Z2346 u125 125),Z3475⟩,⟨⟨(R u76 (R Z594 u68 68) 76),(R Z6342 u116 116),(R u76 (R Z594 u68 68) 76),(R u76 (R Z594 u68 68) 76)⟩,⟨Z1640,(R Z7593 u28 28),Z1640,Z1640⟩,(R u121 Z2547 121),Z3833⟩,⟨⟨(R Z779 u12 12),(R (R Z6769 u28 28) u68 68),(R Z779 u12 12),(R Z779 u12 12)⟩,⟨Z1831,Z7831,Z1831,Z1831⟩,(R u120 Z2856 120),(R (R Z5263 u38 38) u102 102)⟩,⟨⟨(R u20 Z986 20),Z6895,(R u20 Z986 20),(R u20 Z986 20)⟩,(R u121 Z2115 121),(R (R Z3119 u116 116) u128 128),Z5508⟩⟩,⟨⟨⟨(R u71 Z368 71),(R Z6014 u68 68),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1384,(R Z7355 u28 28),Z1384,Z1384⟩,Z2401,Z3614⟩,⟨⟨(R (R Z651 u69 69) u93 93),(R Z6442 u116 116),(R (R Z651 u69 69) u93 93),(R (R Z651 u69 69) u93 93)⟩,⟨(R u65 Z1692 65),Z7639,(R u65 Z1692 65),(R u65 Z1692 65)⟩,Z2613,Z3877⟩,⟨⟨(R u76 Z801 76),(R Z6813 u68 68),(R u76 Z801 76),(R u76 Z801 76)⟩,(R (R Z1870 u68 68) u116 116),(R (R u120 (R (R Z2930 u116 116) u118 118) 120) u128 128),(R (R (R (R Z5352 u26 26) u38 38) u90 90) u102 102)⟩,⟨⟨Z1103,Z6941,Z1103,Z1103⟩,Z2183,Z3257,(R (R Z5657 u38 38) u102 102)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p22312 ok22312)
