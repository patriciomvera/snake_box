import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H1_R1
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
private def s10040 : Store4 := (node (node (node (node (node (lf 286725) (lf 1728691) (lf 15301804132) (lf 286725)) (node (lf 11476967587) (lf 3490133) (lf 11476967587) (lf 11476967587)) (node (lf 12953559227) (lf 12214255656) (lf 12953559227) (lf 12953559227)) (node (lf 1576312102422429726) (lf 8053932084) (lf 1576312102422429726) (lf 1576312102422429726))) (node (node (lf 319495) (lf 1007707) (lf 1103473179177041956) (lf 319495)) (node (lf 2751782949) (lf 3441003) (lf 2751782949) (lf 2751782949)) (node (lf 55530505183301) (lf 983080) (lf 55530505183301) (lf 55530505183301)) (node (lf 13134604257418382426148) (lf 12482936890) (lf 13134604257418382426148) (lf 13134604257418382426148))) (node (node (lf 1140957193) (lf 3260675) (lf 16443572292) (lf 1140957193)) (node (lf 1564839) (lf 3391869) (lf 1564839) (lf 1564839)) (node (lf 44535388872717) (lf 125355869110316) (lf 44535388872717) (lf 44535388872717)) (node (lf 1941613) (lf 983112) (lf 1941613) (lf 1941613))) (node (node (lf 85231410240267290920763402) (lf 3522869) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 1387172460461588500) (lf 837755299711893532) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 14698569875) (lf 112156629106740) (lf 14698569875) (lf 14698569875)) (node (lf 909393) (lf 7114326100) (lf 909393) (lf 909393)))) (node (node (node (lf 1335429) (lf 958549) (lf 1103472077786349576) (lf 1335429)) (node (lf 55528357437477) (lf 3211615) (lf 55528357437477) (lf 55528357437477)) (node (lf 12953559197) (lf 5637734440) (lf 12953559197) (lf 12953559197)) (node (lf 1585320401457250336) (lf 12214403126) (lf 1585320401457250336) (lf 1585320401457250336))) (node (node (lf 106507) (lf 1007725) (lf 1103512761596231716) (lf 106507)) (node (lf 58827831877675) (lf 3391859) (lf 58827831877675) (lf 58827831877675)) (node (lf 98531217785703672605851654) (lf 11543150636) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1892455) (lf 12483117114) (lf 1892455) (lf 1892455))) (node (node (lf 5435957257) (lf 3227913) (lf 134706148212846) (lf 5435957257)) (node (lf 1466419) (lf 3506557) (lf 1466419) (lf 1466419)) (node (lf 129757137707210) (lf 100060390408244) (lf 129757137707210) (lf 129757137707210)) (node (lf 7315742765) (lf 981896876067078220) (lf 7315742765) (lf 7315742765))) (node (node (lf 8117414157133615939732) (lf 3350935) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 9076653869361651925142) (lf 112160655638556) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1531287650685190164) (lf 6443139124) (lf 1531287650685190164) (lf 1531287650685190164)) (node (lf 974899) (lf 983124) (lf 974899) (lf 974899)))) (node (node (node (lf 872488965) (lf 8121147447) (lf 134699301863432) (lf 872488965)) (node (lf 94569074278532) (lf 3514795) (lf 94569074278532) (lf 94569074278532)) (node (lf 12953575611) (lf 13690830888) (lf 12953575611) (lf 12953575611)) (node (lf 7181475939) (lf 12214501430) (lf 7181475939) (lf 7181475939))) (node (node (lf 1155085) (lf 2007261) (lf 134705745051690) (lf 1155085)) (node (lf 3020251173) (lf 3424633) (lf 3020251173) (lf 3020251173)) (node (lf 44535120437257) (lf 918828887621337132) (lf 44535120437257) (lf 44535120437257)) (node (lf 128108608413863) (lf 119859653066816) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 46732801122323) (lf 3162407) (lf 46732801122323) (lf 46732801122323)) (node (lf 3557187603) (lf 125351439925259) (lf 3557187603) (lf 3557187603)) (node (lf 53331750395977) (lf 100062001020980) (lf 53331750395977) (lf 53331750395977)) (node (lf 7315693645) (lf 1026932872340865100) (lf 7315693645) (lf 7315693645))) (node (node (lf 2214846491) (lf 3227975) (lf 2214846491) (lf 2214846491)) (node (lf 1531963) (lf 10469965852) (lf 1531963) (lf 1531963)) (node (lf 9224371956933029675162) (lf 1035947767908483124) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 811091) (lf 14630600794) (lf 811091) (lf 811091)))) (node (node (node (lf 10000375941) (lf 206716307161204) (lf 1103490769752735756) (lf 10000375941)) (node (lf 1368103) (lf 3506533) (lf 1368103) (lf 1368103)) (node (lf 5033730115) (lf 14630469672) (lf 5033730115) (lf 5033730115)) (node (lf 15369789603) (lf 12214681654) (lf 15369789603) (lf 15369789603))) (node (node (lf 112710479093893) (lf 9445858999802391134396) (lf 134705074077790) (lf 112710479093893)) (node (lf 8707709974640019669132) (lf 3539321) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 14631403723) (lf 11543412780) (lf 14631403723) (lf 14631403723)) (node (lf 1908966) (lf 12885884992) (lf 1908966) (lf 1908966))) (node (node (lf 1499287) (lf 3391797) (lf 1499287) (lf 1499287)) (node (lf 12550824083) (lf 85769020833820) (lf 12550824083) (lf 12550824083)) (node (lf 1728595) (lf 119852807815220) (lf 1728595) (lf 1728595)) (node (lf 15906676909) (lf 13691076684) (lf 15906676909) (lf 15906676909))) (node (node (lf 1335331) (lf 3490125) (lf 1335331) (lf 1335331)) (node (lf 9224227824150620029098) (lf 94566053412904) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 14832853197) (lf 8053850164) (lf 14832853197) (lf 14832853197)) (node (lf 2023669) (lf 868448) (lf 2023669) (lf 2023669))))) (node (node (node (node (lf 548869) (lf 9224480056518695862450) (lf 15436021862) (lf 548869)) (node (lf 12013838499) (lf 3539285) (lf 12013838499) (lf 12013838499)) (node (lf 12685107373) (lf 102261695397928) (lf 12685107373) (lf 12685107373)) (node (lf 53332689952801) (lf 868404) (lf 53332689952801) (lf 53332689952801))) (node (node (lf 581639) (lf 1007675) (lf 1103490771363348516) (lf 581639)) (node (lf 2751782921) (lf 3457387) (lf 2751782921) (lf 2751782921)) (node (lf 55531042054213) (lf 918828887084269612) (lf 55531042054213) (lf 55531042054213)) (node (lf 9003074085041039229092) (lf 119859250413626) (lf 9003074085041039229092) (lf 9003074085041039229092))) (node (node (lf 2214731789) (lf 3318163) (lf 134706147213380) (lf 2214731789)) (node (lf 4362444841) (lf 3416479) (lf 4362444841) (lf 4362444841)) (node (lf 12249124497688531386436) (lf 94566053920812) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 893035) (lf 112156629172300) (lf 893035) (lf 893035))) (node (node (lf 102814874558611) (lf 3359031) (lf 102814874558611) (lf 102814874558611)) (node (lf 1499191) (lf 102265050841116) (lf 1499191) (lf 1499191)) (node (lf 1531287650685304900) (lf 112157300195380) (lf 1531287650685304900) (lf 1531287650685304900)) (node (lf 1007735) (lf 125351439925332) (lf 1007735) (lf 1007735)))) (node (node (node (lf 1597573) (lf 958517) (lf 1103473177297993736) (lf 1597573)) (node (lf 55528894308389) (lf 3408225) (lf 55528894308389) (lf 55528894308389)) (node (lf 12684992669) (lf 125351037042728) (lf 12684992669) (lf 12684992669)) (node (lf 193520556703776) (lf 918834386655871030) (lf 193520556703776) (lf 193520556703776))) (node (node (lf 221195) (lf 208915397509228) (lf 134701315031078) (lf 221195)) (node (lf 12550774955) (lf 3252619) (lf 12550774955) (lf 12550774955)) (node (lf 15436669122) (lf 100067101294636) (lf 15436669122) (lf 15436669122)) (node (lf 13208400242012121219110) (lf 12483231802) (lf 13208400242012121219110) (lf 13208400242012121219110))) (node (node (lf 1812111379) (lf 3195149) (lf 111056043720772) (lf 1812111379)) (node (lf 3691421747) (lf 3539325) (lf 3691421747) (lf 3691421747)) (node (lf 1062970472097464460) (lf 918834384642424884) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 893029) (lf 1026932871938179148) (lf 893029) (lf 893029))) (node (node (lf 8117414157133615939724) (lf 3547567) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 9076626847213796245654) (lf 119857237147676) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1827015) (lf 8053751860) (lf 1827015) (lf 1827015)) (node (lf 1007715) (lf 1026940568922259546) (lf 1007715) (lf 1007715)))) (node (node (node (lf 4630585349) (lf 7986798647) (lf 134705744773128) (lf 4630585349)) (node (lf 125355869642914) (lf 3391845) (lf 125355869642914) (lf 125355869642914)) (node (lf 869299194305118368) (lf 125351037141032) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 7181492323) (lf 119858981978166) (lf 7181492323) (lf 7181492323))) (node (node (lf 80999653353768227677749252) (lf 2007229) (lf 16443179076) (lf 80999653353768227677749252)) (node (lf 95119232770189) (lf 3449251) (lf 95119232770189) (lf 95119232770189)) (node (lf 1663051) (lf 918828889097732140) (lf 1663051) (lf 1663051)) (node (lf 131407143297191) (lf 12885688384) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 46732801187861) (lf 3211559) (lf 46732801187861) (lf 46732801187861)) (node (lf 3959873587) (lf 868363) (lf 3959873587) (lf 3959873587)) (node (lf 5436448841) (lf 100062672109620) (lf 5436448841) (lf 5436448841)) (node (lf 7315693613) (lf 125358016593996) (lf 7315693613) (lf 7315693613))) (node (node (lf 6375612447) (lf 3293511) (lf 6375612447) (lf 6375612447)) (node (lf 11585104751532957909034) (lf 1026915279751708712) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 9224371956933029609626) (lf 119853881704500) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 811059) (lf 14630715482) (lf 811059) (lf 811059)))) (node (node (node (lf 11074117765) (lf 206716307161204) (lf 134705744805900) (lf 11074117765)) (node (lf 56628540153895) (lf 3408231) (lf 56628540153895) (lf 56628540153895)) (node (lf 13624729795) (lf 125352379449384) (lf 13624729795) (lf 13624729795)) (node (lf 1876069) (lf 12214796342) (lf 1876069) (lf 1876069))) (node (node (lf 112711552835717) (lf 2105536) (lf 16443572408) (lf 112711552835717)) (node (lf 1062952877763625100) (lf 3187075) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 14631395522) (lf 119858310889516) (lf 14631395522) (lf 14631395522)) (node (lf 1908964) (lf 112158239719496) (lf 1908964) (lf 1908964))) (node (node (lf 1319049) (lf 3424565) (lf 1319049) (lf 1319049)) (node (lf 1387172460461703204) (lf 10469310492) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 6107603027) (lf 6443040820) (lf 6107603027) (lf 6107603027)) (node (lf 15906480301) (lf 13691191372) (lf 15906480301) (lf 15906480301))) (node (node (lf 2617548835) (lf 3391829) (lf 2617548835) (lf 2617548835)) (node (lf 9224227824150620029082) (lf 11543085096) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 14832853149) (lf 786484) (lf 14832853149) (lf 14832853149)) (node (lf 2007267) (lf 983136) (lf 2007267) (lf 2007267))))) (node (node (node (node (lf 548899) (lf 991349) (lf 983146) (lf 548899)) (node (lf 1351717) (lf 3391835) (lf 1351717) (lf 1351717)) (node (lf 12685107357) (lf 105560230330408) (lf 12685107357) (lf 12685107357)) (node (lf 193520556818512) (lf 983092) (lf 193520556818512) (lf 193520556818512))) (node (node (lf 9740205138888510980100) (lf 2056411) (lf 134701180911652) (lf 9740205138888510980100)) (node (lf 2751766537) (lf 3285391) (lf 2751766537) (lf 2751766537)) (node (lf 55531042086981) (lf 94565113954348) (lf 55531042086981) (lf 55531042086981)) (node (lf 1099008066820260004) (lf 1026922976736215098) (lf 1099008066820260004) (lf 1099008066820260004))) (node (node (lf 5435957261) (lf 3178761) (lf 134705745281094) (lf 5435957261)) (node (lf 532525) (lf 3441021) (lf 532525) (lf 532525)) (node (lf 12249124497688531386380) (lf 11543593004) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 7315742821) (lf 112157300260940) (lf 7315742821) (lf 7315742821))) (node (node (lf 120409073885339) (lf 3359035) (lf 120409073885339) (lf 120409073885339)) (node (lf 11437512784544503578662) (lf 864776897476165660) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 1531287650685304852) (lf 112158239719476) (lf 1531287650685304852) (lf 1531287650685304852)) (node (lf 974947) (lf 15301640276) (lf 974947) (lf 974947)))) (node (node (node (lf 106663500726404) (lf 2007269) (lf 134699301765128) (lf 106663500726404)) (node (lf 55528894341157) (lf 3440993) (lf 55528894341157) (lf 55528894341157)) (node (lf 35738356244535) (lf 112155823800360) (lf 35738356244535) (lf 35738356244535)) (node (lf 1859683) (lf 112162400469046) (lf 1859683) (lf 1859683))) (node (node (lf 352267) (lf 2105533) (lf 134701315129382) (lf 352267)) (node (lf 102815948431523) (lf 3375481) (lf 102815948431523) (lf 102815948431523)) (node (lf 44535120453701) (lf 837764095804915756) (lf 44535120453701) (lf 44535120453701)) (node (lf 131407277777095) (lf 105560230494272) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 1220629) (lf 3244301) (lf 1220629) (lf 1220629)) (node (lf 3959857203) (lf 3383707) (lf 3959857203) (lf 3959857203)) (node (lf 129757137707148) (lf 100061195714612) (lf 129757137707148) (lf 129757137707148)) (node (lf 893005) (lf 112157300359244) (lf 893005) (lf 893005))) (node (node (lf 8117414155484147122316) (lf 3227973) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 9076653868811560468630) (lf 125354795368476) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1794139) (lf 688180) (lf 1794139) (lf 1794139)) (node (lf 1007699) (lf 125358956118106) (lf 1007699) (lf 1007699)))) (node (node (node (lf 4630618117) (lf 2023607) (lf 1103512759717183496) (lf 4630618117)) (node (lf 125355399856260) (lf 3424613) (lf 125355399856260) (lf 125355399856260)) (node (lf 1153027620231119008) (lf 7114227752) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 15504023779) (lf 12214599734) (lf 15504023779) (lf 15504023779))) (node (node (lf 81000834017446539126980612) (lf 1941725) (lf 134703463465030) (lf 81000834017446539126980612)) (node (lf 1062952877763674276) (lf 3473785) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 58829174317131) (lf 918828890037256236) (lf 58829174317131) (lf 58829174317131)) (node (lf 9076870068535266394310) (lf 125357211287616) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 46732801122309) (lf 3309863) (lf 46732801122309) (lf 46732801122309)) (node (lf 12550856883) (lf 983047) (lf 12550856883) (lf 12550856883)) (node (lf 6510223437) (lf 12214255668) (lf 6510223437) (lf 6510223437)) (node (lf 7315497005) (lf 1035940071595622476) (lf 7315497005) (lf 7315497005))) (node (node (lf 1318945) (lf 3342663) (lf 1318945) (lf 1318945)) (node (lf 11585104749883086422042) (lf 1035922479140667432) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 9224362949183415074970) (lf 119854821228596) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 679987) (lf 125351439925344) (lf 679987) (lf 679987)))) (node (node (node (lf 11074183301) (lf 25233924212) (lf 1103512759985618956) (lf 11074183301)) (node (lf 10846928731713944436742) (lf 3457383) (lf 10846928731713944436742) (lf 10846928731713944436742)) (node (lf 46734412128323) (lf 15301640232) (lf 46734412128323) (lf 46734412128323)) (node (lf 59930162274341) (lf 918836585679126586) (lf 59930162274341) (lf 59930162274341))) (node (node (lf 112711552966797) (lf 3187075) (lf 134703462531140) (lf 112711552966797)) (node (lf 1400999) (lf 3219847) (lf 1400999) (lf 1400999)) (node (lf 59928551710789) (lf 11543511084) (lf 59928551710789) (lf 59928551710789)) (node (lf 109412288176133265261609034) (lf 8053850184) (lf 109412288176133265261609034) (lf 109412288176133265261609034))) (node (node (lf 1515657) (lf 3473717) (lf 1515657) (lf 1515657)) (node (lf 1387172460461703188) (lf 774704904928591900) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 1794259) (lf 8053653556) (lf 1794259) (lf 1794259)) (node (lf 7449960551) (lf 14630469716) (lf 7449960551) (lf 7449960551))) (node (node (lf 6644080675) (lf 3424597) (lf 6644080675) (lf 6644080675)) (node (lf 9224227824150619963546) (lf 8053489704) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 14832738461) (lf 125352379449396) (lf 14832738461) (lf 14832738461)) (node (lf 2023651) (lf 125352379498596) (lf 2023651) (lf 2023651))))) (node (node (node (node (lf 77978150488493595035746308) (lf 958565) (lf 1103458883646619656) (lf 77978150488493595035746308)) (node (lf 29140078370853) (lf 3490139) (lf 29140078370853) (lf 29140078370853)) (node (lf 12953559213) (lf 112155286896680) (lf 12953559213) (lf 12953559213)) (node (lf 193520556818464) (lf 837769594302578742) (lf 193520556818464) (lf 193520556818464))) (node (node (lf 79791760605864921497911300) (lf 2056379) (lf 134705745002532) (lf 79791760605864921497911300)) (node (lf 1400875) (lf 3482023) (lf 1400875) (lf 1400875)) (node (lf 97926681079912863791333380) (lf 94566053478444) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1099008067021611172) (lf 125356808634426) (lf 1099008067021611172) (lf 1099008067021611172))) (node (node (lf 139273) (lf 3211529) (lf 16443572304) (lf 139273)) (node (lf 532521) (lf 3473789) (lf 532521) (lf 532521)) (node (lf 12249124497688531337228) (lf 11543707692) (lf 12249124497688531337228) (lf 12249124497688531337228)) (node (lf 7315742797) (lf 13690896460) (lf 7315742797) (lf 7315742797))) (node (node (lf 18143888236565) (lf 3391803) (lf 18143888236565) (lf 18143888236565)) (node (lf 9076653869361651925158) (lf 918820093004709916) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 12544308434414017740820) (lf 13690830900) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 974931) (lf 868436) (lf 974931) (lf 974931)))) (node (node (node (lf 1089541) (lf 8121147495) (lf 1103490769484300296) (lf 1089541)) (node (lf 125905692565637) (lf 3490145) (lf 125905692565637) (lf 125905692565637)) (node (lf 106115691405495) (lf 1026932871938015272) (lf 106115691405495) (lf 106115691405495)) (node (lf 6913040483) (lf 100062672355382) (lf 6913040483) (lf 6913040483))) (node (node (lf 614411) (lf 2007277) (lf 134705745018918) (lf 614411)) (node (lf 1417261) (lf 3408249) (lf 1417261) (lf 1417261)) (node (lf 44535120453641) (lf 864785693569187884) (lf 44535120453641) (lf 44535120453641)) (node (lf 131407277777063) (lf 12885590080) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 29139004465171) (lf 3277083) (lf 29139004465171) (lf 29139004465171)) (node (lf 3557187619) (lf 125351439925255) (lf 3557187619) (lf 3557187619)) (node (lf 5436465223) (lf 981884780365135924) (lf 5436465223) (lf 5436465223)) (node (lf 892973) (lf 112158239883340) (lf 892973) (lf 892973))) (node (node (lf 8117414157133615890572) (lf 3162439) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 12953526455) (lf 10469851164) (lf 12953526455) (lf 12953526455)) (node (lf 12765696388194831515674) (lf 119853210615860) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 1007667) (lf 119854821359706) (lf 1007667) (lf 1007667)))) (node (node (node (lf 4630814725) (lf 206716307161204) (lf 1103473177566429196) (lf 4630814725)) (node (lf 125355869642884) (lf 3457381) (lf 125355869642884) (lf 125355869642884)) (node (lf 4765294659) (lf 688168) (lf 4765294659) (lf 4765294659)) (node (lf 15369789635) (lf 125356540198966) (lf 15369789635) (lf 15369789635))) (node (node (lf 95118293049477) (lf 1941693) (lf 16443179088) (lf 95118293049477)) (node (lf 1062952877763674252) (lf 3506553) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 58829979623499) (lf 94565114216492) (lf 58829979623499) (lf 58829979623499)) (node (lf 15638249700) (lf 12885770304) (lf 15638249700) (lf 15638249700))) (node (node (lf 12282159251) (lf 3326247) (lf 12282159251) (lf 12282159251)) (node (lf 12550824099) (lf 983051) (lf 12550824099) (lf 12550824099)) (node (lf 6510223433) (lf 12482723892) (lf 6510223433) (lf 6510223433)) (node (lf 15906676941) (lf 112158239965260) (lf 15906676941) (lf 15906676941))) (node (node (lf 12953329821) (lf 3457357) (lf 12953329821) (lf 12953329821)) (node (lf 105015911211163) (lf 94565113888808) (lf 105015911211163) (lf 105015911211163)) (node (lf 9224371956382669815962) (lf 14630469684) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 111830139851395718072385586) (lf 15301640288) (lf 111830139851395718072385586) (lf 111830139851395718072385586)))) (node (node (node (lf 73735) (lf 1007723) (lf 134702523744288) (lf 73735)) (node (lf 10847144904496058220550) (lf 3359083) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 46734412161093) (lf 868392) (lf 46734412161093) (lf 46734412161093)) (node (lf 13134604257418382426180) (lf 102261695610938) (lf 13134604257418382426180) (lf 13134604257418382426180))) (node (node (lf 112161729912964) (lf 3195139) (lf 16442327108) (lf 112161729912964)) (node (lf 1564843) (lf 3375485) (lf 1564843) (lf 1564843)) (node (lf 59928820162629) (lf 1026915281094344748) (lf 59928820162629) (lf 59928820162629)) (node (lf 109412288167125515646877738) (lf 868424) (lf 109412288167125515646877738) (lf 109412288167125515646877738))) (node (node (lf 1269787) (lf 3506485) (lf 1269787) (lf 1269787)) (node (lf 11363716796102272647188) (lf 819740901202378780) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 14698569923) (lf 981896874993221684) (lf 14698569923) (lf 14698569923)) (node (lf 1958118) (lf 125351037239380) (lf 1958118) (lf 1958118))) (node (node (lf 11208532131) (lf 3473749) (lf 11208532131) (lf 11208532131)) (node (lf 9224218816401005428890) (lf 426024) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 1826911) (lf 15301640244) (lf 1826911) (lf 1826911)) (node (lf 1859763) (lf 15301689444) (lf 1859763) (lf 1859763))))))
set_option maxRecDepth 524288 in
private def p10040 : Prog := (q (q (ReplayFast.packedGroup 6 0x7bc0f4821880170414005847d02fa075c07c808300720074036400b80ca01840be81d7001600e409d4061842e018c03040918386119a030c1d7020a03e4158809101ae0182072c0cb04220392031c199032e018a10bc1110476085a1b9c221043e0dca1b1c20508d103660ea836280c7041406c800d00c600a206cc0d701b2003215cc20b08990a76110821f07dd052e15c829c827704ec0a5418582aa06121ebc1c309290cd61eb81c703920cd21ebc34303aa0f5a199c1c30665011e10a80468943021c06d4217841a075c10b416f80be05ba24fc22107e11276026807500d10a9602682a48937021c2354499842211ea241c2210905125e12f82ee892b073c1a24493890a01a2248c1d701f10cce0e681cf0665123e1088398800b0a4c15781f3000912360f4825c89170d140e983fe858702341614489811a022c17c4487817a0182242c04d08ad0b0e10582c288b7082c1f2829506710a6622d8298842f089c10b448382b60b320fbc0cb03ed12060448292852b023414a4249849205a223fc08b05f511f60ff80288407085410142cd84120b32094c12901e511ae06580da81cf05ec08280e688c3118411543238392071c19142c3858608aa07dc10101aa043c07d425f80a600fe01f846a82cf097c1308281045607b40b3447b84160862160c2c102d10a5610f8191038a0a540d04129819604a2081c227020511e60dc80fc852f017c14b4477839611a223ac0cb01bd07de0fb82a888d7055c157825904aa11aa239c129043511c6160816688df113c070446d840a08241b54277843e071413b446b82ca07d406e4277832209da1fec1cb07f911a6146821a853f08441aa4283843e0e0a001c1cb000505c60bd8170840305f4141409d838602720b9c17b053d05c6032817281cf01940b8820101fd011e06a80e68007022c0d04001808e00040014467839e0cda183c12502460c1a232c1d1033d094e0ad81628043094c01042c5858a062a231c2b50435118613080e0879f06440e281a0837306ec0dc819501f10a0e0ed803d029904a6157800584b2036a000c005000204a211bc105046d097612e80da80df042c037423782f60194034423582f608e2001c003013d01ee03d809e842f04141e7412b820204aa01fc1e703d20a0a00cc237046a01ac0348019007d03b60768216813b07740c9809c88bf042c0ed803d016d096e105825a88bb0b140c3445b8502058a22cc0dd04c20ae40ab42a7809a0a9a12ec23f04b9115e06580dc84b7096c0bb4455855e09640bb445384220c4e1028218861b06440d042a7840a08940d18281054d0c260ad816485070594124c0dd04c20a0a101c1950405009e11181a6804b0adc0794011802200941248026859b0b040b142cb8442069a164c313061a048418442c7851a03ca162c28f044904ae08780d500c101be0be803d00dd046e08d812a8587032c13080da85830a0411241f184aa08740cf81f102c50af6032806c857708540744277834a09dc0de42b382f601940b842ab85020adc0ab42a9855e055a153c26502ca079c0ab42a38332065c006429f80ca05740b84103820608e214ec22b03c6055a14bc0cd01e90a460ad816e84eb007404a412982520aa400f4045841a025201ac1db029500560228015028200d2041c083012109ae08b8128837f072c0d34185844a0a3c0c240ed84f2089205fc15b023e058a011c21501d9000e01180028053089c05f4027805209d200fc01f004d009600f8024837b087c0df409d843e06f2010c021013900d601480348253008c0944033805200ca04fc021013d085e0aa821681bf082c06f40dd84160372070c20b01c105a6104816882cf08240b341658412059206dc20b01b505be110816e81eb088c07a41638412058a0cfc207033d068610381a0834f0b0c0d3426184d60982147c291051d0a1e148828685030a441404279852209e213bc2a70545092e153829c84830a9c13b423f854e0a5a116c2cd053d01c615e807084570b2c1154225859208aa0d3c2c104550696163822a83470b1411540078482001a038c23f000d00ae038802a82ef082c1254175841a068a07dc22701f505c6112817082e708940b94115844a05d207ec20d034d03e610681a480cf089c07e4061844e03e2025c22502ed00ae015804b00ce0182089c115045a044a154c093048909d6008803483ef0b0c15481f684db0aac136426984d209d2059c01b01660ac604080908493092412642678586099a152c07700d1086610c828d84560abc16182c0850b014c1f3427b851a061a139c2c30509099615982b084ab0b0c13d42518416033406e424b819a036a124c2ab0491090e1668264847b0af4125400384a2095411e8243048a09cc001802684e30aac1384003800604a2137c08b0651093e152824e81d70304075409785760942049c2bb04dd00260498009012d0afe15f822a88a30164075428b841e055a12cc2c304b10626115818905160b02131c2cd04c50a2e161828a889b037412dc22b089a096a13ec2b304f9113e159825a851b0ac4159828c8107020c04080fe817f03ec05f80ff844e03fa14ac22b052a113615982c4879f05f411c4293840a08640d082af043b0b0c149421b840a0872079c2050422086a069c22301a604340794217839a050a0abc205042d054e0a98157079d) (q (ReplayFast.packedGroup 6 0x5ee1f580dd0791039e11380e6804f082c0134175840e05d2086c22304b502b6086832c806f01641b1400d82f608dc0568075006e061c0bf800c83bb07441e2416380a609220b0c16103da058a0edc1cd03b906760e181cd07a903a610f831e816f07fc0fe80e8803702d400d80b6831f087c1ff406b821600f40be806a82df014c22c403182fa00c20b3c46b010a02ea05cc10b0171058616681e70625037609280dd03ca079c14c846482bf06742394031821600f4018806d026605ba05cc1db007a02e2082c21f077d039e0828234815b041415e400d81ce0acc056800c828b028420540d38162034a06dc21d04b2036c00140bb821600f40ed80ba81bb07440a24061831e018204ac16701ba07bc0fa8470801b05840af800c8037006c04a412f8416014c2304001825e000210ac45502ad04ae09582ff011302241374213832a007a101c1c306c507de0e682e88327072c0c941f1840a009c1ab41eb8642031c1dc41dd83860f120eac19f06fd074e132821a83930b8c1d0825f075506860e181a10705071e0e1838283430b84029839e833f0f9412f82ec820f041c05d401d841600720aec22102b9059e1048166828b04940a24199833606da0cbc1cf03450306060848682d3014c0b440eb8806077420240e981d603a2062c1cd0189064e045820b034a08ac11f826101b606820c4c189061e0b240c4811f0615062618382c882eb068c0f5819e82e707440e383fe82e3078c1b1401f83b203e2009c0130262007a024c14f025a09aa00fc049003d0106043837e80230104008415180a60ae2068c21f03860c4a027c0d1009e037207dc41301f6111a0a5c131088103ee097844481b707cc06d40f580ca03ea002c1cb000902a606680a901e903fe07f80d2828b07c415441438116001208ac1d902e9033e06780dc81fb075c07e408d86360bf404682f881af021c044837c800b00140f280d6800b00140ab41138416050a076c1cd01d9043e029845681ff029c05a4031807a00c207bc20905810166111821f075100d602c803501820aea061c08702ed026e0a8818a806b0854228403182fa00d200cc21f07cd002e005801907fe030c00c800b006208141bf8341003a021c18e403183920d0200cc0190062030c04d80d5068a0234094839881370e0c018c09b0186006406a80c9006203dc1954031838a00c204dc329003203541aa80c30422026c17f40f7838a03da06bc48d0341006606180d70032059419e40d780320dea04dc191038a1202014c14503410066061800b0032026c06b8029010600e407f834507320b0c1c140ff807208140c880ff052a114c1aa40ff8676056c07f4029820a00a207fc2050652050c19540d7838a122a04dc00b013500660618205003200e423b4019818608140058019068a122c0a583828033030c06b810500ca03fc053817b040a087c0e281a304ee09f4099811502e205640bf80188187002c20080c3068d00a603280288187030c0b9820702760e14046822b04c201dc235839b021e03bc08940c3868e0ee4061832082e7074c0e2834282cb081c0e9814a82bb081c234414b811a00720a2c23f08c5050e10881f68257023423f8328818b0554162409b86da116c1f340698386122a018c08d04ba0c32011c1930426077404d81aa8033059424e845c801700641c28031020a008c032800b003211b40bd817302fe0a0c199836d00d20a0c22e403186f60066005802302e605fc00c83fb0276082c199810500ca05ec112827907b605540c4807500d6057401881150266051200cc023003205cc0bf800b018a041403280fb04160ccc0bd812b0286087c22e806980ea0a9c0344143820a019407d817b091e0e6406582a508b104ae10583c707ce087c0d1844f02aa06241c8807509250316011806500160ccc00c80fb04160fe410f81a7055e03cc1ca401984160314095800b004605cc09d820d020a089c0bd823b047201940bf833507b6055400c81888277087c202412b818a0fea00cc07500310316011817302fe0414032817b01ae031401f804d00d201d413d821a81b3087c0d340c58766031419e40d7867203141d74061856a092c0d5402581960ae2011c00b00c2036401180d7004a0d941ae836b06ea04ec1c0402580c2002c01180d701b20dcc2368143004a0b1c1a7402581b20dcc236814b004a0b1c1a4402582b6047c0958253026e0a04012835282970364163834a82870184005802301b20dcc236828d01e60d3206bc36106b60d441bc836901ae0dba030c0230016018209dc15b026e04ae08f815102c6050c120827e81ef087c24c40d7823e018e10880d680c3018c07b833507e60f6c03083c081ef0ccc01c849907261264241838d023e0e2206bc2ab04a5018e03183e9007212641c8406380c607540e3833680c70f140e483308047008c005836d08da03641b980d5044e08940d38287055e035c031837481af041406b805f0051018e1af8359023e0a2c166806306e1036619180d90649035e1488367026e0e0a030c11f0905008e00580610045020e077808280470fa406a810501ae02f401480d501ee016401140d7866a082c14e8225050e035407f805f07e60a441ed81370809020e09580bd008f043c023406180160182031c159041a080a030c20b066611a401cc21f093d00760a5826101b6) (ReplayFast.packedGroup 6 0x1d41d3804d046e0f9405f808e802700141bf401183ee069a007c08b01b500260778034800308340dd80e7000201740008231041a08bc055843b086e002421a81ad0866046c0b5814900b610e400c8183083d002621b80ab025a10ca000c20d000200240dd8446801302ac10681bb02950006000822f0466083403d8009003601e4007806903520184208840b03c202c404f400f80c2083400781bb0825003e10680a301490006000807b041a002405780b300c2003c051842d082e10ac0a081310021003e03d80b301020114007820d001202bc0098068800301ec0598081008a003c1068009015e01a4030800100271044203840d03c200540a08413082a00a40d6840e800308bc118814d041a00040c4843e800306a40f08013088210ac2218001035a10f2009c1a9002609141238093047a012400a841b083a06b420c407b80c201fc03481a90132025c208840b03c201ec058c413082a095c0d68269081e0124206409780c2083404b80a5837610ba04bc06900c201fc04c81a9041a01ec04b82450376111c0098440813306a403084090842109400081e10846109c0d6842880ff01fc20480a3084101fe052814480d308340db844703c2077c2244061841a08cc117809901ca06dc05e8413088e02c403f8427016a029403482f505e60784030407f841a08cc117807f01ad02c610680af0012109c058843081cb03940d881b301cf111c0f0844881cb03940d780fb0155039610681fb03f206ec0da40d78036002205dc005072e010405cc12906fd02b6032808e81570f040c383be814f01940334095840a069c114821f003a0e0a046c085034e071c0bb80fe807b003401e8114810f023410d4071839e021a016c21b055e081401c81a6804300840168070811f0c641f9821b055e087404783ed06ee022c1e783f0811f0fcc10d82af04b2023c04a808508d60dda04ac08f06320fcc10d82af04b200341bb849b014d023e1c9831907e6086c1578259015602541bb800d07ba097c17582010676020c04740ab8762031c18c40a786760f74100825f05d5025604283f304360abc12c837702ee020c1d1408f81860e8a01ec491036d00be026803c805b0b4c16b802d03a60a82016c21f05ae0814017802d038606f40f28218811b0abc10282ca810f021c08640898416065c043846e80630954139803080db014c044404182560c74020834080cf0404055811100cd00c60ad8030807b05f4085803d017201b405382968113082404a4061841e01841454069811a01a406b8489064d01a618d80d7067d00ee07e800c805304b4126826d04e2045c02481270352066200fc1d9011e00ec0834005815a01dc0568005003e066c037845f0176020413a401f81ca066c0348191033600a4044801e81cb03941c1400581ce001401b40e7806e02140e5829f052606441c140ad815a071407340ad8706072c05640e582ca0d1206ec2af01a3081c0df4005810a0012000c0a3000102860e681848003053c0004037814200340688037011603741ec8191038a00a206ec08b02e603740c8802881bb03741f340d1801a0f4c0c7817306c502b60a1830105b603e418b40a1801a0dfc1b380dd06d900de18b80dd0621007e17d831d02ca0bfa00cc0a10159003600c8195003e00dc199800c803300640828037866600da00cc0e503b6071c0ce825f041e073406882e6801b0d8c0f181ef043e0a0c00c800d02c60bba072c171021d00360ab82af062603940068018821f0c4c10f8283092e006201bc00b006d04160ec847881ff070c0e6839c81f308440b740e7843e0d8a031c1c300c5039610281a7043e0f62069c1c307f901f60a9807c815b0f7c08f83ca8143048409183c280fb0eec0aa83bc80c707341c54007800e061c1cc400780c602b400383830422055c1578259055a098c13380a1065e126c1824063815a001c1c1821102ae0abc12c800b0056126c03180ad000e0e0c1088157055e0964015849b05b1018e087831480a30b9412f83ac80570b7412f8336800f001c05682110706032c22c828505dd001e056821102ae0abc12c800702ce0e0a003c0ad031a08440ab82af04b2034c133810b000e076401583c5070604a40dc8085045203fc07c839d01ce0f22015c1cd0422079c1088157055e0954056838309320584006c11f0209001e056818d0422055c157825901a6001c1e2800d070607041e683d10422055c15b828f055e099c08580cb0252057c042806301fe075a006c0ad000e0f141088157055e0964069815c800f02b41088157055e0874132800707ea0f840e8812502e9001e0c680ad03ba08440ab82af04b2034c072838303a20b3c1688229038208440ab82b7051e0abc139826704b2042c094845700a2015404280ff074a00340bd815b00c6044c08e813f027a01f4003818b0522093c01541e780320c4a0eec0ad0422055c157825901a60e0c0dcc211037105761c183cd07a208440ab82b7051e12640ae822303af05ec006839c8373055c15b828f08f6016401c800d07f1063605683b681f3056c089818d01f100c6184804d006105be065816e81cf076410680e681fb075c0dc80fc81a712141c140ad843e070c22940a188d6034c050849b0159034e17b80d3060503960ee83e281b3070c06c40a188d6028407240e78476039a0c3c21f0405))) (q (ReplayFast.packedGroup 5 0x1400180830416003400880170426000200bc02f032600a2008c00f01b20a6c011803880070044016802f001e00440008207034a08fc0c88005000600a2008c005006e0044007802f004a0054023820b034e0afc11681a3089e0a6c071805302a204bc036804f019e07cc0f48085002e084c00f802b007200c404e81ab018e04640104025802a0094023c1c3001d00960178037000a004402980248017002c0038005005e00a4044803f807e0052022c0cb00190096012800c807b009c2414037806a00dc0568066806f080401b800f003a0054013803c8083055400c403d826e00f42254023804600a201fc00500a6004201ec16d027100ee025808e8027033406580128003000420040398002100a01bc00100f900d600081ea80630004075402f800204ea016c00101a500ae00082d480530004190401f80020ee200ec00107b5006e00083aa803300041fd401580020fa2009c001070d004600082f0801f0004202400d80020e6a003c001068d00161c28001800200540c38005010a123c1c18157055e096400e812901c20e3c031805304020b7a000c00701060002003c00d001e000410d82af0026016412c8205000e069c0ed801f01b20e7c0bb80850426000400d800e801b00a4007800104360abc006801304be016412c8205002200fc0d381a102ee030c0428019003e084c00dc03d054603bc02b80b680230814008400d800203bc10d82af001e081400d8039005a00ac01c800c805b000408480d50182011a00dc001001e03d402c821b055e081400d802b87ae069a00dc0f500b2003610d82af04b20814100808d0019004e0e381f08003003c11d801503b2006c009821b055e081401681a702f2000402c401b802a071c01581c300360142015c0c70051006e0e681c304020f6200cc20501b200aa00ac21b055e0964014820507ae0052009c21b00260aba00ac1a703de087c1a284a10505004e00680850129003e009800f03a9004e009800f0061004e00783ff03860dfc0178013043603d400a82ae8027003c1bf802f072e004c07982af04b2099c00d8019014e0e9a00dc00f006e021400d402f805e00a2018c08f07fe070c043402f801e031c1da402981d2080c18f400f8052086c157800f01d20342014c21b0706087c06e4027823e02aa00dc0b9072d00660bb8251010a00ba000c0010205001e04881a6800b00ec0028006802b009c1d34005800a02ea009c397008204a2002c015002600140cf4015802600141cb821b055e096400a807707ca01bc0358031009a023c1288065074d005605583f704360adc14782af04aa0964108803707a6021404d821508ea) (q (ReplayFast.packedGroup 2 0x3c4001803f0011000e00380370036001c10580470402005400c801d0082000c0074009808e016401a82b90192002400940078016001c01480710035000e11182bf0486068c13e81a5048200f401380c5014203dc0b480ed028e0b34039804302fe0154099813503020564144803b047a017c05480328003) (ReplayFast.packedGroup 1 0xa001c0008003039100061058047005e08ac1308035010601140058003007e037c0428000800f))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok10040 : (runProg 5 (evenMask 217) (s10040,get4 s10040 0) p10040).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H1_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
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
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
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
  have Z2949 := (m.upC 56 1 [57, 58] (by decide))
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z4677 := (m.poolC true [49, 52] [2] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4729 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  intro h24 h28 h30 h46 h52 h56 h63 h64 h76 h84 h87 h90 h98 h107 h108 h117 h120 h127
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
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
  have u103 := (R u87 (R u71 Z332 71) 87)
  have u12 := (R u76 Z546 76)
  have u23 := (R u87 Z1129 87)
  have u88 := (R u24 Z1182 24)
  have u43 := (R u107 Z2189 107)
  have u44 := (R u108 Z2242 108)
  have u106 := (R u108 (R u107 (R u76 Z2272 76) 107) 108)
  have u112 := (R u108 (R u107 (R u76 Z2275 76) 107) 108)
  have u100 := (R u108 (R u107 (R u76 Z2277 76) 107) 108)
  have u124 := (R u108 (R u107 (R u76 Z2278 76) 107) 108)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u104 := (R (R (R (R (R Z2081 u72 72) u100 100) u103 103) u112 112) u120 120)
  have good : Claims4 f s10040 := ⟨⟨⟨⟨⟨(R u1 Z6 1),(R u121 Z2963 121),(R (R (R Z5862 u63 63) u124 124) u127 127),(R u1 Z6 1)⟩,⟨(R u65 Z843 65),Z3713,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u126 Z1530 126),(R (R (R Z5101 u63 63) u84 84) u127 127),(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨(R (R Z2427 u43 43) u63 63),(R (R (R Z5413 u90 90) u117 117) u124 124),(R (R Z2427 u43 43) u63 63),(R (R Z2427 u43 43) u63 63)⟩⟩,⟨⟨(R u7 (R u1 Z100 1) 7),(R u62 (R u57 Z3130 57) 62),Z6350,(R u7 (R u1 Z100 1) 7)⟩,⟨(R u24 Z971 24),Z3805,(R u24 Z971 24),(R u24 Z971 24)⟩,⟨Z1724,(R (R (R (R Z5192 u63 63) u84 84) u124 124) u127 127),Z1724,Z1724⟩,⟨(R Z2582 u52 52),(R (R (R Z5550 u63 63) u106 106) u127 127),(R Z2582 u52 52),(R Z2582 u52 52)⟩⟩,⟨⟨(R u7 Z335 7),Z3323,(R (R Z6622 u52 52) u98 98),(R u7 Z335 7)⟩,⟨(R u87 (R u71 Z1172 71) 87),Z3874,(R u87 (R u71 Z1172 71) 87),(R u87 (R u71 Z1172 71) 87)⟩,⟨Z1937,(R (R Z5302 u63 63) u127 127),Z1937,Z1937⟩,⟨Z2772,(R (R (R (R Z5707 u63 63) u100 100) u124 124) u127 127),Z2772,Z2772⟩⟩,⟨⟨Z620,Z3570,Z620,Z620⟩,⟨(R (R Z1314 u28 28) u30 30),(R Z4975 u117 117),(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,⟨(R u121 Z2128 121),(R (R Z5366 u90 90) u112 112),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u56 (R u24 Z2888 24) 56),(R (R (R Z5770 u106 106) u112 112) u117 117),(R u56 (R u24 Z2888 24) 56),(R u56 (R u24 Z2888 24) 56)⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),(R u62 (R u57 Z2971 57) 62),Z5974,(R u65 Z22 65)⟩,⟨Z877,Z3752,Z877,Z877⟩,⟨(R u126 Z1542 126),(R (R (R Z5128 u84 84) u100 100) u106 106),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨(R (R Z2478 u46 46) u64 64),(R (R (R Z5453 u63 63) u100 100) u127 127),(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R u62 Z3181 62),Z6398,(R u7 (R u1 Z195 1) 7)⟩,⟨Z1032,Z3835,Z1032,Z1032⟩,⟨Z1788,(R (R (R Z5207 u63 63) u90 90) u127 127),Z1788,Z1788⟩,⟨Z2613,(R (R (R Z5583 u63 63) u117 117) u127 127),Z2613,Z2613⟩⟩,⟨⟨(R u7 Z341 7),Z3353,(R Z6710 u52 52),(R u7 Z341 7)⟩,⟨Z1235,Z3878,Z1235,Z1235⟩,⟨(R (R Z1971 u98 98) u104 104),(R (R Z5315 u90 90) u100 100),(R (R Z1971 u98 98) u104 104),(R (R Z1971 u98 98) u104 104)⟩,⟨(R u62 Z2781 62),(R Z5728 u117 117),(R u62 Z2781 62),(R u62 Z2781 62)⟩⟩,⟨⟨Z701,Z3613,Z701,Z701⟩,⟨Z1390,(R (R Z5011 u63 63) u127 127),Z1390,Z1390⟩,⟨(R (R Z2162 u44 44) u46 46),(R (R (R Z5375 u90 90) u106 106) u112 112),(R (R Z2162 u44 44) u46 46),(R (R Z2162 u44 44) u46 46)⟩,⟨(R u57 Z2941 57),(R (R (R (R Z5788 u63 63) u106 106) u124 124) u127 127),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R u57 Z3022 57),(R Z6010 u104 104),(R u1 Z36 1)⟩,⟨(R (R Z911 u84 84) u90 90),Z3763,(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R u87 Z1581 87),(R (R (R Z5147 u63 63) u84 84) u127 127),(R u87 Z1581 87),(R u87 Z1581 87)⟩,⟨(R u57 Z2512 57),(R (R (R Z5472 u63 63) u106 106) u127 127),(R u57 Z2512 57),(R u57 Z2512 57)⟩⟩,⟨⟨Z247,(R u126 Z3205 126),(R Z6486 u52 52),Z247⟩,⟨(R u24 Z1077 24),Z3860,(R u24 Z1077 24),(R u24 Z1077 24)⟩,⟨Z1831,(R Z5258 u106 106),Z1831,Z1831⟩,⟨Z2649,(R (R Z5631 u63 63) u127 127),Z2649,Z2649⟩⟩,⟨⟨Z450,Z3498,Z450,Z450⟩,⟨(R u57 Z1245 57),(R Z4679 u117 117),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z2041,(R (R Z5320 u90 90) u112 112),Z2041,Z2041⟩,⟨(R u62 Z2789 62),(R Z5739 u117 117),(R u62 Z2789 62),(R u62 Z2789 62)⟩⟩,⟨⟨(R u7 Z707 7),Z3645,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1447,(R (R (R Z5056 u63 63) u124 124) u127 127),Z1447,Z1447⟩,⟨Z2344,(R Z5392 u90 90),Z2344,Z2344⟩,⟨(R u57 Z2945 57),(R (R (R Z5834 u63 63) u117 117) u127 127),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R (R Z3093 u28 28) u52 52) u64 64),Z6074,(R u65 Z66 65)⟩,⟨Z917,Z3782,Z917,Z917⟩,⟨(R u1 Z1666 1),(R (R (R Z5171 u63 63) u84 84) u127 127),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u121 Z2542 121),(R (R (R Z5505 u63 63) u117 117) u127 127),(R u121 Z2542 121),(R u121 Z2542 121)⟩⟩,⟨⟨Z291,(R u126 Z3210 126),(R Z6558 u28 28),Z291⟩,⟨Z1127,Z3864,Z1127,Z1127⟩,⟨(R (R (R Z1921 u69 69) u103 103) u117 117),(R (R (R Z5276 u63 63) u106 106) u127 127),(R (R (R Z1921 u69 69) u103 103) u117 117),(R (R (R Z1921 u69 69) u103 103) u117 117)⟩,⟨(R (R (R (R Z2717 u84 84) u100 100) u120 120) u124 124),(R (R (R Z5652 u63 63) u124 124) u127 127),(R (R (R (R Z2717 u84 84) u100 100) u120 120) u124 124),(R (R (R (R Z2717 u84 84) u100 100) u120 120) u124 124)⟩⟩,⟨⟨(R u107 (R u76 Z529 76) 107),Z3564,(R u107 (R u76 Z529 76) 107),(R u107 (R u76 Z529 76) 107)⟩,⟨(R u121 Z1280 121),(R (R Z4917 u84 84) u117 117),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2083,(R (R Z5355 u90 90) u100 100),Z2083,Z2083⟩,⟨(R u126 Z2816 126),(R (R (R Z5749 u63 63) u117 117) u127 127),(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨Z811,Z3677,Z811,Z811⟩,⟨Z1495,(R (R Z5071 u84 84) u124 124),Z1495,Z1495⟩,⟨(R u126 Z2382 126),(R (R (R Z5401 u90 90) u112 112) u124 124),(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨(R u121 Z2949 121),(R (R (R (R Z5849 u63 63) u112 112) u117 117) u127 127),(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),(R u121 Z2964 121),(R (R (R Z5868 u63 63) u124 124) u127 127),(R u1 Z7 1)⟩,⟨(R u65 Z845 65),Z3715,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u126 Z1535 126),(R (R Z5111 u84 84) u117 117),(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨Z2463,(R (R (R (R Z5414 u63 63) u90 90) u117 117) u127 127),Z2463,Z2463⟩⟩,⟨⟨(R u7 (R u1 Z101 1) 7),(R u62 (R u57 Z3131 57) 62),Z6374,(R u7 (R u1 Z101 1) 7)⟩,⟨(R u24 Z976 24),Z3806,(R u24 Z976 24),(R u24 Z976 24)⟩,⟨Z1726,(R Z5197 u90 90),Z1726,Z1726⟩,⟨Z2608,(R (R Z5565 u63 63) u127 127),Z2608,Z2608⟩⟩,⟨⟨(R u7 Z336 7),Z3326,(R Z6626 u98 98),(R u7 Z336 7)⟩,⟨(R u24 Z1193 24),Z3875,(R u24 Z1193 24),(R u24 Z1193 24)⟩,⟨(R Z1945 u46 46),(R (R Z5308 u117 117) u124 124),(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨(R u62 (R u56 Z2774 56) 62),(R (R Z5710 u106 106) u112 112),(R u62 (R u56 Z2774 56) 62),(R u62 (R u56 Z2774 56) 62)⟩⟩,⟨⟨Z631,Z3572,Z631,Z631⟩,⟨Z1341,(R (R Z4978 u63 63) u127 127),Z1341,Z1341⟩,⟨(R (R Z2157 u44 44) u46 46),(R (R Z5369 u90 90) u117 117),(R (R Z2157 u44 44) u46 46),(R (R Z2157 u44 44) u46 46)⟩,⟨(R u57 Z2938 57),(R (R Z5775 u106 106) u117 117),(R u57 Z2938 57),(R u57 Z2938 57)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R u62 (R u57 Z2972 57) 62),Z5978,(R u65 Z23 65)⟩,⟨Z879,Z3759,Z879,Z879⟩,⟨(R u126 Z1546 126),(R (R Z5132 u84 84) u100 100),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R (R (R Z2480 u44 44) u46 46) u64 64),(R Z5460 u117 117),(R (R (R Z2480 u44 44) u46 46) u64 64),(R (R (R Z2480 u44 44) u46 46) u64 64)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R (R u62 (R (R Z3194 u30 30) u46 46) 62) u64 64),(R Z6418 u98 98),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u87 Z1051 87),Z3854,(R u87 Z1051 87),(R u87 Z1051 87)⟩,⟨(R (R (R Z1814 u67 67) u100 100) u103 103),(R (R Z5221 u63 63) u127 127),(R (R (R Z1814 u67 67) u100 100) u103 103),(R (R (R Z1814 u67 67) u100 100) u103 103)⟩,⟨(R Z2635 u52 52),(R (R (R Z5586 u63 63) u124 124) u127 127),(R Z2635 u52 52),(R Z2635 u52 52)⟩⟩,⟨⟨(R u1 Z392 1),Z3373,(R (R Z7803 u98 98) u104 104),(R u1 Z392 1)⟩,⟨(R u57 Z1239 57),Z3879,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R Z1975 u98 98),(R Z5316 u90 90),(R Z1975 u98 98),(R Z1975 u98 98)⟩,⟨(R u62 (R u56 Z2783 56) 62),(R Z5732 u112 112),(R u62 (R u56 Z2783 56) 62),(R u62 (R u56 Z2783 56) 62)⟩⟩,⟨⟨Z702,Z3620,Z702,Z702⟩,⟨Z1391,(R (R Z5035 u63 63) u127 127),Z1391,Z1391⟩,⟨(R u108 (R u107 Z2220 107) 108),(R (R (R Z5380 u90 90) u106 106) u124 124),(R u108 (R u107 Z2220 107) 108),(R u108 (R u107 Z2220 107) 108)⟩,⟨(R u57 Z2942 57),(R Z5824 u117 117),(R u57 Z2942 57),(R u57 Z2942 57)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u57 Z3033 57),(R Z6022 u52 52),(R u1 Z39 1)⟩,⟨(R (R Z912 u84 84) u90 90),Z3776,(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨(R Z1653 u88 88),(R (R Z5151 u84 84) u106 106),(R Z1653 u88 88),(R Z1653 u88 88)⟩,⟨(R u57 Z2518 57),(R (R Z5487 u63 63) u127 127),(R u57 Z2518 57),(R u57 Z2518 57)⟩⟩,⟨⟨Z268,(R u126 Z3206 126),(R (R Z6538 u28 28) u98 98),Z268⟩,⟨Z1108,Z3861,Z1108,Z1108⟩,⟨Z1871,(R Z5264 u117 117),Z1871,Z1871⟩,⟨Z2658,(R (R (R Z5637 u63 63) u112 112) u127 127),Z2658,Z2658⟩⟩,⟨⟨Z459,Z3500,Z459,Z459⟩,⟨(R u57 Z1248 57),(R (R (R Z4719 u63 63) u117 117) u127 127),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u56 Z2042 56),(R (R Z5323 u90 90) u117 117),(R u56 Z2042 56),(R u56 Z2042 56)⟩,⟨(R u62 Z2790 62),(R (R Z5742 u63 63) u127 127),(R u62 Z2790 62),(R u62 Z2790 62)⟩⟩,⟨⟨(R u7 Z714 7),Z3649,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R Z1469 u30 30),(R Z5067 u84 84),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨Z2345,(R (R Z5393 u90 90) u117 117),Z2345,Z2345⟩,⟨(R u57 Z2946 57),(R (R (R Z5837 u63 63) u124 124) u127 127),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R (R Z3094 u28 28) u44 44) u64 64),(R Z6094 u52 52),(R u65 Z67 65)⟩,⟨Z926,Z3786,Z926,Z926⟩,⟨(R u65 Z1698 65),(R (R Z5181 u84 84) u124 124),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2560,(R (R (R Z5508 u63 63) u124 124) u127 127),Z2560,Z2560⟩⟩,⟨⟨Z292,(R (R (R (R Z3315 u112 112) u120 120) u124 124) u127 127),(R (R Z6562 u28 28) u52 52),Z292⟩,⟨(R Z1128 u88 88),Z3866,(R Z1128 u88 88),(R Z1128 u88 88)⟩,⟨(R (R (R Z1923 u69 69) u103 103) u117 117),(R (R Z5291 u63 63) u127 127),(R (R (R Z1923 u69 69) u103 103) u117 117),(R (R (R Z1923 u69 69) u103 103) u117 117)⟩,⟨(R (R (R (R Z2718 u84 84) u100 100) u120 120) u124 124),(R (R Z5661 u100 100) u124 124),(R (R (R (R Z2718 u84 84) u100 100) u120 120) u124 124),(R (R (R (R Z2718 u84 84) u100 100) u120 120) u124 124)⟩⟩,⟨⟨(R u108 (R u76 Z590 76) 108),Z3566,(R u108 (R u76 Z590 76) 108),(R u108 (R u76 Z590 76) 108)⟩,⟨(R (R Z1310 u28 28) u30 30),(R (R (R Z4920 u63 63) u84 84) u127 127),(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨(R u57 Z2089 57),(R (R (R Z5356 u90 90) u100 100) u112 112),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u126 Z2818 126),(R (R (R Z5752 u63 63) u124 124) u127 127),(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨(R u1 Z814 1),Z3708,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1496,(R (R (R Z5072 u63 63) u84 84) u127 127),Z1496,Z1496⟩,⟨(R u126 Z2384 126),(R (R (R (R Z5402 u63 63) u90 90) u112 112) u127 127),(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨(R u121 Z2951 121),(R (R (R (R Z5852 u63 63) u112 112) u124 124) u127 127),(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R u62 (R u57 Z2966 57) 62),(R (R (R (R Z5871 u63 63) u117 117) u124 124) u127 127),(R u1 Z17 1)⟩,⟨Z864,Z3735,Z864,Z864⟩,⟨(R u126 Z1536 126),(R (R Z5123 u84 84) u117 117),(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨(R (R (R Z2475 u44 44) u46 46) u64 64),(R (R (R (R Z5417 u63 63) u90 90) u124 124) u127 127),(R (R (R Z2475 u44 44) u46 46) u64 64),(R (R (R Z2475 u44 44) u46 46) u64 64)⟩⟩,⟨⟨(R Z163 u12 12),(R u126 (R u121 Z3156 121) 126),(R Z6382 u104 104),(R Z163 u12 12)⟩,⟨(R u24 Z982 24),Z3823,(R u24 Z982 24),(R u24 Z982 24)⟩,⟨Z1729,(R (R Z5204 u90 90) u117 117),Z1729,Z1729⟩,⟨(R Z2611 u98 98),(R Z5573 u117 117),(R Z2611 u98 98),(R Z2611 u98 98)⟩⟩,⟨⟨(R u7 Z338 7),Z3351,(R Z6646 u52 52),(R u7 Z338 7)⟩,⟨(R u56 (R u24 Z1197 24) 56),Z3876,(R u56 (R u24 Z1197 24) 56),(R u56 (R u24 Z1197 24) 56)⟩,⟨(R Z1948 u46 46),(R (R (R Z5309 u63 63) u117 117) u127 127),(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨(R u62 Z2777 62),(R (R Z5713 u106 106) u117 117),(R u62 Z2777 62),(R u62 Z2777 62)⟩⟩,⟨⟨Z635,Z3589,Z635,Z635⟩,⟨(R Z1363 u28 28),(R Z4987 u117 117),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R (R Z2159 u44 44) u46 46),(R (R Z5371 u90 90) u124 124),(R (R Z2159 u44 44) u46 46),(R (R Z2159 u44 44) u46 46)⟩,⟨(R u57 Z2939 57),(R (R (R Z5778 u63 63) u106 106) u127 127),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u69 69),(R u126 (R u121 Z2996 121) 126),(R Z5998 u98 98),(R (R (R u65 Z34 65) u67 67) u69 69)⟩,⟨Z882,Z3760,Z882,Z882⟩,⟨Z1554,(R (R Z5138 u84 84) u106 106),Z1554,Z1554⟩,⟨Z2507,(R (R Z5463 u63 63) u127 127),Z2507,Z2507⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R u126 Z3203 126),(R Z6430 u104 104),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1054,Z3858,Z1054,Z1054⟩,⟨Z1819,(R Z5231 u117 117),Z1819,Z1819⟩,⟨Z2645,(R (R Z5613 u106 106) u117 117),Z2645,Z2645⟩⟩,⟨⟨Z440,Z3375,Z440,Z440⟩,⟨(R u57 Z1242 57),Z3881,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R (R Z1976 u98 98) u104 104),(R (R Z5317 u90 90) u106 106),(R (R Z1976 u98 98) u104 104),(R (R Z1976 u98 98) u104 104)⟩,⟨(R u62 (R u56 Z2786 56) 62),(R (R Z5734 u112 112) u117 117),(R u62 (R u56 Z2786 56) 62),(R u62 (R u56 Z2786 56) 62)⟩⟩,⟨⟨Z703,Z3635,Z703,Z703⟩,⟨Z1393,(R (R Z5046 u63 63) u127 127),Z1393,Z1393⟩,⟨Z2295,(R (R (R (R Z5381 u63 63) u90 90) u106 106) u127 127),Z2295,Z2295⟩,⟨(R u57 Z2943 57),(R (R Z5827 u63 63) u127 127),(R u57 Z2943 57),(R u57 Z2943 57)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R u121 (R u107 Z3060 107) 121),Z6026,(R u1 Z42 1)⟩,⟨(R (R Z914 u84 84) u90 90),Z3778,(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨(R Z1657 u88 88),(R (R (R Z5153 u84 84) u106 106) u117 117),(R Z1657 u88 88),(R Z1657 u88 88)⟩,⟨(R u121 Z2535 121),(R (R (R Z5493 u63 63) u112 112) u127 127),(R u121 Z2535 121),(R u121 Z2535 121)⟩⟩,⟨⟨Z270,(R u126 Z3207 126),(R Z6542 u28 28),Z270⟩,⟨(R Z1124 u88 88),Z3862,(R Z1124 u88 88),(R Z1124 u88 88)⟩,⟨Z1874,(R Z5266 u124 124),Z1874,Z1874⟩,⟨Z2660,(R (R Z5642 u63 63) u127 127),Z2660,Z2660⟩⟩,⟨⟨Z460,Z3505,Z460,Z460⟩,⟨(R u121 Z1274 121),(R (R (R Z4729 u63 63) u124 124) u127 127),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u56 Z2044 56),(R (R (R Z5326 u63 63) u90 90) u127 127),(R u56 Z2044 56),(R u56 Z2044 56)⟩,⟨(R u62 Z2792 62),(R Z5743 u117 117),(R u62 Z2792 62),(R u62 Z2792 62)⟩⟩,⟨⟨Z758,Z3651,Z758,Z758⟩,⟨(R Z1472 u30 30),(R Z5068 u84 84),(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨Z2346,(R (R Z5395 u90 90) u124 124),Z2346,Z2346⟩,⟨(R u57 Z2947 57),(R (R Z5839 u112 112) u117 117),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R (R (R Z3097 u28 28) u44 44) u52 52) u64 64),Z6098,(R u65 Z69 65)⟩,⟨(R Z938 u23 23),Z3789,(R Z938 u23 23),(R Z938 u23 23)⟩,⟨Z1717,(R (R (R Z5182 u63 63) u84 84) u127 127),Z1717,Z1717⟩,⟨Z2579,(R Z5538 u117 117),Z2579,Z2579⟩⟩,⟨⟨Z293,Z3318,(R Z6602 u98 98),Z293⟩,⟨(R u87 (R u71 Z1167 71) 87),Z3868,(R u87 (R u71 Z1167 71) 87),(R u87 (R u71 Z1167 71) 87)⟩,⟨Z1930,(R (R (R Z5297 u63 63) u112 112) u127 127),Z1930,Z1930⟩,⟨Z2740,(R (R (R Z5691 u100 100) u112 112) u124 124),Z2740,Z2740⟩⟩,⟨⟨(R u108 (R u76 Z592 76) 108),Z3568,(R u108 (R u76 Z592 76) 108),(R u108 (R u76 Z592 76) 108)⟩,⟨(R (R Z1311 u28 28) u30 30),(R Z4933 u117 117),(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨(R u121 (R u107 Z2121 107) 121),(R (R (R Z5361 u90 90) u100 100) u124 124),(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,⟨(R u56 Z2826 56),(R (R (R Z5767 u63 63) u106 106) u127 127),(R u56 Z2826 56),(R u56 Z2826 56)⟩⟩,⟨⟨(R u1 Z821 1),Z3710,(R u1 Z821 1),(R u1 Z821 1)⟩,⟨Z1497,(R (R (R Z5086 u84 84) u90 90) u124 124),Z1497,Z1497⟩,⟨(R u126 Z2394 126),(R (R Z5406 u90 90) u124 124),(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨(R u121 Z2955 121),(R (R Z5858 u117 117) u124 124),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R u62 (R u57 Z2970 57) 62),Z5954,(R u1 Z18 1)⟩,⟨Z875,Z3739,Z875,Z875⟩,⟨(R u126 Z1541 126),(R (R Z5127 u84 84) u100 100),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R (R (R Z2477 u44 44) u46 46) u64 64),(R Z5429 u124 124),(R (R (R Z2477 u44 44) u46 46) u64 64),(R (R (R Z2477 u44 44) u46 46) u64 64)⟩⟩,⟨⟨Z164,(R u126 (R u121 Z3157 121) 126),(R Z6394 u52 52),Z164⟩,⟨Z1023,Z3830,Z1023,Z1023⟩,⟨Z1735,(R (R Z5206 u90 90) u124 124),Z1735,Z1735⟩,⟨(R Z2612 u98 98),(R (R Z5576 u63 63) u127 127),(R Z2612 u98 98),(R Z2612 u98 98)⟩⟩,⟨⟨(R u24 (R u7 Z340 7) 24),Z3352,(R (R Z6682 u52 52) u104 104),(R u24 (R u7 Z340 7) 24)⟩,⟨(R u56 (R u24 Z1200 24) 56),Z3877,(R u56 (R u24 Z1200 24) 56),(R u56 (R u24 Z1200 24) 56)⟩,⟨(R Z1950 u46 46),(R (R (R Z5312 u63 63) u124 124) u127 127),(R Z1950 u46 46),(R Z1950 u46 46)⟩,⟨(R u62 Z2780 62),(R (R (R Z5716 u63 63) u106 106) u127 127),(R u62 Z2780 62),(R u62 Z2780 62)⟩⟩,⟨⟨Z653,Z3591,Z653,Z653⟩,⟨Z1389,(R Z5008 u117 117),Z1389,Z1389⟩,⟨(R Z2161 u46 46),(R (R (R Z5372 u63 63) u90 90) u127 127),(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨(R u57 Z2940 57),(R (R (R (R Z5785 u63 63) u106 106) u117 117) u127 127),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩⟩,⟨⟨⟨Z35,(R u57 Z3020 57),Z6002,Z35⟩,⟨Z909,Z3762,Z909,Z909⟩,⟨Z1580,(R Z5142 u84 84),Z1580,Z1580⟩,⟨(R u57 Z2509 57),(R (R Z5469 u106 106) u117 117),(R u57 Z2509 57),(R u57 Z2509 57)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R u126 Z3204 126),(R Z6442 u52 52),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1076,Z3859,Z1076,Z1076⟩,⟨Z1825,(R Z5243 u117 117),Z1825,Z1825⟩,⟨Z2646,(R (R (R Z5616 u63 63) u106 106) u127 127),Z2646,Z2646⟩⟩,⟨⟨Z446,Z3446,Z446,Z446⟩,⟨(R u57 Z1244 57),(R Z4677 u117 117),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R u7 Z1984 7),(R Z5319 u90 90),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u62 (R u56 Z2787 56) 62),(R (R Z5736 u112 112) u124 124),(R u62 (R u56 Z2787 56) 62),(R u62 (R u56 Z2787 56) 62)⟩⟩,⟨⟨Z704,Z3642,Z704,Z704⟩,⟨(R u76 Z1426 76),(R (R (R Z5053 u63 63) u117 117) u127 127),(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨(R Z2320 u46 46),(R (R Z5390 u90 90) u112 112),(R Z2320 u46 46),(R Z2320 u46 46)⟩,⟨(R u57 Z2944 57),(R (R Z5833 u117 117) u124 124),(R u57 Z2944 57),(R u57 Z2944 57)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R (R Z3092 u44 44) u52 52) u64 64),Z6050,(R u1 Z45 1)⟩,⟨(R (R Z916 u84 84) u90 90),Z3780,(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨(R u1 Z1663 1),(R (R (R (R Z5156 u63 63) u84 84) u106 106) u127 127),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u121 Z2541 121),(R (R Z5498 u63 63) u127 127),(R u121 Z2541 121),(R u121 Z2541 121)⟩⟩,⟨⟨Z290,(R u126 Z3208 126),(R (R Z6550 u28 28) u104 104),Z290⟩,⟨(R Z1126 u88 88),Z3863,(R Z1126 u88 88),(R Z1126 u88 88)⟩,⟨Z1879,(R (R Z5273 u106 106) u117 117),Z1879,Z1879⟩,⟨(R (R (R Z2714 u84 84) u120 120) u124 124),(R (R (R Z5649 u63 63) u117 117) u127 127),(R (R (R Z2714 u84 84) u120 120) u124 124),(R (R (R Z2714 u84 84) u120 120) u124 124)⟩⟩,⟨⟨(R u76 Z522 76),Z3506,(R u76 Z522 76),(R u76 Z522 76)⟩,⟨(R u121 Z1279 121),(R (R (R Z4731 u63 63) u124 124) u127 127),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u56 Z2047 56),(R (R (R Z5339 u63 63) u90 90) u127 127),(R u56 Z2047 56),(R u56 Z2047 56)⟩,⟨(R u126 Z2815 126),(R (R Z5748 u117 117) u124 124),(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨(R u76 Z796 76),Z3675,(R u76 Z796 76),(R u76 Z796 76)⟩,⟨Z1487,(R (R Z5069 u84 84) u117 117),Z1487,Z1487⟩,⟨Z2347,(R (R (R Z5396 u63 63) u90 90) u127 127),Z2347,Z2347⟩,⟨(R u57 Z2948 57),(R (R (R Z5842 u63 63) u112 112) u127 127),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R u62 (R u57 Z3129 57) 62),(R Z6310 u28 28),(R u7 (R u1 Z89 1) 7)⟩,⟨(R Z940 u23 23),Z3801,(R Z940 u23 23),(R Z940 u23 23)⟩,⟨Z1723,(R (R (R (R Z5189 u63 63) u84 84) u117 117) u127 127),Z1723,Z1723⟩,⟨(R Z2581 u52 52),(R (R Z5547 u106 106) u117 117),(R Z2581 u52 52),(R Z2581 u52 52)⟩⟩,⟨⟨(R (R Z296 u69 69) u72 72),Z3319,(R (R Z6610 u98 98) u104 104),(R (R Z296 u69 69) u72 72)⟩,⟨(R u87 (R u71 Z1169 71) 87),Z3873,(R u87 (R u71 Z1169 71) 87),(R u87 (R u71 Z1169 71) 87)⟩,⟨Z1936,(R Z5301 u124 124),Z1936,Z1936⟩,⟨Z2744,(R (R (R (R Z5704 u63 63) u100 100) u117 117) u127 127),Z2744,Z2744⟩⟩,⟨⟨Z599,Z3569,Z599,Z599⟩,⟨(R Z1312 u28 28),(R Z4962 u117 117),(R Z1312 u28 28),(R Z1312 u28 28)⟩,⟨(R u121 Z2126 121),(R Z5365 u90 90),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R (R (R (R Z2872 u103 103) u117 117) u120 120) u127 127),(R (R Z5768 u106 106) u112 112),(R (R (R (R Z2872 u103 103) u117 117) u120 120) u127 127),(R (R (R (R Z2872 u103 103) u117 117) u120 120) u127 127)⟩⟩,⟨⟨(R u65 Z840 65),Z3712,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1498,(R (R (R (R Z5087 u63 63) u84 84) u90 90) u127 127),Z1498,Z1498⟩,⟨Z2401,(R (R (R Z5407 u63 63) u90 90) u127 127),Z2401,Z2401⟩,⟨(R u121 Z2962 121),(R (R (R Z5859 u63 63) u117 117) u127 127),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p10040 ok10040)
