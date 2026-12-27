import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1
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
private def s26181 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 105560230330426) (lf 90117) (lf 90117)) (node (lf 3288703019) (lf 5369282568) (lf 3288703019) (lf 3288703019)) (lf 9224371956933029675210) (lf 3277151)) (node (node (lf 7527046280383705464964) (lf 16844980232) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 1499191) (lf 882796791127900198) (lf 1499191) (lf 1499191)) (lf 15369543845) (lf 112159246352424)) (node (node (lf 1269787) (lf 138001058627616) (lf 1269787) (lf 1269787)) (lf 106115624272032) (lf 2056419) (lf 139650191573046)) (node (node (lf 106113677893777) (lf 138002265882694) (lf 106113677893777) (lf 106113677893777)) (lf 7449747535) (lf 3227925) (lf 126450951569448))) (node (node (node (lf 1597575) (lf 1144034160575987770) (lf 1597575) (lf 1597575)) (node (lf 1062946280693858444) (lf 972854491232206860) (lf 1062946280693858444) (lf 1062946280693858444)) (lf 53332690001999) (lf 3457387)) (node (node (lf 1302663) (lf 1130514566540247052) (lf 1302663) (lf 1302663)) (node (lf 12953526455) (lf 107764488208452) (lf 12953526455) (lf 12953526455)) (lf 1630363545429098570) (lf 1035927978913873974)) (node (node (lf 981871590588432522) (lf 1130514568150859812) (lf 981871590588432522) (lf 981871590588432522)) (lf 954875284410613892) (lf 17114783959) (lf 15435907174)) (node (node (lf 29140078370853) (lf 972854491231649800) (lf 29140078370853) (lf 29140078370853)) (lf 62128917192781) (lf 3277089) (lf 8855446056262632734764))) (node (node (node (lf 11074117765) (lf 9372026958916594040896) (lf 11074117765) (lf 11074117765)) (node (lf 11745452199) (lf 720660607472500762) (lf 11745452199) (lf 11745452199)) (lf 140202699579551) (lf 3359103)) (node (node (lf 5436088337) (lf 1130534358286712852) (lf 5436088337) (lf 5436088337)) (node (lf 368669) (lf 972885277557784644) (lf 368669) (lf 368669)) (lf 69826438324303) (lf 1144034161180262490)) (node (node (lf 990878240020267148) (lf 1130507971483648042) (lf 990878240020267148) (lf 990878240020267148)) (lf 1663051) (lf 140204310388959) (lf 9371927859933582409756)) (node (node (lf 88858040197222780681601030) (lf 87965628104712) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 1531270608053633044) (lf 3260721) (lf 139646433312820))) (node (node (node (lf 352267) (lf 1080990361923174502) (lf 352267) (lf 352267)) (node (lf 91882494649641645491191824) (lf 747687702794911780) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (lf 123709890961569) (lf 1105972)) (node (node (lf 10182981046450943836164) (lf 1130493676758532122) (lf 10182981046450943836164) (lf 10182981046450943836164)) (lf 140200686117039) (lf 62129856716849) (lf 119858310889516)) (node (node (lf 14966595743) (lf 16845832262) (lf 14966595743) (lf 14966595743)) (lf 44535388921925) (lf 3211529) (lf 963870381587218472)) (node (node (lf 1333088032240467976) (lf 96762392346632) (lf 1333088032240467976) (lf 1333088032240467976)) (lf 9076798002144061571222) (lf 3408201) (lf 918834386655871030)))) (node (node (node (node (lf 548871) (lf 1035940071326974010) (lf 548871) (lf 548871)) (node (lf 3288703013) (lf 972888576092618760) (lf 3288703013) (lf 3288703013)) (lf 14832853205) (lf 3408225)) (node (node (lf 385035) (lf 1130484879725854732) (lf 385035) (lf 385035)) (node (lf 11437512780695877238806) (lf 972868784883286054) (lf 11437512780695877238806) (lf 11437512780695877238806)) (lf 65427854647335) (lf 126452897726504)) (node (node (lf 50031738740763) (lf 1130514567882424352) (lf 50031738740763) (lf 50031738740763)) (lf 5033730115) (lf 1126035161941164210) (lf 14362001466)) (node (node (lf 864779649745649808) (lf 138004682096710) (lf 864779649745649808) (lf 864779649745649808)) (lf 6375989319) (lf 3227927) (lf 139646433312808))) (node (node (node (lf 1597603) (lf 1144040757645852730) (lf 1597603) (lf 1597603)) (node (lf 4228259887) (lf 972858889278636052) (lf 4228259887) (lf 4228259887)) (lf 69825364451359) (lf 3408241)) (node (node (lf 1695903) (lf 1130485979774369812) (lf 1695903) (lf 1695903)) (node (lf 3959775259) (lf 130854232637510) (lf 3959775259) (lf 3959775259)) (lf 15906676941) (lf 123154631229498)) (node (node (lf 2214830107) (lf 1130496976098770982) (lf 2214830107) (lf 2214830107)) (lf 98531217821735768159698950) (lf 1777849) (lf 85769020833820)) (node (node (lf 88253503491431971867082756) (lf 81368558239752) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 1728595) (lf 3211559) (lf 1080958476085968940))) (node (node (node (lf 1105927) (lf 981902373625217110) (lf 1105927) (lf 1105927)) (node (lf 16040452263) (lf 738678304516898848) (lf 16040452263) (lf 16040452263)) (lf 9371954918371161129118) (lf 3506559)) (node (node (lf 11879587985) (lf 1130494776001740822) (lf 11879587985) (lf 11879587985)) (node (lf 35738356211759) (lf 130849266335814) (lf 35738356211759) (lf 35738356211759)) (lf 140203907735783) (lf 10469310492)) (node (node (lf 2214846487) (lf 138000118448170) (lf 2214846487) (lf 2214846487)) (lf 58829979639883) (lf 1148555360443678910) (lf 1144000075715657756)) (node (node (lf 88859811120685952352403462) (lf 90165322481672) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 990910679573217476) (lf 3408183) (lf 981884780365168694))) (node (node (node (lf 1400971) (lf 137998775795720) (lf 1400971) (lf 1400971)) (node (lf 132504104607917) (lf 101166076182564) (lf 132504104607917) (lf 132504104607917)) (lf 123709958062240) (lf 1138746)) (node (node (lf 954848892909928580) (lf 138001058578458) (lf 954848892909928580) (lf 954848892909928580)) (lf 1144019871287591070) (lf 202317723467824) (lf 12885426228)) (node (node (lf 12819095703) (lf 138004682702958) (lf 12819095703) (lf 12819095703)) (lf 121509793849541) (lf 3178765) (lf 119852807700520)) (node (node (lf 58827831894059) (lf 12348604424) (lf 58827831894059) (lf 58827831894059)) (lf 1777753) (lf 3293515) (lf 8486484158687564480566)))) (node (node (node (node (lf 548899) (lf 981902372551442490) (lf 548899) (lf 548899)) (node (lf 95119232770189) (lf 999917870841004040) (lf 95119232770189) (lf 95119232770189)) (lf 15101305037) (lf 3391845)) (node (node (lf 81605370723245044590002182) (lf 1130493675819008012) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 101717107859607) (lf 101166881570864) (lf 101717107859607) (lf 101717107859607)) (lf 13208400242012120989734) (lf 94567328596012)) (node (node (lf 85232590957989897477251082) (lf 1130534359092019232) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (lf 1613893) (lf 7986798679) (lf 15435874362)) (node (node (lf 1335331) (lf 138003205521488) (lf 1335331) (lf 1335331)) (lf 16040714443) (lf 3195163) (lf 918828887084318764))) (node (node (node (lf 1409359877) (lf 8486484164185122619456) (lf 1409359877) (lf 1409359877)) (node (lf 7449468971) (lf 747680006213517334) (lf 7449468971) (lf 7449468971)) (lf 105785658223678075989245982) (lf 3506545)) (node (node (lf 1140957193) (lf 1130494775867523092) (lf 1140957193) (lf 1140957193)) (node (lf 483381) (lf 130854232637520) (lf 483381) (lf 483381)) (lf 62129856929895) (lf 963886877550231636)) (node (node (lf 88521223397525) (lf 1130511269750145062) (lf 88521223397525) (lf 88521223397525)) (lf 5973352519) (lf 2056429) (lf 85769020932124)) (node (node (lf 1026915284114751620) (lf 101165136265224) (lf 1026915284114751620) (lf 1026915284114751620)) (lf 14430150867) (lf 3408169) (lf 105557411708980))) (node (node (node (lf 581639) (lf 9372026971011221946454) (lf 581639) (lf 581639)) (node (lf 35737416622121) (lf 101165807829024) (lf 35737416622121) (lf 35737416622121)) (lf 53332690018385) (lf 100064618266635)) (node (node (lf 1812127763) (lf 1130507970141470742) (lf 1812127763) (lf 1812127763)) (node (lf 69823216705583) (lf 1071975465952673872) (lf 69823216705583) (lf 69823216705583)) (lf 140203773452463) (lf 11543085096)) (node (node (lf 4228112411) (lf 1130507971886301232) (lf 4228112411) (lf 4228112411)) (lf 99740291233317385855918090) (lf 3195139) (lf 963864884028997672)) (node (node (lf 1035927981061849222) (lf 91264163037192) (lf 1035927981061849222) (lf 1035927981061849222)) (lf 1761367) (lf 3277119) (lf 7527136373262611120182))) (node (node (node (lf 81000833945388945089052676) (lf 137999849668616) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 1080969475564880044) (lf 972867685371658276) (lf 1080969475564880044) (lf 1080969475564880044)) (lf 7181492323) (lf 15301927012)) (node (node (lf 10256632915856606773254) (lf 1130514567479771162) (lf 10256632915856606773254) (lf 10256632915856606773254)) (lf 4362592305) (lf 132507124990128) (lf 14630469684)) (node (node (lf 1318945) (lf 138001460625470) (lf 1318945) (lf 1318945)) (lf 130305886822541) (lf 3293453) (lf 139646432919592)) (node (node (lf 90068884532267569981440010) (lf 122058139484168) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (lf 123709622509781) (lf 3375445) (lf 9371954895824997842998)))) (node (node (node (node (lf 1335429) (lf 1008926169741606970) (lf 1335429) (lf 1335429)) (node (lf 130303739076749) (lf 101164465569804) (lf 130303739076749) (lf 130303739076749)) (lf 14832738461) (lf 3408231)) (node (node (lf 1695889) (lf 138001058463756) (lf 1695889) (lf 1695889)) (node (lf 9076653869361651925142) (lf 972874282441506864) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 1892581) (lf 94567328989228)) (node (node (lf 711654513434574986) (lf 138001058660388) (lf 711654513434574986) (lf 711654513434574986)) (lf 6778691653) (lf 2023655) (lf 14362165334)) (node (node (lf 11208532131) (lf 1130534363252768862) (lf 11208532131) (lf 11208532131)) (lf 7583965263) (lf 3326235) (lf 8043645201829859950636))) (node (node (node (lf 2483134469) (lf 1035933474525855808) (lf 2483134469) (lf 2483134469)) (node (lf 11879702699) (lf 999900282413105174) (lf 11879702699) (lf 11879702699)) (lf 140202833862863) (lf 3449251)) (node (node (lf 2214731785) (lf 137998641971220) (lf 2214731785) (lf 2214731785)) (node (lf 532525) (lf 972881979022901310) (lf 532525) (lf 532525)) (lf 62129856897103) (lf 1035945568885194763)) (node (node (lf 121506840682645) (lf 1130525563401519142) (lf 121506840682645) (lf 121506840682645)) (lf 5436383241) (lf 69826438225983) (lf 981870486714007580)) (node (node (lf 1368103) (lf 101165404733448) (lf 1368103) (lf 1368103)) (lf 14698569875) (lf 3309867) (lf 119853881704500))) (node (node (node (lf 9740061023700435124228) (lf 1080983764853407834) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 35737416572945) (lf 87966299504672) (lf 35737416572945) (lf 35737416572945)) (lf 1585320401457315920) (lf 10470088732)) (node (node (lf 10134659219) (lf 137998776270870) (lf 10134659219) (lf 10134659219)) (lf 96114251527134608856825886) (lf 1144046262788145326) (lf 868392)) (node (node (lf 6375858207) (lf 138000521101360) (lf 6375858207) (lf 6375858207)) (lf 981897982156300426) (lf 3285391) (lf 1144008871808172072)) (node (node (lf 22542605918217) (lf 93463186325512) (lf 22542605918217) (lf 22542605918217)) (lf 52232641372183) (lf 3227975) (lf 864791191127326774))) (node (node (node (lf 112711552868493) (lf 138001460477960) (lf 112711552868493) (lf 112711552868493)) (node (lf 3691421747) (lf 882806693175001126) (lf 3691421747) (lf 3691421747)) (lf 195719848542276) (lf 85769020735495)) (node (node (lf 819742003734659206) (lf 1130493677161185312) (lf 819742003734659206) (lf 819742003734659206)) (lf 106115691389089) (lf 1666396739890462770) (lf 868404)) (node (node (lf 10625756967207516225552) (lf 138001863278660) (lf 10625756967207516225552) (lf 10625756967207516225552)) (lf 1695823) (lf 3260687) (lf 981896874993221672)) (node (node (lf 94569476931722) (lf 107756837699592) (lf 94569476931722) (lf 94569476931722)) (lf 123159866687700) (lf 3391835) (lf 1144014369366818870))))) (node (node (node (node (node (lf 155653) (lf 1080969471201902650) (lf 155653) (lf 155653)) (node (lf 26941055131661) (lf 118753161953288) (lf 26941055131661) (lf 26941055131661)) (lf 9224371956933029675162) (lf 3318163)) (node (node (lf 7527046286980976582794) (lf 138003205521416) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 34638307581975) (lf 882796791798988838) (lf 34638307581975) (lf 34638307581975)) (lf 1062975421309026468) (lf 117656804573224)) (node (node (lf 32437539397651) (lf 1130507970812559392) (lf 32437539397651) (lf 32437539397651)) (lf 106115624206496) (lf 2056403) (lf 12885426234)) (node (node (lf 123705863938193) (lf 16844980294) (lf 123705863938193) (lf 123705863938193)) (lf 5302214727) (lf 3277077) (lf 1080990361923141672))) (node (node (node (lf 1204363) (lf 1144037459110920250) (lf 1204363) (lf 1204363)) (node (lf 1433647) (lf 101165002440724) (lf 1433647) (lf 1433647)) (lf 69825498701911) (lf 3285391)) (node (node (lf 1433735) (lf 137998105182220) (lf 1433735) (lf 1433735)) (node (lf 12886417590) (lf 12348686406) (lf 12886417590) (lf 12886417590)) (lf 1630363545429098538) (lf 1080963975187660854)) (node (node (lf 1286173) (lf 137999715794980) (lf 1286173) (lf 1286173)) (lf 1026932878448541828) (lf 17114783927) (lf 17046683754)) (node (node (lf 55528357437477) (lf 1071933684510195720) (lf 55528357437477) (lf 55528357437477)) (lf 7584096337) (lf 3178789) (lf 1035922479409578028))) (node (node (node (lf 13221601413) (lf 9371927886321861476428) (lf 13221601413) (lf 13221601413)) (node (lf 12819226795) (lf 101165405175834) (lf 12819226795) (lf 12819226795)) (lf 9371954918371161194702) (lf 3383707)) (node (node (lf 5436219409) (lf 1130488178931875862) (lf 5436219409) (lf 5436219409)) (node (lf 1564735) (lf 111056043720774) (lf 1564735) (lf 1564735)) (lf 69826438324271) (lf 1144034161448697946)) (node (node (lf 990879889489035404) (lf 1130511270018580522) (lf 990879889489035404) (lf 990879889489035404)) (lf 50032947060803) (lf 140204310257855) (lf 1035913683316555804)) (node (node (lf 88859811084653856798556166) (lf 972865486348091400) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 121510599237829) (lf 3309873) (lf 864791188308705334))) (node (node (node (lf 614411) (lf 9372026979807314968678) (lf 614411) (lf 614411)) (node (lf 91882494649641645491159056) (lf 765702101304426532) (lf 91882494649641645491159056) (lf 91882494649641645491159056)) (lf 123709958095064) (lf 1138740)) (node (node (lf 117108525670547) (lf 1130494776270176282) (lf 117108525670547) (lf 117108525670547)) (lf 140200686117023) (lf 202317723713616) (lf 125355869110316)) (node (node (lf 10671579287) (lf 138002266783818) (lf 10671579287) (lf 10671579287)) (lf 44535388921869) (lf 3227913) (lf 981884780365135912)) (node (node (lf 1400875) (lf 972874282441244680) (lf 1400875) (lf 1400875)) (lf 1108004270019068054) (lf 3490121) (lf 9371864823832450269238)))) (node (node (node (node (lf 286731) (lf 112157300195386) (lf 286731) (lf 286731)) (node (lf 26941055082509) (lf 118753162035208) (lf 26941055082509) (lf 26941055082509)) (lf 14832853197) (lf 3490145)) (node (node (lf 253959) (lf 1130485979237498892) (lf 253959) (lf 253959)) (node (lf 101717107957911) (lf 972868784883367974) (lf 101717107957911) (lf 101717107957911)) (lf 13208400242012121219142) (lf 126450682626059)) (node (node (lf 50031738707987) (lf 137999447359520) (lf 50031738707987) (lf 50031738707987)) (lf 5033746499) (lf 8523800679) (lf 14630469690)) (node (node (lf 1008894837821505680) (lf 138002265931850) (lf 1008894837821505680) (lf 1008894837821505680)) (lf 7449731143) (lf 3277079) (lf 1144046255204073512))) (node (node (node (lf 7158066364012550996100) (lf 131948912394298) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 7449485359) (lf 972858889278717972) (lf 7449485359) (lf 7449485359)) (lf 69825364418639) (lf 3441009)) (node (node (lf 1695919) (lf 1130488178797658132) (lf 1695919) (lf 1695919)) (node (lf 34638576050203) (lf 111063023091786) (lf 34638576050203) (lf 34638576050203)) (lf 15906676909) (lf 7114014727)) (node (node (lf 15944730714125) (lf 1130500274633703462) (lf 15944730714125) (lf 15944730714125)) (lf 5436399685) (lf 16510550200) (lf 8043555121041219354652)) (node (node (lf 88255274378863047984037892) (lf 81369229328392) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 5839167571) (lf 3227943) (lf 1144008871808679980))) (node (node (node (lf 73735) (lf 9371927891819419615318) (lf 73735) (lf 73735)) (node (lf 16040583343) (lf 747685503771656224) (lf 16040583343) (lf 16040583343)) (lf 9371954918370892693662) (lf 3539327)) (node (node (lf 1204243) (lf 1130496975025029142) (lf 1204243) (lf 1204243)) (node (lf 69823350956087) (lf 999917870841004102) (lf 69823350956087) (lf 69823350956087)) (lf 140203907735759) (lf 94568469331996)) (node (node (lf 4228128799) (lf 1130525563669954602) (lf 4228128799) (lf 4228128799)) (lf 58829979607107) (lf 1148555360443547838) (lf 9372026939125384740892)) (node (node (lf 127005875298467) (lf 972867685371379720) (lf 127005875298467) (lf 127005875298467)) (lf 990910679573217428) (lf 3522871) (lf 1035927976698921014))) (node (node (node (lf 1663115) (lf 137999044263944) (lf 1663115) (lf 1663115)) (node (lf 132503030833297) (lf 101166076264484) (lf 132503030833297) (lf 132503030833297)) (lf 123709823844512) (lf 14228185172)) (node (node (lf 116558232961156) (lf 1130507970409906202) (lf 116558232961156) (lf 116558232961156)) (lf 9371810785588483047582) (lf 16175194349) (lf 13690830900)) (node (node (lf 14966579351) (lf 1130511271360757822) (lf 14966579351) (lf 14966579351)) (lf 130305886871749) (lf 3195149) (lf 126450682773544)) (node (node (lf 90067113590792198824411146) (lf 111063023042568) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (lf 5973401685) (lf 3391821) (lf 981884781439172662)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1008923970718318650) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 97318390243469) (lf 1071975465952673800) (lf 97318390243469) (lf 97318390243469)) (lf 15101304989) (lf 3424613)) (node (node (lf 1187975) (lf 1130494775330652172) (lf 1187975) (lf 1187975)) (node (lf 105015642742935) (lf 882802288686039088) (lf 105015642742935) (lf 105015642742935)) (lf 16040911015) (lf 963864887317676076)) (node (node (lf 85232590957989897410068490) (lf 1130494776941264932) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (lf 5167947843) (lf 7986798647) (lf 868410)) (node (node (lf 2617548835) (lf 138003608223824) (lf 2617548835) (lf 2617548835)) (lf 16040845519) (lf 3244315) (lf 981879282807029804))) (node (node (node (lf 2483101701) (lf 981890278997311552) (lf 2483101701) (lf 2483101701)) (node (lf 4228243495) (lf 792716002487304214) (lf 4228243495) (lf 4228243495)) (lf 123710025195735) (lf 3359091)) (node (node (lf 2214731789) (lf 1130496974890811412) (lf 2214731789) (lf 2214731789)) (node (lf 483373) (lf 999917876880851032) (lf 483373) (lf 483373)) (lf 69826572574827) (lf 1008923973335646294)) (node (node (lf 88521223397517) (lf 137999849930790) (lf 88521223397517) (lf 88521223397517)) (lf 5436399625) (lf 2056413) (lf 7084369465202851627036)) (node (node (lf 125355399856260) (lf 82468069883912) (lf 125355399856260) (lf 125355399856260)) (lf 14698586323) (lf 3195179) (lf 105560230330420))) (node (node (node (lf 1237127) (lf 1035947768177016922) (lf 1237127) (lf 1237127)) (node (lf 35737416605737) (lf 855771894828744736) (lf 35737416605737) (lf 35737416605737)) (lf 53332690018337) (lf 112159246352395)) (node (node (lf 5570224147) (lf 1130511268676403222) (lf 5570224147) (lf 5570224147)) (lf 69823216705567) (lf 1144046262788341966) (lf 426024)) (node (node (lf 6375596059) (lf 1130511270421233712) (lf 6375596059) (lf 6375596059)) (lf 99740291233317385788735498) (lf 3219847) (lf 981879282806915112)) (node (node (lf 1035927981531652230) (lf 91264834125832) (lf 1035927981531652230) (lf 1035927981531652230)) (lf 52232775721031) (lf 3309887) (lf 8043645207327418089526))) (node (node (node (lf 81000834017446539126980612) (lf 138000118136840) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 1080961229026328720) (lf 972867685371740196) (lf 1080961229026328720) (lf 1080961229026328720)) (lf 15369789635) (lf 15436144742)) (node (node (lf 10256777031044682629126) (lf 137999044706330) (lf 10256777031044682629126) (lf 10256777031044682629126)) (lf 4362592289) (lf 974947) (lf 15033172020)) (node (node (lf 10625612834976808796176) (lf 1130525565012131902) (lf 10625612834976808796176) (lf 10625612834976808796176)) (lf 1062970472097464516) (lf 3162383) (lf 105560230330408)) (node (node (lf 783720904639398026) (lf 130854232637448) (lf 783720904639398026) (lf 783720904639398026)) (lf 14564384981) (lf 3391829) (lf 1035927976967716918)))) (node (node (node (node (lf 1597573) (lf 1035947767908483130) (lf 1597573) (lf 1597573)) (node (lf 1062946280693907620) (lf 101164465651724) (lf 1062946280693907620) (lf 1062946280693907620)) (lf 1826911) (lf 3424615)) (node (node (lf 1302667) (lf 1130507969470382092) (lf 1302667) (lf 1302667)) (node (lf 9076626847213796245654) (lf 104465953243198) (lf 9076626847213796245654) (lf 9076626847213796245654)) (lf 1974503) (lf 864791188308672523)) (node (node (lf 8043492070650799079562) (lf 1130507971080994852) (lf 8043492070650799079562) (lf 8043492070650799079562)) (lf 55531042086981) (lf 2023639) (lf 14630600794)) (node (node (lf 11476967587) (lf 101164465094664) (lf 11476967587) (lf 11476967587)) (lf 6510223437) (lf 3178785) (lf 9371810775139363586092))) (node (node (node (lf 2483200005) (lf 8855473088855513284672) (lf 2483200005) (lf 2483200005)) (node (lf 11879702695) (lf 82468741365782) (lf 11879702695) (lf 11879702695)) (lf 140202833862815) (lf 3187075)) (node (node (lf 3288473609) (lf 1130514567077117972) (lf 3288473609) (lf 3288473609)) (node (lf 532509) (lf 107757508804676) (lf 532509) (lf 532509)) (lf 69826572574799) (lf 1008926172627337306)) (node (node (lf 720662262378037388) (lf 1130534359494672422) (lf 720662262378037388) (lf 720662262378037388)) (lf 5973254153) (lf 1720444884563640414) (lf 8043645193033766928412)) (node (node (lf 30239321546787) (lf 84667093172232) (lf 30239321546787) (lf 30239321546787)) (lf 1744981) (lf 3178801) (lf 123152416636980))) (node (node (node (lf 1138699) (lf 1144034160576118874) (lf 1138699) (lf 1138699)) (node (lf 62126769446953) (lf 972865486348402720) (lf 62126769446953) (lf 62126769446953)) (lf 1585320401457250336) (lf 1105960)) (node (node (lf 10403094675) (lf 1130525562327777302) (lf 10403094675) (lf 10403094675)) (lf 96114251527134608588390430) (lf 9372026984762097385646) (lf 17046683688)) (node (node (lf 10805829787) (lf 1130525564072607792) (lf 10805829787) (lf 10805829787)) (lf 981896882577490058) (lf 3318163) (lf 7113965608)) (node (node (lf 26940786663433) (lf 93463857414152) (lf 26940786663433) (lf 26940786663433)) (lf 122610110881943) (lf 3260743) (lf 9371810780636921724982))) (node (node (node (lf 112711552966797) (lf 138001863180296) (lf 112711552966797) (lf 112711552966797)) (node (lf 3959873587) (lf 101166210400294) (lf 3959873587) (lf 3959873587)) (lf 195719848542244) (lf 94560953106439)) (node (node (lf 963857191810515078) (lf 1130494776672829472) (lf 963857191810515078) (lf 963857191810515078)) (lf 106115691323553) (lf 2056439) (lf 16107044916)) (node (node (lf 106113677910173) (lf 1130522266879852612) (lf 106113677910173) (lf 106113677910173)) (lf 5436465227) (lf 3293455) (lf 1035947767908483112)) (node (node (lf 95668988559498) (lf 107757508788232) (lf 95668988559498) (lf 95668988559498)) (lf 52232909840411) (lf 3473755) (lf 963875879145439290))))) (node (node (node (node (node (lf 286725) (lf 1144019866924613690) (lf 286725) (lf 286725)) (node (lf 3020251173) (lf 122052099489800) (lf 3020251173) (lf 3020251173)) (lf 9224362949183415074970) (lf 3342687)) (node (node (lf 253969) (lf 138003608223752) (lf 253969) (lf 253969)) (node (lf 11437512784544503578662) (lf 7969876236634862157862) (lf 11437512784544503578662) (lf 11437512784544503578662)) (lf 1892455) (lf 119855827861544)) (node (node (lf 50029725442067) (lf 1130511269347491872) (lf 50029725442067) (lf 50029725442067)) (lf 106115221553312) (lf 2056371) (lf 13690830906)) (node (node (lf 123708011454621) (lf 138003205521478) (lf 123708011454621) (lf 123708011454621)) (lf 6375989323) (lf 3162391) (lf 1144040757645852712))) (node (node (node (lf 1335443) (lf 126450951569466) (lf 1335443) (lf 1335443)) (node (lf 3288719403) (lf 101165002522644) (lf 3288719403) (lf 3288719403)) (lf 69825364451415) (lf 3309935)) (node (node (lf 1695879) (lf 1130525561656688652) (lf 1695879) (lf 1695879)) (node (lf 4228341803) (lf 118759604551750) (lf 4228341803) (lf 4228341803)) (lf 16175177933) (lf 105557411708939)) (node (node (lf 18143888236565) (lf 1130525563267301412) (lf 18143888236565) (lf 18143888236565)) (lf 1026937276495052932) (lf 16577650871) (lf 774704900767809564)) (node (node (lf 55528894308389) (lf 675621309442588680) (lf 55528894308389) (lf 55528894308389)) (lf 6510223377) (lf 3195173) (lf 8855473077860397006892))) (node (node (node (lf 11074183301) (lf 9371981929517390020684) (lf 11074183301) (lf 11074183301)) (node (lf 16040452267) (lf 882790194058133530) (lf 16040452267) (lf 16040452267)) (lf 8265145767599913156766) (lf 3408255)) (node (node (lf 10805715085) (lf 1130491477466808342) (lf 10805715085) (lf 10805715085)) (node (lf 35738356244535) (lf 972888576092618822) (lf 35738356244535) (lf 35738356244535)) (lf 69826438291535) (lf 1035951068658057312)) (node (node (lf 1302559) (lf 138000118366250) (lf 1302559) (lf 1302559)) (lf 58829040083011) (lf 140203773386943) (lf 8855473069064303984668)) (node (node (lf 88859811120682653817520134) (lf 101166075904008) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (lf 119311307415701) (lf 3326257) (lf 918834384642457654))) (node (node (node (lf 1155211) (lf 137998104625160) (lf 1155211) (lf 1155211)) (node (lf 106114751783085) (lf 828759099465662500) (lf 106114751783085) (lf 106114751783085)) (lf 1013431976714764448) (lf 12214919222)) (node (node (lf 117108525670533) (lf 1130496975293464602) (lf 117108525670533) (lf 117108525670533)) (lf 1144019871287656622) (lf 202317723713584) (lf 12214255668)) (node (node (lf 12819095707) (lf 16845832272) (lf 12819095707) (lf 12819095707)) (lf 1495239061920104516) (lf 3260681) (lf 1144014369366392872)) (node (node (lf 58827026571307) (lf 104465953177608) (lf 58827026571307) (lf 58827026571307)) (lf 1108007568621101206) (lf 3195211) (lf 9371909859828724056118)))) (node (node (node (node (lf 286739) (lf 1080976068271767610) (lf 286739) (lf 286739)) (node (lf 97318390292645) (lf 122052099571720) (lf 97318390292645) (lf 97318390292645)) (lf 14832853149) (lf 3514795)) (node (node (lf 385055) (lf 1130488178260787212) (lf 385055) (lf 385055)) (node (lf 105015777091751) (lf 101166478917674) (lf 105015777091751) (lf 105015777091751)) (lf 13208400242012121219110) (lf 9060565032)) (node (node (lf 85231410240267290920763402) (lf 1130522264463933472) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (lf 13624713411) (lf 8523800663) (lf 15033172026)) (node (node (lf 8265006124671624773776) (lf 1130525565817438282) (lf 8265006124671624773776) (lf 8265006124671624773776)) (lf 7449862223) (lf 3293463) (lf 94565113954348))) (node (node (node (lf 1089541) (lf 139646433312826) (lf 1089541) (lf 1089541)) (node (lf 3154468903) (lf 720658408449245206) (lf 3154468903) (lf 3154468903)) (lf 105784551419033653416149022) (lf 3457393)) (node (node (lf 7600842271574581133446) (lf 1130491477332590612) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 11584834533905444192282) (lf 118759604551760) (lf 11584834533905444192282) (lf 11584834533905444192282)) (lf 15906480301) (lf 139647305891898)) (node (node (lf 18143888187405) (lf 138001058676774) (lf 18143888187405) (lf 18143888187405)) (lf 5973270597) (lf 2089211) (lf 85765799706652)) (node (node (lf 94569074278532) (lf 972858889278226440) (lf 94569074278532) (lf 94569074278532)) (lf 6107603027) (lf 3260711) (lf 9372026947921477763116))) (node (node (node (lf 188423) (lf 9371954913417183887446) (lf 188423) (lf 188423)) (node (lf 8781505959783715651750) (lf 765699902281170976) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 9371950412022486253726) (lf 1105931)) (node (node (lf 1543675923) (lf 1130500273559961622) (lf 1543675923) (lf 1543675923)) (node (lf 34638576148527) (lf 1071975465952673862) (lf 34638576148527) (lf 34638576148527)) (lf 140203907735727) (lf 10469408796)) (node (node (lf 6375612447) (lf 1130534359763107882) (lf 6375612447) (lf 6375612447)) (lf 99739700883462732043010058) (lf 3162371) (lf 94561490010152)) (node (node (lf 819750800901554310) (lf 101166210138120) (lf 819750800901554310) (lf 819750800901554310)) (lf 990909030104334484) (lf 3391803) (lf 100062672142390))) (node (node (node (lf 1155085) (lf 137999446966280) (lf 1155085) (lf 1155085)) (node (lf 132504104607889) (lf 855774093852000292) (lf 132504104607889) (lf 132504104607889)) (lf 6913040483) (lf 14362402902)) (node (node (lf 954848892909928580) (lf 1130511268944838682) (lf 954848892909928580) (lf 954848892909928580)) (lf 1144019320927797406) (lf 16175194289) (lf 14227767348)) (node (node (lf 14966841503) (lf 138001460543550) (lf 14966841503) (lf 14966841503)) (lf 112713566560397) (lf 3244301) (lf 7114014760)) (node (node (lf 90068884478223274941366282) (lf 12348686344) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (lf 6510288983) (lf 3490125) (lf 8855419040162426601526)))) (node (node (node (node (lf 1106053) (lf 117654858416186) (lf 1106053) (lf 1106053)) (node (lf 130304007577765) (lf 693631313126834188) (lf 130304007577765) (lf 130304007577765)) (lf 14832804045) (lf 3506533)) (node (node (lf 1302673) (lf 1130496974353940492) (lf 1302673) (lf 1302673)) (node (lf 7010591510958326464662) (lf 96762392526896) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 1108016365720846502) (lf 981879282806915079)) (node (node (lf 87421711769747) (lf 1130496975964553252) (lf 87421711769747) (lf 87421711769747)) (lf 5704884293) (lf 7986667575) (lf 16107044922)) (node (node (lf 2885984291) (lf 138004682096720) (lf 2885984291) (lf 2885984291)) (lf 130856783569098) (lf 3277083) (lf 94565114003500))) (node (node (node (lf 4630585349) (lf 8855419045659984740416) (lf 4630585349) (lf 4630585349)) (node (lf 7449468967) (lf 101165136658454) (lf 7449468967) (lf 7449468967)) (lf 140202833862875) (lf 3391859)) (node (node (lf 3288473613) (lf 1130500273425743892) (lf 3288473613) (lf 3288473613)) (node (lf 483357) (lf 882809985267433534) (lf 483357) (lf 483357)) (lf 62129856929871) (lf 1008923970718318603)) (node (node (lf 86322065875085) (lf 1130514568285077542) (lf 86322065875085) (lf 86322065875085)) (lf 5973270537) (lf 1941725) (lf 7527091322972686172188)) (node (node (lf 1026915284114751620) (lf 82468740972552) (lf 1026915284114751620) (lf 1026915284114751620)) (lf 14295916739) (lf 3244331) (lf 112157300195380))) (node (node (node (lf 1368199) (lf 8855473103149164445786) (lf 1368199) (lf 1368199)) (node (lf 62125695672361) (lf 882793492593016864) (lf 62125695672361) (lf 62125695672361)) (lf 53332689952801) (lf 117656804573195)) (node (node (lf 3422773267) (lf 137998776188950) (lf 3422773267) (lf 3422773267)) (lf 69823216672799) (lf 1144046262788341934) (lf 475176)) (node (node (lf 4228112407) (lf 138000521019440) (lf 4228112407) (lf 4228112407)) (lf 8043708269824413548682) (lf 3227907) (lf 1035922479140667432)) (node (node (lf 8486322024707295297670) (lf 972868784883023880) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 52232775720983) (lf 3350935) (lf 8265006136212335362102))) (node (node (node (lf 81000834017453136398098442) (lf 138000520839176) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 8855301943827497320592) (lf 828759099599880230) (lf 8855301943827497320592) (lf 8855301943827497320592)) (lf 15369789603) (lf 16107233392)) (node (node (lf 10256777044239291965446) (lf 1130525562596212762) (lf 10256777044239291965446) (lf 10256777044239291965446)) (lf 35738356162593) (lf 974931) (lf 15301640244)) (node (node (lf 10625756950164884652048) (lf 1130534361105285182) (lf 10625756950164884652048) (lf 10625756950164884652048)) (lf 1062970472097464460) (lf 3211535) (lf 1080969471201902632)) (node (node (lf 783720904639398026) (lf 104458302767112) (lf 783720904639398026) (lf 783720904639398026)) (lf 15101272279) (lf 3490133) (lf 8855473083357955145782)))) (node (node (node (node (lf 1204359) (lf 119853881704506) (lf 1204359) (lf 1204359)) (node (lf 1062946280693907596) (lf 76971183226892) (lf 1062946280693907596) (lf 1062946280693907596)) (lf 53332690034775) (lf 3391851)) (node (node (lf 1433739) (lf 1130511268005314572) (lf 1433739) (lf 1433739)) (node (lf 9076653869361651826838) (lf 104465953325118) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 1974501) (lf 963870384875814966)) (node (node (lf 981871590655615114) (lf 1130511269615927332) (lf 981871590655615114) (lf 981871590655615114)) (lf 117111747289283) (lf 2023607) (lf 139652607492186)) (node (node (lf 11476983971) (lf 76970511663112) (lf 11476983971) (lf 11476983971)) (lf 7583965261) (lf 3211553) (lf 981879283881033772))) (node (node (node (lf 4630683653) (lf 1080969471202246720) (lf 4630683653) (lf 4630683653)) (node (lf 12819243183) (lf 972859988790263830) (lf 12819243183) (lf 12819243183)) (lf 140202699612375) (lf 3219847)) (node (node (lf 5435957257) (lf 137998642053140) (lf 5435957257) (lf 5435957257)) (node (lf 434221) (lf 972885277557702724) (lf 434221) (lf 434221)) (lf 69826438324327) (lf 1035947770123173978)) (node (node (lf 990879889489084564) (lf 1130500274902138922) (lf 990879889489084564) (lf 990879889489084564)) (lf 5973352457) (lf 1720444884563640382) (lf 9371864809538799108124)) (node (node (lf 30239724216359) (lf 972862187813158920) (lf 30239724216359) (lf 30239724216359)) (lf 48933972254741) (lf 3211569) (lf 125351439925300))) (node (node (node (lf 106507) (lf 9372026973210245202010) (lf 106507) (lf 106507)) (node (lf 91880723694654925561987088) (lf 972865486348484640) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (lf 1585320401054597152) (lf 327691)) (node (node (lf 10403111059) (lf 1130534358420930582) (lf 10403111059) (lf 10403111059)) (lf 96114251522628260181950494) (lf 1144045712428351662) (lf 11543150636)) (node (node (lf 10805829783) (lf 1130534360165761072) (lf 10805829783) (lf 10805829783)) (lf 981897982089117834) (lf 3482023) (lf 100059450884136)) (node (node (lf 26940786647049) (lf 101166881308680) (lf 26940786647049) (lf 26940786647049)) (lf 1108007568621101266) (lf 3293511) (lf 8043699250522946633782))) (node (node (node (lf 6346382602072256233604) (lf 16844898312) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 12282388627) (lf 101166210482214) (lf 12282388627) (lf 12282388627)) (lf 195719848296484) (lf 94560953106443)) (node (node (lf 963870385950048390) (lf 1130496975696117792) (lf 963870385950048390) (lf 963870385950048390)) (lf 106115288670369) (lf 2023635) (lf 17046683700)) (node (node (lf 123705863954589) (lf 1130525565414785092) (lf 123705863954589) (lf 123705863954589)) (lf 5436465223) (lf 3178773) (lf 119853881704488)) (node (node (lf 1417261) (lf 972885277557686280) (lf 1417261) (lf 1417261)) (lf 1558297154224275530) (lf 3490139) (lf 981890277923356730))))) (node (node (node (node (node (lf 548869) (lf 981896874993221690) (lf 548869) (lf 548869)) (node (lf 24741897609229) (lf 130849266253832) (lf 24741897609229) (lf 24741897609229)) (lf 15101305051) (lf 3375457)) (node (node (lf 253963) (lf 138004682096648) (lf 253963) (lf 253963)) (node (lf 11437512784544503578646) (lf 91264834388006) (lf 11437512784544503578646) (lf 11437512784544503578646)) (lf 61029808136231) (lf 123154362794024)) (node (node (lf 50031738724379) (lf 137999447277600) (lf 50031738724379) (lf 50031738724379)) (lf 1597507) (lf 1859795) (lf 14227767354)) (node (node (lf 123708011454609) (lf 138003608223814) (lf 123708011454609) (lf 123708011454609)) (lf 7449731147) (lf 3211543) (lf 131948912394280))) (node (node (node (lf 1597587) (lf 1080990361923141690) (lf 1597587) (lf 1597587)) (node (lf 3288719399) (lf 81369229738004) (lf 3288719399) (lf 3288719399)) (lf 69825364451407) (lf 3375473)) (node (node (lf 1433759) (lf 1130534357749841932) (lf 1433759) (lf 1433759)) (node (lf 4228341787) (lf 122058139484230) (lf 4228341787) (lf 4228341787)) (lf 16175177901) (lf 119856096297018)) (node (node (lf 18143888236557) (lf 1130534359360454692) (lf 18143888236557) (lf 18143888236557)) (lf 6912925767) (lf 2023641) (lf 85765799608348)) (node (node (lf 55528894341157) (lf 101165002031112) (lf 55528894341157) (lf 55528894341157)) (lf 101553901350691461298487312) (lf 3162407) (lf 9371981911925203976236))) (node (node (node (lf 13221666949) (lf 9372026965513663807564) (lf 13221666949) (lf 13221666949)) (node (lf 12819226791) (lf 84667764621338) (lf 12819226791) (lf 12819226791)) (lf 9371954918371161194654) (lf 3473791)) (node (node (lf 11879456909) (lf 1130493676490096662) (lf 11879456909) (lf 11879456909)) (node (lf 69823350956091) (lf 118753162035270) (lf 69823350956091) (lf 69823350956091)) (lf 110621361578709332299202606) (lf 1080990363466727526)) (node (node (lf 2214846491) (lf 1130514568553513002) (lf 2214846491) (lf 2214846491)) (lf 58829979623499) (lf 1148555360443678942) (lf 9371981903129110954012)) (node (node (lf 88859811120685952419553286) (lf 90164651393032) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (lf 121510330671253) (lf 3359031) (lf 963870381587251254))) (node (node (node (lf 1269899) (lf 137998641561608) (lf 1269899) (lf 1269899)) (node (lf 132504104607919) (lf 792723699068698660) (lf 132504104607919) (lf 132504104607919)) (lf 123709958095008) (lf 475147)) (node (node (lf 85771907383428) (lf 1130500273828397082) (lf 85771907383428) (lf 85771907383428)) (lf 1144019871287656606) (lf 1657386792661942320) (lf 475188)) (node (node (lf 14966579355) (lf 138003608961118) (lf 14966579355) (lf 14966579355)) (lf 1495239061920055308) (lf 3293449) (lf 105557411708968)) (node (node (lf 58827831877675) (lf 107764488110088) (lf 58827831877675) (lf 58827831877675)) (lf 1108007568553951382) (lf 3260747) (lf 8265123229802647207990)))) (node (node (node (node (lf 548883) (lf 1144026463994478650) (lf 548883) (lf 548883)) (node (lf 97318390292621) (lf 130849266335752) (lf 97318390292621) (lf 97318390292621)) (lf 15101305045) (lf 3375461)) (node (node (lf 647215) (lf 1130491476795719692) (lf 647215) (lf 647215)) (node (lf 105015777091735) (lf 101166881488944) (lf 105015777091735) (lf 105015777091735)) (lf 13208400238163494748198) (lf 131950455947304)) (node (node (lf 85232590831888008332066826) (lf 1130525562998865952) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (lf 15235326147) (lf 8523800631) (lf 15301640250)) (node (node (lf 1008911880453079184) (lf 1130534361910591562) (lf 1008911880453079184) (lf 1008911880453079184)) (lf 14966972619) (lf 3162395) (lf 864785690750566444))) (node (node (node (lf 872488965) (lf 1144046255204073530) (lf 872488965) (lf 872488965)) (node (lf 4228243499) (lf 738672806958759958) (lf 4228243499) (lf 4228243499)) (lf 105785658228184424664121374) (lf 3482023)) (node (node (lf 1187857) (lf 1130493676355878932) (lf 1187857) (lf 1187857)) (node (lf 532539) (lf 122058139484240) (lf 532539) (lf 532539)) (lf 1957999) (lf 1144019866924613643)) (node (node (lf 2214830093) (lf 1130507971215212582) (lf 2214830093) (lf 2214830093)) (lf 4765294601) (lf 2056411) (lf 864776894657495068)) (node (node (lf 125355869642914) (lf 1071938082556772360) (lf 125355869642914) (lf 125355869642914)) (lf 6107619411) (lf 3309863) (lf 100062672109620))) (node (node (node (lf 319495) (lf 9371981935014948159574) (lf 319495) (lf 319495)) (node (lf 1450033) (lf 792721500045443104) (lf 1450033) (lf 1450033)) (lf 1843297) (lf 9060024331)) (node (node (lf 1812111379) (lf 138001058545686) (lf 1812111379) (lf 1812111379)) (node (lf 69823216705591) (lf 999917870841004112) (lf 69823216705591) (lf 69823216705591)) (lf 140203773452495) (lf 10469457948)) (node (node (lf 2080595991) (lf 138001058758704) (lf 2080595991) (lf 2080595991)) (lf 99740291179273090748661770) (lf 3187075) (lf 94561892663336)) (node (node (lf 1035923583015338118) (lf 882796790993436680) (lf 1035923583015338118) (lf 1035923583015338118)) (lf 990910679573102740) (lf 3244351) (lf 1144014369366425654))) (node (node (node (lf 80999653353768227677749252) (lf 137999715434504) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 864788446912544912) (lf 90165322760228) (lf 864788446912544912) (lf 864788446912544912)) (lf 7181475939) (lf 15033491552)) (node (node (lf 1237015) (lf 137999044624410) (lf 1237015) (lf 1237015)) (lf 1581121) (lf 16175177905) (lf 14362001460)) (node (node (lf 8191210140627843104918) (lf 1130514569895690302) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 121509793800333) (lf 3260685) (lf 131948912001064)) (node (node (lf 90068884532267570048622602) (lf 118759604551688) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (lf 6510288981) (lf 3178833) (lf 9371927874227233570870)))) (node (node (node (node (lf 1204357) (lf 1144031961552699450) (lf 1204357) (lf 1204357)) (node (lf 130304007577741) (lf 720652910891106316) (lf 130304007577741) (lf 130304007577741)) (lf 14832803997) (lf 3359079)) (node (node (lf 1433745) (lf 1130500272888872972) (lf 1433745) (lf 1433745)) (node (lf 9076653869361651925158) (lf 972874282441424944) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 16175128805) (lf 94567060553772)) (node (node (lf 120407060603027) (lf 1130500274499485732) (lf 120407060603027) (lf 120407060603027)) (lf 6778626117) (lf 2089207) (lf 17046683706)) (node (node (lf 2886000675) (lf 1130534362850115672) (lf 2886000675) (lf 2886000675)) (lf 6510223439) (lf 3293467) (lf 7896071249239915102252))) (node (node (node (lf 1409392645) (lf 9371927879724791709760) (lf 1409392645) (lf 1409392645)) (node (lf 7449600047) (lf 101165136740374) (lf 7449600047) (lf 7449600047)) (lf 140202833862871) (lf 3252619)) (node (node (lf 5435957261) (lf 1130507970007253012) (lf 5435957261) (lf 5435957261)) (node (lf 532533) (lf 104458973921342) (lf 532533) (lf 532533)) (lf 69826572574823) (lf 1035945571099918422)) (node (node (lf 88521223348365) (lf 137999850012710) (lf 88521223348365) (lf 88521223348365)) (lf 5973352517) (lf 16779149532) (lf 864776894657544220)) (node (node (lf 125355869642884) (lf 972859988789870600) (lf 125355869642884) (lf 125355869642884)) (lf 14698602707) (lf 3260715) (lf 117654858416180))) (node (node (node (lf 2751602697) (lf 9371981937213971415130) (lf 2751602697) (lf 2751602697)) (node (lf 62126769446957) (lf 882793493264105504) (lf 62126769446957) (lf 62126769446957)) (lf 53332287299617) (lf 123154362793995)) (node (node (lf 5570256915) (lf 1130514567211335702) (lf 5570256915) (lf 5570256915)) (lf 96111964126363120197550110) (lf 1080995317645164718) (lf 15301640232)) (node (node (lf 6375596055) (lf 1130514568956166192) (lf 6375596055) (lf 6375596055)) (lf 927853687049044106) (lf 3252619) (lf 94565113888808)) (node (node (lf 26940786663461) (lf 1071947978161569800) (lf 26940786663461) (lf 26940786663461)) (lf 48934106488855) (lf 3547567) (lf 8486367065097252634678))) (node (node (node (lf 95118293082253) (lf 16845832200) (lf 95118293082253) (lf 95118293082253)) (node (lf 1080969475564880016) (lf 792724798580326438) (lf 1080969475564880016) (lf 1080969475564880016)) (lf 1876069) (lf 17046757502)) (node (node (lf 84023517546408279781031942) (lf 1130534358689366042) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 106115691389105) (lf 811091) (lf 15435874356)) (node (node (lf 87046201075363972919820304) (lf 138001863196740) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (lf 1062970472097415308) (lf 3244303) (lf 1144019866924613672)) (node (node (lf 95669055742090) (lf 972881979022753800) (lf 95669055742090) (lf 95669055742090)) (lf 15101272277) (lf 3359067) (lf 9371981917422762115126)))) (node (node (node (node (lf 1335431) (lf 1080983764853276730) (lf 1335431) (lf 1335431)) (node (lf 1062944631225090188) (lf 972854491232124940) (lf 1062944631225090188) (lf 1062944631225090188)) (lf 69825498701915) (lf 3441003)) (node (node (lf 1695883) (lf 137998105100300) (lf 1695883) (lf 1695883)) (node (lf 9076653868811560468630) (lf 107764488126532) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 61030076604459) (lf 1008906381149601846)) (node (node (lf 981870491076804746) (lf 137999715713060) (lf 981870491076804746) (lf 981870491076804746)) (lf 125908377247941) (lf 17114783975) (lf 15033253984)) (node (node (lf 1351717) (lf 76971182751752) (lf 1351717) (lf 1351717)) (lf 5436448785) (lf 3244321) (lf 8855419034664868462636))) (node (node (node (lf 10000375941) (lf 1144019866924957760) (lf 10000375941) (lf 10000375941)) (node (lf 16040468655) (lf 972859988790345750) (lf 16040468655) (lf 16040468655)) (lf 140202699579599) (lf 3416479)) (node (node (lf 3288604689) (lf 1130525562193559572) (lf 3288604689) (lf 3288604689)) (node (lf 434205) (lf 1071964470836248644) (lf 434205) (lf 434205)) (lf 61030076833871) (lf 1144034160575987719)) (node (node (lf 990879889489084556) (lf 138001058709546) (lf 990879889489084556) (lf 990879889489084556)) (lf 1477229061658427460) (lf 1720444884563509310) (lf 981870487788011548)) (node (node (lf 56628540153895) (lf 101165807435784) (lf 56628540153895) (lf 56628540153895)) (lf 1531272257522516036) (lf 3244337) (lf 126450951569460))) (node (node (node (lf 221195) (lf 9371981940512506298464) (lf 221195) (lf 221195)) (node (lf 91882494582086001678942224) (lf 828753601907441700) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (lf 123710025179297) (lf 11543830572)) (node (node (lf 1220629) (lf 1130491477735243802) (lf 1220629) (lf 1220629)) (lf 140200686117047) (lf 1974385) (lf 11543199788)) (node (node (lf 12819112095) (lf 138001461477438) (lf 12819112095) (lf 12819112095)) (lf 1679437) (lf 3178761) (lf 918834384642424872)) (node (node (lf 1333091880732508196) (lf 96761721257992) (lf 1333091880732508196) (lf 1333091880732508196)) (lf 999917878962176150) (lf 3342663) (lf 8486421108292781178934))) (node (node (node (lf 7526974222789667537028) (lf 138002265882632) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 3557072917) (lf 999900283486847014) (lf 3557072917) (lf 3557072917)) (lf 15906676933) (lf 94567328481320)) (node (node (lf 963870386419851398) (lf 1130500274231050272) (lf 963870386419851398) (lf 963870386419851398)) (lf 106115624272048) (lf 2023603) (lf 12214288438)) (node (node (lf 123708011454623) (lf 1130534361507938372) (lf 123708011454623) (lf 123708011454623)) (lf 6376005711) (lf 3195157) (lf 1144034160575987752)) (node (node (lf 26941055131685) (lf 111055641034760) (lf 26941055131685) (lf 26941055131685)) (lf 1558297154224275482) (lf 3211615) (lf 1008911876090232890))))))
set_option maxRecDepth 524288 in
private def p26181 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x22be026892116e62daa3bac533027e14bc44a891511ca23f44a3894b0416049c1fd872a8d2b05a404d8b2916ce232a004c24700aa00240cc8695048e18b429688af028a05b40b4816502be0c1417282810ee92d965c48090969f2d3c048483b8c6e16223bbc52d108220f425e883a8eeb01945b28b81129d1dce29687730eee12cc3ba4b898b122e1e31b857697032dec5bac8cf10ee013411580bb11d22dd40688b4f8af22ba407848af848e2c1c004806516ca0154316852d05d20bb405682ef060a0a4c09988af03fa2dec5c0894f04560de4467804d170e02ec130c0910ae6153c2dd8b4f04c12e1e0268379170b08ac5b78881012213845c1c57b04c2156e2ad85c29703233c0a788e896ff2dfc47a815711852dfe0a7815311b52df61158b1f009a014446a4b7b80be01844724b6f818602ec44048af833201040d64009848e01945b280550c5a14b400482e905da0bbc1468293160e0c14056813316de22bc49f88cf129e23a4118814f00be0de40268b1f018625925bcc8e7029e23325b4c8e5029e232a457c94f115e24625a0c065026e2c4a457c1ff127d072e31d858480130024298824700ca2d9410d80550c5a02540a2816d02d205940af81cb00c208c44578b69039a0a345b648af922e231c47088f9124a02fc1c68b4100ca048c092807d007e22ba5b4c62d048e01945b28009039608c4030815f02d205b40a28b6911fe23344ad838d163221d25a0c04d16812c660268033017201640488b190abd2da6316824700ca2d9400481cb02be05a40b6814500aa07fc34a8b6916ef02fc061890a96d308c40308b690b76153c2b98b75919e259c026838d01212da6118825f169f13844b24695851a07320e5c24700aa0734146893e801314c4123806516ca086c316852f003200940148b2503962dbc04a80a9028a05b40af808100fa0d741af8123001205a434a4009804a2c940c88531048e2d9410d806104622da4026800916e6239c4ad895701a20e341fd849f06a22d3c0874b7383ba07fc43f8b71846201842978387093e1e740f685b30aa615d404880bf11be0fec4874009922e238447c89251242034405f800896df091c29682ed051a24645b6c94f03ba21da5b4c531048e2d9410d852d16ce0bb41468293119d2d9e0128b25005214bc054816d02d20d7446688c71186235c46d81ff093e0fec3ce469596ce232a0e5c531048e01945b2821b0c5a1a5414681cb0eaa2da43b5893e960f14b404a80c5160d2da6298852d0f021e2425b84f10f0d247648e886f065e247a3b5c52d03ce1dc425e876a8eab14b43ab8759097a1d5234ac025164a00a400c8531048e01945b2821b0a5e14b41728b0b05da0bbc040807d015205140b6816902be0d7c091835d16d2233446588c511b6231c46188d70456018405f838d07f607fc34a8b1e96d314c410d804d16ce2da45b5c23100c2255c4908909131a07fc05f838d163d2da624f875705661db25b3c8fd127a23944a58947017e08ac02f80d100130e341fd800896cb06740fd4b63890a0ca25b0c2ef02e52d7e29682f7051a0b925aecaed04b92d6e113804f0a5a024458f857705de155c17285ab050207025acc2ef05020b92099c13316912d5e12e8aed03812d56298821d044201a412185e696a708842f3c19b03f516561b6898912fe0cac4ca45598c7a15d2004c10f0b2216542a985590aea179c048800906992d460af852d047a0bec1744b4f8b2a188c2f34b3f81a2013459f4b4d8a5a0ba405682ef06f205cc0488b4b9632166a5a4c52f168f019c08e4b15962a049c03288a6968b14b417282ed047a0c12587c50509f6014c02a829b161d2d0e296815f05f20ba25a0c0d101222cfe2b985750aee153c2a985570b3616442c48175021e10740794b2582ca2c121ccc1db017e2c9402781730b3616842a785590ae6170404882630732265259ec04f03b603c40e08b3b8b162ce631185ac966f03c402c85850c76157a2bfc63d0afd2cd63218632965301a45944b338ab616ba598c645165f18fc30e4b17962e2652596c28f01f12cae2d780910ab615ea590c52f16412ca612181f6835f06bc00c81b6964f14b414782f905c92c960a2852f028e052447b88dd00ce2c82045c08d01162c8e0cb81c0964303740904b1f84ba2c760488b1b8b762c6631d8572962f030c12e85bb0a9e15cc048837d13112c560918125024e23044538b13807e01f2588c38913112c3e29680a101460bb2586c997124d2c2e2968095012e0bb24cbc199039918b64cb852912d115762ae862c960f0c141744997932e2c1c4ca4b09805206b2583c33d110d2c1629782e780ce0482172c2e7014e0b92581c3f30a552c0628e82a10a552bfe287853e95fb190c2e34afb88b217cc31f860895f314b428b85488a6b0bdc17c84f10a6a14a423545f78c8617da57bc18508d5099e1368267015907ce12181f295eb14ec27186410c86189a579c3eb15e30eac1df4aef84be2bb62d3863b0b752bae296853695d3188c2c54ae780d622141c7835c95cb0e4c0564ae386f60e9a22dc41f08b52b86208837695bf12b429b4add8a2e14aa27ec52d10590f9606482fd04ed0f7e1f284fd07bd111e43f83fb1109110e22380a908852b6e20c85368c2318fc3084ad98a0612b456bc4110a6d2b56321864095a70fb41cd8327067d) (q (ReplayFast.packedGroup 6 0x274055869516d221cc0ed85bc8d2b06e428084fb093e1a54364c1db0d3312543aa4695828a14bc434887f029e0d7443580271609153e127854e8cbb013c2bc85ad012213140e4455983da155e04885590b65154e3648bb11129153e2a9862d00b6153c34c862d00b6154c2a780bf009e08ac004865d10e60184048876b0aee155c2d586d90d2a0954298850109f621f424a84f1090e218234ac5310a0213ec43e8487092a13c434a46d9832e0184027822b0a5a07f443e84870f3e2d640e4465d80d2090c0fb81fb03fa2d54108802503221ea45928b5b00be21aa2a7c1db0cba20e40ed80bf009e08ac29680910ae615dc2a785570abe16ac02c86db0db2001425e81c28ed7013c11580910aee155c2d585730a9e16ec296819717162c8c5ad848505021dac172878905de12dc131455380b6013c316822b001214b428084fb0aa62ddc43681db092a241c1c584870d161e043c28bb5096623f43b58b1c976b01a412181f703f607f40c88b5a8aa7057c5a182f9012e06242a9883987020e2c4c145538a5a0be417282811686090c055809d009e08ac297855306ba2dbc0138b2516f602442bb85570b5620e40ed887310fa2ebe0cb8487039120e60278b23038e121c4a245538a5a0be417282811686090c027822b0aa621fc4a380bb03b60184048872b97062c8a33cc6370b55154e091852d05f20b941408b43048602ac0af86790456018c395813316de20e40ed886910d60344027852f0a5a024441c8bc10aea076c1e8855310d611342c88447021d1cae031804f045622ec04885750aee154c2ab85b30b1216ac5d788cb0e562dd25d7c063009e08ac0cb8b23093e076c0f6820310c92dd607888ca917702ec05a886490732dec02780910aee155c2d58b2311961cac5da89468f53075c0ed886e8d93082c10189148cf314b40b4828f164e0b9417682ef013a02ac1218b770f4a2dec02985330cf2239447e80f901b222cc09e8873024a076c364473f8b3e1ca631b85628cf319e43d280530a5e03e4013835d10d623c40ed849f0db119e63d280530a6614bc07c802701b20d7409e86790a9e157c2cd873f10ce22ec0ed849f0eda1df408387288e7f05dc436812502e519e6027822b0a5a15cc2d38091071621f40ed8b8b097e13143c44177809e076c5d7405b8c5a08ac004852d177a016c3d4805302d20a3c59382e505da0bbc04e80ab048624a407c87a511c623ec0a38bc30a6614bc296802701b20d74458813d126a049424f86790e7e02441fd85731272153c224859b089e05da3d4c00900b62ef431685310a5e232441c81450292053c47d88e31686019c58281330156090c0138b55112613c449b892906ba080c2708935093e1ea202dc05b00be0184471892902ca2dd241cc009119220e4026862d178608ac29680910ae615dc2a785570b3616245e288fb02be2d0c17c80ab05ca0a045df8bc0978b20e4026852f0a5a03c4079828107a20b941778179089e110c49c83d912652f0e1c08936978301340488b8901ed2efe5dd8932977b02ec43848398196034441c4bbb8a5e14b41e883d9089a24e25dcc0c301212ede186837690732c9447147778a5a20e43bb84b7107d2ed6031852f0a5a2da447280910aea15dc2a985570b22162408780f707f60f44226894a8b7b2ca40b28b0501b622cc5a48123009e08ac29682f902660b9444a8281006e01bc2b4856b0a9e154c2d385bd038e097c25884b70f552ece0a4814f11bd2ec60ff8890975f00c402c4bad8a5a141427d815f16860a6c1764bab926a121c4c04ba98c7a15aa58ecb1d04bd2e9e1408b22974b238c5d1c48711dd2e8656a860e966b13e459a860e970f010403e4b83970e16aa430cb8310c11e9e25988568f4724d443f8b8b01762bba34ac52d0f461e9c2598694973f051c093809100e22e762b9863b0ad12e6e2968829096620923a2c52f10aa209c083874497330e1c1c58980972f155c5cac57701212e4e31b85d8971f05a43d2852d05d20bb4177828104c616ec2a785730b4e02440e38b8e9723013c0288932971f04244714b8d832207ea5c5c19703852e16243830b06512e0e0f3882697030c2c5bcc3d906512dd6582824316e700940fd4b71848607ea590c06516422de45b6c13311fd2c860a3814911ce2c8446647ad871625521a9c49f06160fec1a947a580ce2c8234ac52d0f4a1ea425e87ac84c3018410180b516f900260048b55165218b434a8261127d2dae2c480f08e57032c0688b2511c9098631680090d2a091c29680610e56098418282e505d20a04149814502da05945ba4b6781a22d3a130c72b0c5a002434a8b55048e14b40af82e905da0a4c13088988edf1e1c0f3876e929f016400180f08f432e0c0484261919e080c118806100aa253c0a782608f3f2e1434cc3811101098602680b504060bbc11880610d321e7c056837904c11e7e298852f0a5a02640c384f112ca112427089670f5a1e7c20f87a08d3301ac34c849f12c5253e17788e9160a2d2400b8025024606b448c80b500722db4457c06f04ba15ac31e85bc8e5718b4004894f0d2b2d54594824700aa14cc297852d051a2d0c17282ed039a0bbc04d80a9028a05b40b280290322066409f835d0d2a22bc47f88e7112e245c49e895b12ae049c1fd82070e5522be0268775115e2dc40ff82031121) (ReplayFast.packedGroup 6 0x5ca3d9c2ab02191ebe06880f08f5714b40b2823d05d11e961d683be823b019c299852f047609bc04a80c7023a2c1406d81428f3b019c299852f002e0114020811f0242056c0a1479b847207ea3ccc0910f1b0dfc1c489828eb3012c05c814902e603c441d859e8ae3180c2b84753817a23ca398c8e10e47031c109826e8e4301940638213170d09065a888e6833b067412081fa8e3f1c4c15886f88e3716f429680a902ce136438cc8db0a722372325c23b03990ab6479833311dd0a1e38982ad0e260a1c29682cf0e35190629985030ea517e611d89968b9b07744704287850e1c4a1ffc533014e02540ad83ff04dd171e29682f705c90a1e14382ad85621eba143c2af055a0a1c2e3895f0b9a23a42ebc15f16a22c940998025002e2d540d645cd968a059447445c7850e1d6429685c705ee173417682470496016c0df85d7164a009400b81b309321c822ebc8e703b621aa2e6c5c702ca05a40b6871911e9171e14387590f1223ac2e3895105fa17342e5c0670a5e04842e5811c8b9b03bc0b3871912e5172e2998025002e036c1ff81ac8b8f019c2978531049e0c0c0ad81210266009400b81ad043a21e40fd81db048224ba1ffc2130285016e02d892a850f0abc14382ad85621eca143c2b10e3e0a1c29787b90a1e14cc2e585d70c9614fc15a841b084a107c39887b70f7606141fa8464850f09ec2e386430c1e14bc3dc850f0eb214c4143828501de06fc3df84990f7a190457f86450c7e17342fc82ad05660ad40f183ff0f1a1cc410f84f700f611e418b87b48c8314bc3dc84fb0a061c8a2e3c52f0f72143c27d85030b8e1904143853f01de1c8e20d8425083e1edc3cc87ba8e3f14b438dc2b10f811c6620d852f09f614b428187230e36107c212871f0e321e661fa83e08f2f15ec048478991d616f44684775919e1d6e2de88e88be718fc2f947598eda0ac43ad472586ba25ba370c1fb128113f617787250dc213f23aac4e110551d4e1f883ca8ea31c94400474f809e2c8c0e08b8d11c91d3617b88e88e4b14b439282c5059e20fa392c52d0ff20b1c3ec46e185961f3236dc4df09a919fe033867e8d970594176467f83f207dc01280a7160919ee0ad81328b7b058c3d2413580ce14bc09a444780ce14bc0178031113622dc09ac0db026a047a08ac0c51681008e011811484b3239424f88f08047093c12c80090046111a12cc0230b7a0964223c92d03b621da214c44710d5109e1d0834713150966594825909f61414296824b05da008c2de829b0f4a2dec0db824f05d20c141778b0f0a5e1d643a787530cfe19ec21484dd09b202b424284df015e06040c38b8f0e4a1124213810711e910a61bc8391072610a458f80c31326262c1fd88f28853042421488f48b7b092c296825905da008c5878b290526124c26a84dd039e137c1bc8393004a2c945bd8b7f0a5a0bb414982e905de233c026893f12ca089406187a084b3008c594824f0a5e13ec2968503028a05940b4816d02be2dec18282e507ce0a042de896112ce09643ac8753084a1d4212cc38904a2096446788e907b21b260688bc08b7b14bc296879b0f321e5c2128966836f08941138928807b0c2c0094023849e008c02d824b168604542de803d0d920a34471887103ba244c02281ad004a06da364c023049e016c08a85bd04962d0c33e86d916522dec29682e505da0bbc054816d09ba136426f8493119224a45de8939009a08943d08699871224ca01ec24b168614cc296813d0d3201541468b0b05da073404d801900fa00f436546998a6604f447d88e311620494365467d8a5a05a414782ec8b7b093c02d824b0a5a059459282ed004a005c1468871035a16d60ee89128613036c59241158e9e0ac43a6408b812a026c589403d807a022c44481251119022e0968127115500f645688df0256223a011c08b007a092c5a18b290a662ddc0118017164a2dec184811503b61ea44368041008a04fc4328867025a1b2a2a7c05302d22cb2011cb2900462c945bd803d04962d0c5bb808b061204540ed87a910d606de299852f0a061b8436f81070d9614a409e80eb036e12041e4430990e6076c36841158496089c027852d032e2d6c1bc84dd09b2121426f8aef1715008e01e824b16862ddc04582270372013c594852f0a5a009401180270a9e0254054816d09ba13641ae848509be04540b2807d16f606b43d487750a5e1d4c3ab8b1d06921e8a08ac023004e14bc054835d004a089c0dc804f022a2dec0d687a90ea61d5c58e83490611153e0138023004a00f41258b4316ee022c11381b9009e2ca4297852d05d20bbc0d687a90ea61d5c33e8b1f06f20d2426e84d906ba121426f83098f46251a045c03d04962d0c1138b290a5a0514042869505da0ba4140828f05de1b645828025002e06b43d48b5d0115021e484814911ad00f62a78087028a089c0278b290a5e14b42de879d0eae1e543d581db0f520424214887310d6065c58281ed004a005c01380cb01b616d40d88ae710ce18dc240887f0aaa21ec184803d002516f62a781450c5a06e428084fb0b7a1b2436c8b05004a005c0d687a90d311b665d988c3028e2312364c62d0a9e16f40a281b90a0213ec3d286d9028e1b2443646d98372140427d86c910d51a560a288fd028e052447287a5119516f62a78087010a18b45948b271686))) (q (ReplayFast.packedGroup 6 0x232a38dc5bd02ca174c468823302b6231405c80890a0a13ec0dc829f0e3e012c18188cd03b60bd434d871a8ba7056c2e987f1170702e45bb88fe8fe3174c04485bd02ca141427d81b9053e1c7c0ad8167028a02a4053804b0fe2076c0ec895112b623fc2f38b410c46162c2d08bc9179e1a923f8c089028a1fc411987629677029c04d8b2303822cde5c688fc8ec7012c4a786030b5e07040068005166d174e0448167028a029c04d804b0ba61fc41198b3b0ec6253c30185af164607045c6894a929f012c2b3858d129d2cee2e987f1046602240ad8145014e012c05c80b1111e04d410788ad11fa03345918b3b01e11d8e2e987f1046602240a280a9014e012c29687630c4615e42d681c1038e002c242809109ba2d2e1c68b108ec7174c3f880890b7a059428284fb03720a7c296876317922d2c3b24b799706071a5a5c15b0152029c2968b788ec7174c04485bd02ca141427d81b9053e14bc3b147f1811216f40b2850509f606e414f815b02ce051404d804b0a5e14b4223890312e602e402c855f0ac6159431d86370c4616142cf8bc901e203d43f780cb08462e3a2e9c71f02ca07642e987f1176e246a3f8cb4b014e02542e9827702b607645df80890b7a059428284fb03720a7c38f8167028a02a402587f100c2065c5a08623179e2f4c5e68bcb0e4624925e9c15b02ce2f445e484ed13312f462768910979f14bc29687ef058e1f225e6c04b02b607645df871f014e02a40a28167011216f40b2850509f606e414f80950ba609dc3f88b410c46065c030809b0a6614bc298849f17962ecc4c64bcb846602242de81650a0a13ec0dc829f02b60514025852f0a5a0e3429c80910fde15dc31b85ab0392121c4838bc98b42162c0a2809b009614bc07880f5019610745c7c11f024605d23f8c5330a5a2f143f8820d1796252a3f8c5330a5a249427689270fe2248a5a5c0a7012a174c13b815b03b22efc04485bd02ca141427d81b9053e059c025852d0f861f6c5a582d1171e2f145e489250a7213b449345d382b607645df80890b7a059428284fb03720a7c0b381450152029c04d804b0a5a0bbc5a58233171e2f145e48915124a19fc10781fb04d222440c884d900ba174c493853905b52f260ad81670a6614b4106894b17922f2e276894d12921fc6233853908aa1fc25e4c20d028a02a404a80a70a5a09cc26c8213129a22541c6853900ba2f1e04882db0af2188c2e84bc591fa083447c4bbf81722ef605e890a971f08cc044871f02b6059c0a280a9014e012c2968b410c46162c2d085d105b61a944878b798a721fe448846a5828a026c025852f0d492d2e044871f02b6059c0b281450152029c04d804b0a5e240c48d80b9041a25045a086230b161684352c0f102e6032c5c740898e3e056c0b38165028a02a4053809b009614bc29686a505060224481897303b607640de81bf0172254448d820d128201845db82ef169613644ba838d093e02444b7857706ba18dc4b683070bb22de25a5c4ed12ea25c41c6845501222d2c0bc4bb7841a25040548095014e026c299852f0a6209dc39184ed12ea127c4b78bb386b22edc1ae46a58e3e056c0b285bd009614b446288d1017208cc5d9830316ba076c17a871b0d4a0b3c357471b8b7a056c462816511a20bd40b388db173a0514053852d01222c7c2b981fd0c7619fc2dd88cb04c6079c26f871b10092ece2de83ff111600bc0b388db173a0594468823302b6231405c81450096029c5d880910aea18f42a885730c76166c2af85690e3e025404d852f00b206ec1a2811f024605cc03782ef03fa09ba1a2c5bd02b62314054809b0a5e009c06580db06ba004c45488d7068a04b403843ff8b7a059c46d8b9d02ca2344119815b118a02e40a2804b014e2ec404885730c76166c2af8135115200c402c81d9118e0ffc3904bb180c20174465820f11152e761c488d48113056c0b280a70136012c2978283088e240c05c80590abe158431d863d0ae616142b58b610112089c1168951128219fc10781fb03fa226c012806f171f048c08f4b6182ca059c4b9814500962d8445b80cd01e62da61ec896c96c305940ad89030172059c4b98145009604d444d805d0f312d764a8828311990ffe091815b0b7a051446388c516c20ffa5adc145012a029c298821f11f22d841374b41845a065c030852d0af216b404881c9090a12fc26e8b40968b05245a4852f00ce048406d853302e2050c06380cb024608b40cb806101e216142c5863b0c46166c2bc85ad02ea02440e4844f0a5e019c090801d0a5a0de425f80ad089208fc5a0cb1113311b2e296823d0d952cb6068814f00c20aac141810d0f5e20ec2c944fd89fa200248bc4ed09a9179e48b893d00d2179a147c28f0b8d2c9e29681970ba60b5c16d82ab0a7220ac47b45d38a5a173c2e986370c0616ac2bd81c9012212141c68b11047e1372585cb0b11ed08360cd820c96270d744904b0b8556253257fc35d12ad2bbe27683e49113088c063820f125208bc118892f12760bdc43dc4ed04ed083e032820f03ed21862968379178624ec415c23f0ff313b426c47d9973a02423e0c0410422066c0d647bf8c7a15d4048467b817202c447d867b11251ef606780cd11c616f446447bb927a0aac4a847b980d206723dbc123024e1c8444c420d80d208340fc47b58e7e) (q (ReplayFast.packedGroup 6 0x162c31185b70b5a15e402f80b901520254053852d032e08b404881c9090a09bc26e81fd03da07ac5a084bf055605b44ba413d8172051404a80a7009604f402f87af0b0a162c31d86230abe15e42d685b70bb6076c0ec867b041e09bc13b872303fa24540cb822d09da07b404881c9097e249a33dc1450152029c29685e7032e08b404881c90f5a121426e895c806b0bbc0b880890a6604fc2e9813d00be14cc0b88089027e012c0a2813d0f5e161431d855f0b16188c2d685db03b2076c2c486370b26034409180a7006a043c08683fb0cf6179c4ad81e302da1eea33dc0a7041e1c8c492891502da2cb448d45db8172051405480a7009614b43b18059044e08b411a80050066179c0e2820f090a13744a6413d817202240a280a7027a1d8c113822d11ce083c472413d8112029c0ed81d90bb500d609180b901120514025852f0a5a00d4311858b0b421ebc07a817507a2113c22188ef07b223d201ac1710172159401a813c8bb71cc447340358b5a15e42998171011204fc05c81450152029c04d804b0a5e00d42ed835906da01ec4bb897903ee0df44a1822d0121176e0198005014e24842ed81db0cf5176e05c81450152029c025852d0ec6071411a848509ba18b209ec533011204fc09e80a7009601640ed81d90bb6248433dc72312ad176e01f80a9013614bc1ac835d06da247403d8b088ba724cc164c333126d02260a280a9014e026c297850509f616f40b2816702b602242e982c90bb60a7c33d892f127223ec5b08b0d125219fc0fd81fd004a00a408f835d024624d403186b505ea2f3c4958bc9041e188c449856f00dd1ad65b0867b02e61d642d087bd0c4622c42b7813500de224a2edc5d302b6059c2de87b90fe21a943c685da8d4b14cc27d850300c223f44a283d907ce119c4a484550d69176e3f887b90592174c0ad816702ca16f40a2804b0bb6250447e80b90f3a02442bb86a50c6e000c5b5479d8f7223f429984fb0a5a140c233894907ce251422a83d9109a0b4440946a58ba6056c3dc88fd017205944a087f10592051404a80a70136012c29785730aee18ec31b85690b36162407886a501960bbc17a811f127a048c13788ad03fa01ba2edcb5b0592174c0b281450096176c001844701e208bc5b245db96b61fc416485d302ca051405480a70142026c025852f0f3a047c012802701960d74078858b0c4615e42ed8091045e073c4b78485170225b23cec15b0f3a2e0c0b2879d17aa048c3f882c90ba61c7c0ad8145009602442b985770af222b431d86370c462f342cd85890ba2080c0f380f511fe25440ba842305b92f56117822512a11e7609187f10ba61c7c0ad816702ca16f40a2804b0a6613ec281879d16b622b4048822f03d2240c233897107ce25b45e9c45507b2204a456c2c90ba6056c0a2804b0a5e14b42b985770af218ec31b86230b36162407880f5019a22b45e486a502ea108c1578820915b223c09a88ac96b7056c5df479d82461ee438f815b028a012c03680b1179a07f40f28207012215cc31d859b16b606643ce81ac979b02c43f882c90ba605940a2804b00de15b42b586370c7a16242ba80f501220f645e5c22f12d91fc63dc82c90ba6056c0b38165028a0254053809b009614bc4b9890f129602e4030822f0fe202442b985770c7618dc2b4859b0b121a9407882ef05ea032c00180cd12b6047c45f826f024604d40fe806f11491fc60b3898706fa264a164c2c902ce0a0404489390f72252c38f80a9014e028404d852f039a00a41ff835d1332127c4c642c98112056c0b281450152029c04d804b0a5e1fc433d892f11f61a645b08b0d125219fc0fd81fd004a00a40cd811f06ba244c091893500c60b2431e856b00de224c107892b05ea08a45cec1dd163d0b262ba859d01220b240b94b0d81121a642e98165125e19ec38f81450152029c025852d00c208bc04885770c6e17645868935093e24ec26e8485170224ca5b0c02f0062224c09a88b0961b0224054809b0a5e0d74499830d065e24c23f8c78d0f72174c0b287f10bb2176c31b86230aee162c586894116c208c41ff8974961b1fc42ec86370aee1ee40ad814500962e7447e80b9161a018c1ff8091176308dc4a64b9d8fe2176431b857702b605140258061045e2efc0484b8f85ea098a5c6c0a9013614bc490835d061a24725b1c7b9132e24523f8c7f11619075605480a70142026c297896f06ba25b4014830707b22d8c0ea4b0d8f720a042e9815b02ce05942de81450152029c050809b009614bc27d852d0a0607340128029023e0d74091890912de251c05c8061045e02442b9863b0b3605cc4c083e705960b141ec88168fe31ee414085d30e3e029c050804b0fe2127c0e98485170225124cbc0a70142265a3f8c2810fe2174a469c281014e028458647f1814e028402581d3090a2e041ff89888ba7022438f85bd11921ee446587f111ae127c2e947f18152026c297835d11aa1c6e186832f11a5174e46e83ff8152029c296834589261372044c71f02b6059c0b285bd028a02a4053809b009614bc28284fb0a5a06e414f80890ba6231446888db017208cc5ce871b17620ffc048888b0ae615d42bb802f0c7618f431b85690aa216ac3f881d9118e08344658197068a072408f84850246137403788dd03ce14e43e747f1814e026c59181c1171a) (ReplayFast.packedGroup 6 0x58414f892f127200d40dd83fb126a0d7449983e700520f640fd892905561f1c1658816837714bc2968bcf058a0b2c4104035805a23ec0b089390d32029c0778bad125e141427d829f0112238c02f81450152026c025852f0a5a00d449d84d909be06ec49481fb03ee00a40fe835d126a0fec1668269125602ec11487a0859b14bc29687d3106e0b3c3fe41bb805a23ec0b08939014e03bc5d6892f0112238c29784fb0a5a140c15581bb100a1ff421283e70ff506ee05380ef005a23ec5d6892f045e02a429680351276136426f816112721a640bd81bb1256071617e892c83770224471805f028a025404d804b01761e840fe820303fe224c5c38912806b00b447d81611272029c0778bad125e0224471852d0a7200d449482ab0e2d00d601688fb02c224e405380ef175a24bc29c82370d320224471805f028a02a404d804b0a5e14b40fd81f70052066c0fe835d122624d41fd8837125a0bf449580bb173900b61668035005a174a09ec333126500b60b680b901120514054809b009614bc09e81c5072e167c2d086370c4615542b185890b5615e42e0802d00b2076c0de81bb11ce256c02f80d10122004c1c2830715fd00b605c81450096000400180f3005a076c0de895b01220f641ccc37f130500b6016895b07b22552016c02f000a000401680b9028a02a4053804b0a5a089c33d82630122070c09184df097213641cc4397838a05b405c8145009605e40b98123072e16142c5863b0c46157c2dd85790b5a170c02c802d00020014017856f0cf705140548095014e026c296822704ba098c04881c303fa137c25c807d09b2229a2e1c16d03b615be4ad845512b10e5e0a280b902f214b40e2816d0112012c297839703b6239c4ad80d101e61074211871c872f051405c8173024605e435a81c502da0224025879900be034433d80f30b8615bc301895b0af6089c048839713251e6647088f50ade03cc06580cd1156011407346b5838a02e40448145014e026c02581d90cf2157c2b1863b0c6e16142cf85bf02f205cc33d88e7044e09740fe81ff03ee239233dc12302da05140688125024e03cc2b7895b114a22fc113825d03fa022a2b7c52f0a5a1074211877e838b04f4140816d017202240a2804b0b8e23a44b380d1038a246433c855f0c76161407983d912c1071604488e900be02e40a2804b041a1edc49f8b3f045a1e6209ec16d017202240a280a9014e012c35a856f0e3e071447388e1041a23945a086230b4223a40b982f7024604f22b7c1450d6a02e4025805f01a21ebc3ac85850b16048c093863b0c4604f42af85790b5a19e433d82f70add19e602581d9006601622b7c8990e422462166c5b7028a0b342b786b5006a02e40b880a70136012c119876303b21fac0fb867901a21ebc3ac85890246049c31b813d0b9e0c0c16b82ab112a1c8448a46798112029c04d81f716f6051404a804b11ce2394139819709da23cc47b838101222e942bb867903911fae2b78145059a02e4119876303b21ad4077850509f60a7c01a8171011202a405385330a0214b43f5871f11ce2384109813f027a09a426c88f7174a12543fb84b30fe91fae0a280b904661d8c0ec81710152029c025852f0a5a017c06887af0eb2162c2c481230c4618dc09e85790b9e0c0c134809105ae136415581070bb61fac25a87ec8adf0b340b880ef011205bc01a80b9028a029c02588e3125e03443d7856f0eb216244498123024a18dc45885cf01162134494822f0fe30aac16b42cd82e203bc044816f0fe2238c4978129059921360fe804b041e0844495891304520774019825d00b21ca42df42cd8ade224c04488e3006a02e40a280a70136012c0b982510b420b341558623125217040fd81f7041e066c0fe892b1226077412e456f8112238c02f803501720514053809b0096049c0b982510b420aac31189290ade07dc0fe802f00dd0946068805f0b26043201ac52d05de00d414082e504a21fc614185b68dc3029c04d8191032e1b82398c33312d916de4b6859d866625c22c9c52f0a5a164c2c886370c7a16242ce80f3088705d41e8844f08850946177852d006a0a04172892f058a0b2c38b403585de02e40448145012a029c0258035027a238c02f87af0b0a162c31d86230ad2157c2bc85b701220944489803300b20774495892d04de22240fe87311125094605c80950136012c1288059005a00bc449872100fa24ac10881b684a30224471805f05de02e404a80a704a224ac390826f112607f43dec02f0e6116de34c893902da24bc17a8861125504f6044814501520254053809b0a6614bc298813d0d6a16dc473871f038a2384106827709da23dc5d98258838b02e404481450152029c025852d03b2064c3b1894f046a180c47b85af038916de0a286b5027a02e4025805f0f5e16142c5863b0c46157c2bc85ad0b6e225c33d802f03b2016235ac0b903b6089c3b145b7809605143d7858b0c4616b42c2863b0abe15a409e80b90152029c29685b70d6a1d8c02c8235000a00cc2ed81c5838a1e7624284dc8d6b02e404a80a700960764137827703fa1e7435a823509da176a3cec05f014e026c0c8800503f62254398c12700dd1ad62bc805f028a02442d680a9014e14bc29681c9090a13742ed84bf0cba216c41681070e91176e4a6820d124d16de02581450f5e)))) (q (q (ReplayFast.packedGroup 6 0x3f61c6855705ca05740b48145014e028404d804b00be02442bb85790c6e188c2d586010b1a16b438088fb1206242447e8bc50a720fec0fd81d90862009459d83d1050203f2380c38d0aae0514025805f012216342d685790c4618042b9863b0abe15a4172815d02d20224053809b0e021d0429c873307f6251c0fb820f03fa1ef4450474180be029c04d894103ee083c0fe87bd11351cce2ab82e502ba051421784551292022405385330a5e14b4107820d027e1d04093867911211c06299852f0a5a24bc49a89290a720fec107813f1126049c3a0469b854e20822e0c52f0a5a25044a3853907f6215a2d6c0a9014e026c297835d00520c340fd8943065e25122c6c50109f61254172815d0b5a0e5c172815d0a66119c0b4852d0b6e14e41558829104611542b8c9830ab3121c49b455785ca05745df442b9656070a1cbc16b05cb00b446c833311a9098629687f8806b029c04d8191032e07ec465402d8a0a13ec077802d006a0b9413082c305060a7c2ab85590d360e5c05885c105060b0c077808902de15c40688283046602a4053809b009614b437f82ab01ee071c0e084850322064c26e81fb0bce24544a688950a721c840bd87da81ef051429785af0b56180c31b858d0b9e03dc16d8423084a0b340bf87e6872f0a0c2ab855901a2017c11982c301de02240a2804b0b8205bc2b88397032607042d785ab0c0618dc2bd858d0b9e024407b842b05b51ad61c589068ae30b0c044816f12ce256c17e82cd0ae21f0a34dc02d006a0b94130828301de141427d82c3053e155c2ac8233009602ec34d86b50b82266402f82330e02252c155875c8e03051405480a7013614bc0fd81f7005207f41ae8b1f070e263235ac04b04660a0c2ab80bb0d36156402f8089028a029c04d86ff0d6a14e41c68bc68d6b2c5c58581fd03ed1a6e05480a70a5a137426c848509be197638081c68ab308cc04481450152029c04d852d09721d3c2d385ab0c7618dc2dd85cf05b614e447b84d909be1f1c47380bb04c5155e141823301120514054804b03b607642ab88df097223a447388e105fa08343a9869b164e23922abc1d903b60a0c11981450152029c025852d00be155c47f8bbf178a065c15587cf05ae173c2e886370c4616ac32e81c90f3a24422abc1d903b60a0c0b083970aae259c17e895a872f029c29686ff0556179c1cb82fd059a1f6c083841f0e6605f43ea4397927e083448c4261806a00b40778089014e165c35a8397120623ac02f826103b607644af895105fa1562130c089072e23ac0168903006a1b84077850509f60a7c05385970d6a0b94025875f12be09843cc89750f8e2d7405d87788f8f02a429680a70ff11e6604488eb00be1b840778145014e012c2978235071a1ddc5ae8799038616bc301857b0bba02443e380b112de226c1fd820f1066127c4a04777846a012c05d80910ae615dc31d86370b7616ac13181c309be12c4242877684c30224475805f0dc2051404a80a70136012c0bd82fd16ba02ec113877912ea0e3458f81fd03ee250413081ff11362e1c48d4779844e02a4053852d09ba136424284df03861c065768262872f029c077802d0b2e1ad41728035011202a42968bad11be0e5c3808779044e08b411a88ff11fa2444594826909b11de604488df00be051405480a70136012c296890105ee23fc05d87791222137426c848509be098c2df86370b56070c5c58b368f6f07ec47e477991fe0e345da876b11f90e5e04488df01a2017c0a28095014e076c0ec890111fe2f142e382f70ef10b9601680ef0112029c1cb859705ca23ac5d688de8b2f05840b6890285cb034402f839705de00d401680ef028a0254053852d0d6a165c0ed81d90ab22eb4172890111fe2f143bcc28104ee2efc1168bd1071a2f041ea8529121915660a28095014e012c3708951123609bc13b820d0e4613b45db81fd1282226c4ba822d01620e342ac4597814e03bc01683970d6a0bbc01a80a9013614cc297850509f614c4380829f0ebe165c113822d16ba25040fd820f0052226c1ae897106ea25bc1b183fb0ef1165e37080d100961edc0e185af0c0617743e3896f07f6165a3e3c0a9013614bc1ae896d060e0f641c483288f6f02a4053852d090a13744ba8799890e25b22cbc05f028a165c3b2c2bb021d18d631f863509f11d7e37080d1028a012c3af81c10b5e180c2c68b6901ed1d7e05480a7013614cc2978531044e08b44a8894103f6083c014889b06ba25c41ba896f06c61d7a380c0d1006a00b407780a7009614cc297852d0a622eb417282810e0224241fd8765044e08b447f88fd041e223c485837506c61de23b2c04b01a2051459d85af0c06163407b83d9120d1c060a280a9014e026c297835d120e00a41ec81fb01ee23f42c5822d16722c8a35ac973175a243a1cbc03501de141427d82c3053e0e5a2b8c05f0466029c04d804b0556041c4a581fb03ee083c0c881fd114a0704058802f00de15c42d7467b8a5a1d94163875c8aaf017c1198145012a029c02581db03b2256c492826f04ee083439184ed03fa252c45289991326065c15580b10702155c0f545d3832e0aac2e1c1fd03d517060b085ad920e15be199890a897323d40b088de872f0a0c29686ff058e1c0201ac02d01de022405480a7013614bc28284fb0a5a140c47188fb175a) (q (ReplayFast.packedGroup 6 0x1644154811285e30bc401687b900120b9412b80890a5a173c1c684b911be23f418182ab100a200424f85ac8973058412b802d00121ee417282f10b9e02245bd8145009602442b985790c76188c2dd85d10b9a14e425c894b05560b5c1408997097624922e6c089005a1ee45bd800905ca051402580910af2188c2e882f105b60a0416c85730c76157c0ae82570b9e17345b1803303ba01622e6c089005a1ee45bd814505561c7c0f389970b9a2df22e7c089005a1ee45bd8145009624444a68b0b02c2266458880910ae615e431d86230b76174416b88d3097707740ff825c85e3012c044802d04ae00243dc82e505e212ea2d6c0a9013614bc29c85ad02c224241ae8907061a0cbc48245ad8152026c29785ac871b1ad41c6838b02c2261a25dc7b916f605142cb890311d625cc0ae878d11a2024406885750c7a16440ea83fb0ec907560a2878d012215dc31b85d903aa0a044b6839787b22f02148c02d0f7225040448b7b0152026c025852f0066065400981ed060e127c3924257805a1ee405480a7013614bc296853102e21d4c26c800906060b943af8257072e0bd412d89751282257c148802903320d7410d896f093e1d5a148c02d011223ac3dc8b7b028a029c050804b039a0a04148896d11a20e2c5b343978ea600b4054852d014e1364004817106061d7c12b87b905ca02242988397097623dc4a685e70436066401687b901122c2c47b8145014e028402581cd12d20a0414882d711ba173c06887678c6e2daa25dc089005a1ee45bd81450152029c050809b009614bc25d8b1f03ba1d9c0e68b630ea200a40cc849f16251d9e044802d0f722dec0a2804b097602442bc86230ba20a0416d84b30e3d0e5e044802d0f722dec0a2804b11d625d425d8091072e2c7a25dc52d096a12ec41f4257815214b405384d904ae09543b3877312e91d9e12a82570ece095412b80a90a5a029c26c8089005a1ee43b98b0a8ebf05c401680a90a5a029c3a984d900120c0c3dc80890a5e1d7c3b78841106a200c41e81e7129a23944a085390216041c167894b02d61d64465476f8f720bd4129876f12811d7e01687b9015214b4053875309b200241728171060602240a2804b0ebe2dec29687a11082200c41e84c1161625d23afc2f512ea20e417a808911d600b43dc8b7b028a012c58e8091072f07742bb891b072e18dc4cb88d10b120a043d747538a621c04278474f973226241c1898e8b7f25cc0b588d08ac7012c01981dd00b2158c31b85bf04be2e3c0ff89408e030ffc01646998ae602422f3c2f505561e3a1cbc91b12be0a444cb42e597aa08a44a040fd81222c742b9863b0b762e3c4a081ff123500b604481450152029c04d804b0a6614b41cb82e502d2057407e84d909be179c01688e311f624bc49c869900be02e4380830312560bd43d081fd03ee24a42338937055611543ff47018f8e03f2016c0a701fa0b940ae83970136012c0168701121e02e43a787c712b60bd43bc8191032e07ec4a547018bce02a4053852d01fa137424282e502ba02240a2809b009614bc3a7870111be02e43a9875d03f600a40c8835d0856018c478475d96f623940cb842a8ea70e2447747018e9e179c05480a70a5a03f426e848505ca05740a2804b00be1c043a98bbd08560e244834753814e026c0c881970f6d1c0605c805f0e9e00b42f380a90a5a029c07e84d909be051402587c70ea61c0404882f51636098a3a9c0a701360e244aa82f50ef206440cb81fb12891d3e0ed870181fa1f1c370c95506662562357c2ab103100b62f380a9014e14b407e84dd090a0b940ae8169072e00b40a2804b0f12240c370897300be02e43c6842b03b61aba2f3c0fd05ca05a42f38233044e1abe3e389508bcf03f41728169125e08a43e3892a81fb0b940b480fd0aaf155c11a8237125d155e49d823312e903f62ab82e502ba05a41cb8089028a029c04d804b01fa24ec47b891112ea2664588805f012215cc31d855f0bce25340fd819b0cf2249a2f3c08911ee017c0a2804b162202442ba863d0b6616440548095013614bc155819703d607f458a811107f6263c1ae8989061a1636197897e81fb155c1728169072e022407e893912e623d42c6894b0556179c1c589868bcf16344a58197011223d402f81450152026c025852f012215d431e85b303e2127c2d6c98d06ba261c186832f12f9163604488f500be051405480a70136012c29781fb005206440cd835d124a26340ec83870856121c4c340fd8aae0b940ae81690a5e14b407e83030b1a1abc2d685e711f624bc49a892b0a721d3a2f3c0a70ea61c040ed81d90bcd1d4e0b4815d0606029c04d852f0a5a06440c986e103f6179c29c88fd128e1d3e17a83fb106d1c061c681450096017c04885770c6e16ac0b4815d060610ac0e08487050225b429c87010e9e24241fd81ba8e0314e43a782f50e0206ea3a7c05f071a14bc29688370eee1c061fd89568d5f0b940b4815d06060e340448145014e026c29688e311d6237c47388e50a72076c17a81fb0d5e06443bb458d85ca05a40ae80fd06060e34044814500c2163447188eb11be239c0cb81db05ea1dda07ec38d0aae0224054809b0a5e03f438f88e30e0209641ae88ef0e830c34399c32f11d91c060448145014e026c02581fb041e08340c8888d11c201740ec8ba30855) (ReplayFast.packedGroup 6 0x5a601f8089005a1ee45bd81450152029c050809b009605a40af816112da0bc408180910af2188c2e8870106a50e3646d83fb11ad0d4e3dc8945055614bc4c4898707f614e44c082dd06ba0a041c6416981de05a416bc16b02da00fc044802d0f722dec0a2804b120e235416b80d10b250bc65e587b912890b5e46a894512da03443d9416982d21c0401f829193120e044c1425186f62652103c6370aa905a6077816d005a1ee4380816902e3173435a4169820e00fc12b8089005a1ee45bd8145009602442ba863d0b6604a4045c123120e049409388b9113e1c8404585c3123d04a601687b9007e2512077c0ef04ae00b4044816f16be00fc4b041038732261a077c02d0f7200fc4a281690e02261c4b682ab1312020e29c852d0e2d00fe16b803f0e0200b43dc852f02e2040c041881d01de05b44a089750b9e127c4b740ef82e2020c07785ad0e02022401687b916f60514025820701220bc414880d106662362041c171020603bc01f81450096020c094816d0b2e094446841298b5a1c04044802d0f722dec0a2804b025216fc0484129810605c41a9408382e21c04082808302da16fc094417181de00fc380802d0f7214bc27d850302e2057c0b083ff128225d42e788d107ce0f644b7849f07f62122081c10301de00fc2d68701011200b43dc8b7b028a012c22182f101221c64103c52f09f614b428183e7040e18b2178c0ef007e095c044802d0f722dec0a285750c7a164408780d105e22342221c103007e16b43808089005a1ee45bd81450096042c22180910b7e1c660b686b5928208c44ba45bf805a1ee4054809b0a5e18b4118894b07f6251c1ae830d065e250a221c03f028a14bc29685730aee18ec31b859b0b120d4c20d816d0b2e16fc221875686a715dc31b85890ae618ec2cd80ef04ae00b40448145009614b40b78b5f12020d4c0b98b590f5d0d4e07780a9013614bc46d83fb11ae1c6c1ae40ef807e16b43808089005a1ee45bd8145009603bc0b485bf128225d411880910aea18f42f285cf06a625ba2e7c03f0152026c297835d03ab0cbc186896a820700fc3808089005a1ee45bd804b0a5e13ec281810702060a440b8815d02be05841ff88d107ce25044ba83d90462212424f81d48523020c0b68701010618b40b4802d0f7214bc27d852d0a060f9c09482078462232c4a583d91092130c4254129810605a412b802d16be16b404487b916f6051402580910aee18dc2c488cf0eae0f644b34083824600fc2d6870104ae022401687b916f60514025894112ea240c1188125024e024445b889b0aea1c84045863d123607f42a885b3052100fe2d6870104ae022401687b916f6051405380a100960b0c2e680910aea15e431e86230b2216cc30082d7025205740b08083007e1ad40868741001a033c06881eb115207f42e78115118e081c44546b5805a1ee4155856e81072dec297852d0106208408980d10e31020e58582ab1196252c29c83d9086100fe0918089005a1ee45bd85ad028a012c38085cd01220b5c094816102ba15e431185d10aea18f42d9859104ae02840838741007e1c943a986b5010607f43b940838152025404d85330a5e14c403e80830036010c1ae83728d6b140c27d83e70a5a1ad445382a911151d4e3dc85cd0e4217e435a88a7050214e416e47258a0613ec1f3852d00da04ac35a88c1055222a201fc0a1014e051401680890f722dec12b85ad0e021734025809105ae04a40ae81610e820cbc2ba863d0b660b0c054809b0a6614bc29885cf0eca00fc3a9877303fa022c44e872506e91dce044802d0f722dec0f581ef032a249c24f8b8c8ecb0284053802d04ae0b0c3dc82d7025205742e780950a6201b410f876502fe09ba3b2c2d7025205740b0832f0a0613ec1f38335066626444bc83c507f11d0628184fb07ce14b44a688cb0552252a2e7c50509f606642fc81cf0532126c1f242d78e020224054809b0a5e173c3a0835c82531d940948089005a1ee45bd85ad028a012c38085cd012215e431185d10aea18f42d9859104ae025405380a10556043400681eb03fa0b5c24d82728edf23f409288b28ecb00b43afc7b90adf0ccc4a44129825215ba2e1c1950b851d5e02580f28ea702a404a809b0a5e0d6403f88a107f6229201fc047007e0cbc44e4725861a0d7216bc1d304de0a0417782d68d6b236c45f88a501a204ac08645e78a06106c27d83e70a5e14b4410881707f60f6446b45cf805a1ee404482598e3e096447b45cd845e2ec20e6c281039916b638084bb87160df44ca43ff8b2e25cc0af890e85e32d7c4674257805a095c178895107fe0022178c02d04ae0bc43d683ff12b90bc612b82f112a912e624f81f103de0034160810c801f08bc155800f0022044c1a581f085e3022401687b916f6095c49e822f028a012c04885790c4617442bb86370b12022412b88e7005a1ee449e82ab028a02a405380a10136012c29883ff12ba0bc447f84b912b605ac46680d101e209441408123024a049c45a8897132e086c04544b98f7224f411782ab0a5e14b429c882105ba0fec140895706ba0e3601481cc85e313ec296850302ba058446683e712b60aa61ec8539102d095e01683ff04ae022401687b916f60514025800905ca0bc42cb890311d625d44a0897302ba0e34468809101a215d40ea863d07f6))) (q (ReplayFast.packedGroup 6 0xa0414982ef16a2232c1f388fd01a20f643ac8bc1020e2054261881683ab01d41ca806b0a5e09b42b180ab04860d740ea896c8adf0cbc4b5456384da00f43168395005a14b422185630aae08ac11a82e912560bdc49645638a5e01ac0fd802906b60d7c0fb81fd09f6140424a8b4b02a6017c0258531012215cc31d85690bde16542b7836d041e01ec2788593083e158c3a283a70ae1158e25984b71736041c3a140758b2e0e54035852f00ea02ac1ae80290ac608e42ce81f88b5b02ec05e89588b3b00f427d852f072a140424a806b06ba0c341ac858d0a72164e299852d0a620ddc278807b0b26041c4168829096220ba2c9c52d0b2516362c689888ac700f42b1894c80eb110c03a85978f721d7c4a24443817602c405e894912b2083c4514075807a0b0c2ab84fb0a5e0e54280849500d62d2c0a9805f009614b429880910ae618ec2b484430a72158c0fb81fb03fa00a41ad835f00ea041c4168829096220bc278820f0ade1656017807280eb0d7c0fe804b012215cc31d856909f6140424a852d0a6201d42b7820f00f613c42c9c74b0e9212c43a3456f91460ccc44f45638a7200f427d8501092a14b44a28929090e0a9c414444380d6017c297894d03ee07ec0fe802903360d6c493835f0b2a00cc03988a687ff0f4407f4395807a0fec4c78b4b02a6017c4c580bd072a0ffc4a3844312de091c11e893512ae15560ed876a88870fec4c5898f0a5a14c41558539088608ec2b1444387f6263c29c82ab0a0213ec2968495175620a21ffc98b131e14b42988243047225bc27889570a721384153882e872b0fec4c580bd007a263c5a5815300be00b4025852d072a110c4a38231012215d42bb85790c7a18dc31185b30b1216ac2e883ff00aa15544b782ed05020a4c3d7838c8aab262c4c7852d0a620aac29c86ad015a1554064856389e2255c270882e8aab262c299852d08ce242422a882287ff08c4016852d126a15544b782ed05d20a041ff4555926a065c118815300be0aac29c81eb05720b62221c04b00d206740fd89350322066c11a892103b22eac2154395807a0e521ffc04b1646076c4b182f712ad0e660ed826315da2c8a01ec03d05af264c19989868113012c1c48b970111027605d80b1112d022602585ab065e24c44a9819703b6070a03cc20103d500f601e8249047e088c055809d07f6054c02f852f00f20224085c35d061a042c0afc333067225da085c2a91305040e0cb80fd83b610aa044c04b0a5a262c4ab8935017a0dfc0cb81db012210ac2b984850c76134c2dd84df0402097a03cc03d048a022201ec0fd007a00b4299852f0a5a14c4081810b09b213740af806b06b20d74014802100360c34056837700f2031c24b81b105ae0d4e19982a9865e25e20afc52d0216137426c803d01fa040c1fd8153005a14cc4b7815f13160ba41c680d104ae2d440b48467121211543544257805a14b4176828112ae124c1128935032e2cf20b4c26705ee2c3a085c03d01fa040c1fd815300be00b429984fb0a5a140c1bc8391130225bc0af898b05da0f9c1c685e7017a0a0406883d9083e2f04409822508ce2d444ab410387f6054c02f852d02061364085812904d9042e016852d12de262c4a382e9017a0dfc034819d03ee24d4134895703b62ed2081c05f020214cc04f8379072225bc4c58947017a06740fd8935033624840ec8bb512ae083c5a888a1121204fc093872681fb0b0c01685330a5e14b4298810b03c608bc081806b07220d641ae84d909ba00a4010801b061a137c0568377015e031403c80c70926125c0d880fd123e241c2b1895481fb054c02f804b07120ccc4918937121625640ec80fc82070fec081410b87f6040c094808981122512081c03f130100f60848107021605a40818257049600f44b9425791b600b4296803d12e60bb4174828105de1d644878b4312cd040e0818257049616da12bc53104ae01ac297839106b214cc1ae830d06ee006c01080290252040c016852d09b213740568079018e125c0d8826d05ae0ccc49189710552256216bc96d123e2554154c1ff004509b62b7894484af040c1fd81690216041c016852d071a25bc12582ed05d20a04177875912122d0c4b14169821604240b4803d12e6092c33e8966807b017c155894b00d20674122812903f624e44c68191033608cc49280331326012c05e837b012215d431e8551007a261a0b4c053020605a44b6824b005a14b4174867d07f614cc297853102be01ac1c8835906ba02b426c830d04da2c1c1bb4169820605a4125859c82d314c41fd815f00d614bc1c883590a660d74186837700a600b405680c7066625c433e8b0682bf25bc125867d12c5040e1fd82ab020625144c0812980d209140fd80290a5e0e441ae410385560222077c245129102261fd852f007e01ac1c8835d00520ccc4a4824503f500fe199898a805b022401f80bd11e600b401f80bd1305022e4cc83d911b900b638085030116058427d815d07ce057c01f80bd005a1ee44a488d912e20aac4ca89930a5a0aa2045cbbf007f022401f88ef007e022401687b916f605140258169011605740af816105e2040c04885750c7a164446a894512da03441558112811703bc16b8701007e0a44094802d007e03bc0b682f104ae02243dc8b7b028a012c04885750c7a16cc4b682ab0115) (q (ReplayFast.packedGroup 6 0x2244534345805e02f405880bb007a00cc4c58959114602244a482ab093e015c3b641a98b2216cc0d4420f8a0213ec107893685b314b41c0834513110aa6035852f071e0d7418682a882170cd4197897a805f14bc01e802f071e01ac08542d780d614bc1ae830d00420d64298823b015a031c570402f805e15bc4c0802f0ade15c20f8c2f5100103be296882a805f00bc117815100be012c04885750c7a16442d980ef03e206a44c041f181de00f41268989052207c44c042918a5a0d12130c23b04c107c6297803d0a5a00b41268449089e00bc117805f02a2012c04885750c7a16cc2b9863b0bde0aac499819703e20d1c4c482910592134c26f8ae313050b2602584850856076c4aa4291847e0a42160c15100be0b5a148c24d04c22622126c393131108de16081ea81df03bc017822f00be054402580910aea18f42d98591007e06a6155822f02a2017c25c40ef807a14b407781a9131e0e4c1a241a9846e092422140ef835200bc117805f02a2012c04885770c6e16ac2ba863d0b660aac01e841b0a5a03bc49a8957032e076c0f88b8b08e21284244861d0c7e191429d877081df00bc117805f02a2012c04885770c6e17642ba863d0b6616442b9863b0b76078c161803d005a14bc296800f066600cc077844d089209341e88329066a121426984df126e25644c881db08be2e3c4854237805e08bc02f8151009602442bb86370bb215d431e85b30b2200f4007833301dd06a601e852d03520b644c741a9805e08bc02f8151009602442bb86370bb215d431e85b30b2200f4007833301de08fc4ca40ef805a012c297852d006611341e88329090a13744ca403387262652017c151007a017c0178033010604a425d8290810725141be8948806714bc296802d071e11341e8806b06ba0c34183802100520b0c025826d033a04a40fd8557047202442bb86370bb2163401981a9126500ce0258329065e121c498402f81de2e642cb80ef046e054401e826d005e020c0a8805f126608dc02580910066028c0d4c0690aee18dc2d585730c7616ec11b802d009625540ed81a903fa07e4012819103820a0414180f911a906a611b825f09c2260a019c06903ee07ec0fe8191033615cc31d85bb0b4608dc4aa891f03b600cc0d482b704b9020e034823700be054402580910aee18dc2d585d9005a020c49a8bab12ae076c0e181c703220044140828303f60ca446b80a307fd020e02f82c900eb0c2c034804b012215dc31b85d9005a14bc296848706660ca41e8844d015607ec4ac819101f900be034805f0096024411c820d011207dc0fd81fd032200bc4c085750c7a15442b9863b0ad2017c025891f113e00cc041402f80be012c04885750c7a15442b9863b0ad200bc01984c3126a224c18580748987012c24381d9085500be2ba863d0aa215cc31d856900be012c4908891061600bc03ac07500dd03be01e80ef098516b62bb86370b562534034819d12760b0c2ab802d0096176c11c81d9032607ec0e0801f004a0a0414180f911b903be296839301de0d16124834481df0b7426380ef0b2b15bc4c0857186f6260a2b7c38306fa262a263c229046624aa077c2dd0726054402f804b0a5a02442bb86370bb216ac0778945072b0d0c122879c8687012c499894512aa01a412281fb03b606440e140ef8a5e14b40168393089a0f44025803f06160ca4242833301de137216ec52d05b30e4c41542d781a20a0c5e0403d807a0b5a138c9391332140427d8987041f1254082c4871049022611c820e81071654037834300eb0414009403d80ea00f4044808304e200242db4271807a01d40448083047616fc0eac97102bf2d7c4b2408382a6017c1558083047616b4041823b045e2d2c0258091098615e429c86230ba20752041c15f017a020c4ca415f845e078c5a5804b012215e431185d102be130c29c81d585b209c4296853109e207544ac42718a5a14c4278882f09c2096e199895483ab20bc12d877082bf2d2c02580910af6180c31285790c46174402a84c30a720b7416c828105de057c02a8531098e137c13b80c70bf2087c138415f890a074a044c075072a00f40ea815f011202ec05e8971047a2562044c03d072a01d40ea815f0c5a01ac29780ab06ba0c341118b4b02a6017c2b7823d0b860224243805a8adf15bc4b6415f80d614bc055835d061a088c27d8501092a2d2c0a9805f009614b4155815f012202f44c189950a721564414415f844613ec280849502a614b42bc86230ba2163429c82dd1052057c3b881bf126d07560ea85710b9f02e405d80bd12e225642c9cb51121515c603a803d03aa18b41188b4b02a6017c02580910aee18dc2c985710b85016e02d892c8ae316ac19985708b8718b44b689330aaa25522c9c03d1696017c0a9807503aa18b4118804b012215dc31b85ab0b2616fe016852d066616764b682e905ee25822c9c9830ae308c4016804b0a5a24dc4b88197090e0bb414081c883ab00f427d8501092a01d40a9805f0a5a0aac11784c30a7220a40ea80bd0ae1075629c8b4b009602442bc86230ba2075416e4563861a031c1bb41d58a7214b427d8501092a20a40ea84870591075629681d51265130e4c48443866626520eac1bf0ee101d601e8b4b02a6017c01684fb0a5a140c03a862d03aa1ee44a28941048e0bb417480090886) (ReplayFast.packedGroup 6 0x16740a3415f8086001c0af823684c30e4c4c942378086001c3dc802f0096017c4b882371291010e003823b005a010c0a8814716a21cc2021c043000e08ec3dc805f005a14bc296826105da0a04149833309860a44316834d089a0f442e2434d80be012c4a5834d04622d92261c33304c2001c016852d04760bb4149828105d22d7c5a880430f7200bc299852f0836173c233862d09b2241c0b484550d750986021800706660984148896d0f7200bc016852f0a5a261c224898905ae2514155881d05e3127c4c0426180be012c003833305e2024413084c312d909860218261000d130e021800704761ee402a802f020200b4297852d0986032405686a70d8614e458544c38af2188c300841b000e1ee4017852f0a5a130c29c8821085e0aac22a88fc8087001c2ac8b5f00850d36025834c8b9f017c025893f046202442bb86370b121ebc46745ad82a225b22acc33312da001c3dc8559066600bc29789890b5a2514155881d093e261c1c789808b5b14bc29685d28ab3001c3dc802f00be012c1c98361066625b44a28237855608bc04885750c7a16442d981110226003411b436182a2054c4b9435185fa21ea1a6c7af11b509b6016852d047a0ba417b8b511201001e016852d000e08f417482f704da2592160cb79012109b6003823d005a14b417482f700870ccc4b04007800e25c4003804306f203bc4c1838b1329010e021800704da054402f804b01de155c04885770c6e17644ca8559130509b6017852f0a0213ec296809f01560e4c1c78033130624dc4c58495090e214c40d8857093e0b1c259826d10622154135c26903ed010e003893702a2017c025804301de155c0488557005e00b4297850109f614b424a85cf0582121c35e88531036215c15585390966252c1358854858315d431e85b30b220544017805f0581010e0a88007005e017c025852f0a5a010c2ab80910ae618ec2af8993126e265429c882105562524106867912450b062d682ab032e04f611b8110808702ac0528151000e00bc02f802d0096141427d83911316264c49b8983061608cc04885750aee18f431b85910bb2003c5c0832911b20f4427681d507ca0a5c07f400f8a5a0c1a003c731000e0de41be838101de2622003c00f000e03bc2ab852f0a5a00b422683d1066624cc16088d507b60cf44c24007801e0e4c2ab813d00be054402580910aea18f42f285b30ae618ec2b4838f0156027c0178333049a26040218351069a127c0038360801f0ccc007896c8bbf0dfc4c3400f801e0ccc017802d01de173e297850109f614b44c38989092a14e442b882110b61b0425882ab10ba2514135c23900d207dc13580ac801f0ccc4b68333005e012c00785ce8ba714e434d44318a7210c22e7c02f0a5e14b44c38933131214e441082ab128a083448f81d90efd003e0a883790156027c02f8391130224cc11980910ae615d431d863d0ad216442d985e500860d34003800f06c3251404481f7113e07f403940438466026404f805f06be0d841b18977113e022402189450ba602022d1c9290112224a261c53308ce00bc2978999122216b422a86ae860f121448b41d5814a03ec01ec1510156027c02f8025019603640fd8113021e0aac3b7402f805e173c01e81d5130500f626185a3052200f40048306807b00bc261803d0a5e14b4016844d03aa168c148862d07021ee41e8805f04760c1c1768b5105020a4c0a385c5928a235411886c88b47075401e802d0986168c31683070b8a15c629884f10a0213ec296893312aa12540ed84e10ae11716297852d08921134299850509f608f45a882e905da11ac17b83db0535170e0488b8901e5168e0ea84c301de168c4aa85bf844e24ca2d1c4c301de0754183856f805a012c296824b05d20bb426c84dd05de0a0426f848512aa24cc0ed865c860f0754017896c83ab130c01781d506660c1c148800912e10c1e19981d5098600f402f804b060e18b41c585590456176431b85770122042427d8501092a14c449b84f1090e12ea183c33303aa14bc261856f060e0e0c197803f00d60d7418689788adf24dc1138958860f0ccc0ea803d0a5e14b401684c3089a0f44017804b12e2092c17484d909ba0bbc26f8485060e24dc4ac832903b6177c13185d50b890c1e183830b0b2e262a0eac02f0ade0ccc0ea4147820214b40a386d912060a4c17645938f7225222b7c4c3005e00f402f804b01de18b41c583330ade15642ec86370aee02440a3859d0b26240a2cecb5112e115662ac8307061600fc2cbc52f0b1b01ac1ae456f846a24da2acc38b0a5e14b4016844d07a2012c2ac8328898700bc01e850109f614b429883930c5a130c4b689830ade2554278800909c224cc24a81db0ae31e0c3c384bd0f1515be016852d015600bc2ce84c3805e00f41c9862d0a0213ec2968531066625c4261895909e2002449b8495090e076c3c0878309661e12261c02d0a5a02ac017833312e20ba417b896489772e6c413422b845608d4495420f8a6614c4036836306ea14b4405880f097a2022017c02f017a083c4c144b985060d1624f87cc841f00f401780b9016202f445180650176256422182ab015e00b4297852d068a1124244820f06b2242c1b6845f0215122602a823b01590d1601e838f0689083e077898b132a127c1074443914602244a443ff929a))))) (q (q (q (ReplayFast.packedGroup 6 0x1c7c016852f00660e3c479898b0242127c01281fb1291156627d819d0a02125412680070a5a140c4ca88f3126e264c24385bd0a7223641f382c987b2213a12dc4fb0a0212544a582d1059109361bc80a5013e0674003802d009614bc05e8333049a00bc12d87b90b9a0e5c2de8121004a032c4a288d500c20244325857705021d9a12dc00706660934017819d0aae1562126c0ab013e1c7c126838f05e2096a2acc0bd06f202ac04f802d009614bc1cb85bd0242009406581fb128a24cc46a806105062d3a261c3790e3e012c1cc8061012215dc31b85890886127c49a834311ad110e02588dd068624ea1ccc3790156027c02581591252232c031828301222e245ba4397800e23ba1cac15511ba235c1a5c49f11950d0e14180f085b3244409988a685a325342438928859314b44a68929119614e414187f6833b16dc296823f0ff206741368007005a14bc27d852d0a06027c1bc8391072600bc164833311e609844c585bd0242018c46c83e701960f64425881105a20b62164c007072600bc1bc80a5013e09b411f802d009614bc12d88ef00c208bc2de81210122235406585770c6e162407882c9050624ca16cc2cf17810b5e1198928833b06742db40c780ce2d24090801d01b6031c056419d84da0674077426d800e00b405c80b1017a242c451813311e506760038393005e0de4052809f033a08bc030802d009614bc04885770c6e162413682c9066623cc13085bd0242236406582cd87b203ca164c007005a012c29788ef0b7a048446a8025019603c4140864a84db0674030822f000e0e4c0178379009602442ba863d0aa20e4404f82c9066609b44c542c980c2001c38f802d009614bc4778933130204840cb834b0196036c00980311171067611f819d0f720aa44a440c7818e03240a142a9800e2394033833304b5054e003802d0a5e23ac4a0806702a5067607782a9047e001c04f83910726067412d8159005e08cc13642a9816202f4221426d80c60de411f8007009602442bb86370bb20ccc4798261001e16f45c088d884b7001c016852f11de054c4a2419d800e00b429788e302a624a20acc007005a14bc478894702a72dcc090402f82aa056446d85bd11e9001e00380bb017a25640178007017209b2094c92f0c5a14bc28084fb092a25b42438852805f001c05e80b1017625644b88443055600bc088c52f0e15020e025839880870bd43fe40078086260c003804307060e244c582a9132501e60dd82cc80b704a42ca4007800e00bc03c8083022218b4004805b0a5e140427d852d0efe1df425e84950ef5023e4a48243011d04460418079008600b4296824b05da044411281530502017c49b8293052223644c1826101a2053c1cb415380f20444112802d0a5a020c12582ed05020ba4177804300be012c0ed8b230b5e169c301863b0af616ec048826302a6137c13084d88223020c12580790086023e016852d05da0a0417482ef00962524034819d165207ec49b81fd0322076c1138b568107010c4b88083011e010c003802f055614b42978821103a14c427882d71329020e04187b900862522047c043011e017c0258079000e020c3dc82e5012215d431e85b30b22164c4b88043005e017c29782ab0d4e044c088800d019e048c0f581fd040607fc45e88a312460a44022809900f9020e04180431305035603480910ae618ec2dd82c108560a040c881bb03f207f412e40838086020c003802f09f6140424a852f0a5a14c449b84f1132a121c2618854811f05444b84083810601e4021802f0a5e24dc06a8970810701e40218937129225c41198069048a07ec0fb8151032207f412d40798086001c4ac4043800e01e41bc808f06fa0e044c482d90ade25541c0837d06f62624017852f126625b44c081db0252010c04140d785560a0c3e440d583b6010a02dc1db00b501e6199800700f2035400485710c59035606a833301ae25b43dc80070a6201e42788333005e14bc4c4894509c20aac40f40d781aa001c298807909e20ccc01780d684b7017c02580910aee18dc2d5802f03b62c7c0e08281037508ae297852d09c214e442e40d78a0213ec4c4849504550356003825a80f30ccc016852d00f2092c17680d5051a258206ac00712aa03542df856e81ab00b4296824b05da0a0402f804b072624cc4c381db044e054c5da80910e56251203cc333000e00bc02f804b0ab203543dc829105ca0e4c1b0896d128a024415585750c7a16442d98113001a01e206ac3330b5a0ccc4b683330ab212bc003802f00be012c297852d045202442ba863d0b220d0c155881d1042044c00680d701aa0b2440d84710a16122c31a861885930b244994343800e017c02583330ab208a404885770c6e16ac1a189450a5a0e521a1c007005e017c025852d013e02ac1c98361126625b411981db012215cc2bb863b0c6e16ec2d58343090a135426f8b1d04c607f40dd81f705022c8c4a243439266012c5c583428ab3001c4aa44c38f4e214a115c4e104550d3629c848710ad0b5e259881e846f256c1ec88cc845714bc296885d10b212f442a41b7845618b20afc1b7045a24aa0a3c4850db5010e1558768800f00b40038043028e260c0a3837907060e24297852d1326262c16b8448828f0de4297852d06fa0dec2ef844905ae2602021c007047600b4021815f02a2) (q (ReplayFast.packedGroup 6 0x1ee4164808b00ea14bc0358007005a012c27d852d0a62140c04f898912aa23bc4a280bb0b7a0484030802706ba0d6c1bc838f06be02444c184f1130e0f9c2b984e1045614e431d88510bde10741d3409f8a5e01ac016804b013e0ab4090809d004e032c1ae8379071e03f4048806100ba232c4a5889502661a9207ec04b0aee18dc2c4833311b20b344c9409f8b7a0ab2045c391052100fe2978005000e00b4296803f00eb00bc1c7844d0b2e0d6418685bd07b6042c477403f833a131c003803f12aa23bc49980bb0b7a0e6201fc005006614bc035802d0a0a13ec2968503055a16f4090829f004e0d74199838f11b224dc4ca899307ce0a0c29c83d90fc900ce003802d0722165c013830d160a23b419788ee800b00cc4c0809f000a00cc38f87b91312127c4a2400580660e5c2de800502aa2352002c19d013e00cc2ab8397013a16f4002848912a9001604f8557033a00cc1cb85bd0a0a13ec14f803f000a0e1c12840058cfe07f4031852f00ce00b409080cb1692048c04e85bd009602442b985770c7618dc2b4855f0b12110c03a800516c201bc4498059042216d2002c063009602442bb86370b5615cc31d85bb0ad207f438f81db04be2c7c25881bb0856071c1a3800503260a0c03988c70422222a03ac04b119a0d0c495403f8ae22622019c09f033a1c7c03a87b90ab216f404e83950ab217343a7808b007e14bc033802d0242032c2de85cd0e3e012c2968063046e02442bb86370b1200cc22683d101e5022e2ac852f00ce00b409080cb0b7a1d3c38f804b01fa018c04885770c6e162411b825b093e022c079425b80960b344a542378696237207ec04b128e235c4c6806107b2170a057c957127a127c4ae4075813e06740038557015e16f403a802f00660d6203ac19d013e155c057809d0e9e03f4199803f132a24dc03180750ae103f604f8557033a02bc03385bd013a14bc0168121004a032c169874f00960b0404885770c6e16241a9809f033a155c05785bd058214bc033802d0242032c28284fb053e02743a780fd046e19fc0fe825a8583140c27d83e70a021254031898f11ae26345d583d90d71096e0ed84fb0a0212540258593163e2c742438b9b058a0b0211bc95716ba233411b8063178103f605780670b7a0274297802d0242009406582d30e9e012c178825b05b2255c0308197175603f2169c0ab03f6130a057c4fb0a0212543a780070a5a14c447b855911ce23c44718487015e13c447984bb09c20b4c43140af890e018c00388e703b602ec296807511ea14e43c24033866600ca04fc09f0522067404f80af072e16f404e84c712aa24cc1ac839987322352057c09f0522027c15685bd06b2067404e850509f6131c14f80af048a0bc44ab8489926a235c1ccc1db05061d8a1acc007005a14bc27d852d0a0605540a5802f118a1134224845f07c5027601680b901762db404e42f186160e0c03184c70a5e019c0168121019616f402580910ae615d42bb863b0c7a18dc2af85510b1216ac08182f106a723245dd80f285e314bc033802d0242036c06585bd0096065c0098031116a22a40ed82831645040e2978067005a048406d893d116605dc49440af8a5e019c016812101b6009c00b801d004a16f429684dd09b202b40fd8485092e02bc081844d0892190419283528207131c00384fb0a0600bc1f3810312ae24d446b898d03b60f6414187608207012c03183830666252449b810312b10ab6003833311e5027e0ce8007005a012c297809f014a02ac1bc839304da00bc12685bd0242009406580db03f60b2415689551302235445c8063012215cc2bb863b0c6e157c2c4817701e2073449942ad8156027c297802d049a048401280a5055a0b9624981ce85932f54172893c855b02ac04f852f005a06741268121004a07ec06d80cb0b7a001c1c9802f04da0de402584c70732018404885730c76157c199826d126e22f40bb8958849b001c156419d8b6e067401685330a5e14c412682c90f7208ec063855900d60d641ae856309110b261268007005a14bc16482f100d60d74477802702410bc6164819d0aae093438f802d072e031c11c898905e216f44a388cb02aa15c62978067005a048406585bd0e3e012c0318387093e24a4465828301e2162c3118579012202e405888fd0266225216cc007005e14bc033802d0242032c2de804b129a266422180611696162c311857905b20242164c24d000e00b42978571049a14bc296802d059211341e88449033a155c38f84fb0a0616742de80c707c608e422f826d0b4e0ccc01f849f1291169e01685bd0e3e012c46e894d127624441418b448b3b1d3c003804b11ee238c4788559090e0c2c106832911c217740c981d90c0616bc0e142c9849a001c016852f059215c6035835d004e0c345828732859313ec0ce8501092a155c126871f005a141429685030e9e0ccc2b885bd018e0a7c1f3823904b601842c9849f1756263446b85390591164e2978067005a048406585bd000e00bc46e808b12760a0c5e082d9817202c416c40c78a6614bc0634559800e0962126c19d000e0934019802f0ab21ee42e68983014a1ee42b885bd0a5e027c0168121004a032c01983790c960a04136899311b225241ec8061178115ee465875911f915c600388f28ab309340198559130500ce055809f000e) (ReplayFast.packedGroup 6 0x13ec14f80050a5e21c443488790852035a003c023000e003412c403d81821efc0d44033893e09c2006c0050a0213ec438887910fe221c155849f092a041443e400781de00144358393000a002400388848013001443f400797220de4003802300122dec006863d0aea17fc04883fb06f2032411f8053000a141427d8881074a10b41e880ff06a20a5a006c3930b6616441fd8005001a21e2003c00510d603bc01180090726001c019803f007a243c0608260807f262c0608908807b0aac29783fb0e1500ce4b880c112050036155800d027900b6002886d01822202011c00510e5005e4a6850109f6251424a82d10b810026004822f045a24ba004c2d71281001e5c8839306f22dec04885750aee15e431e86370c4616442d585d1000e002404c823f10f500360068197022624d41fd893880130e4c0028009050221ac002887900a6001407c8429007900261778b91002e1fc400488e2802f2e444978009847e14b40cb83070391001e2bc86230c0215d431e859106f225044a388e51292252c47e83fb08aa10b41e881d4800b14b40168005000e005c12382e905da0bbc14082930012008c5a886d900660e3c06340238012005c03a80048013001400b802d0a5a091c176828d05d21ee401f8083060a04cc5aa80090046175c2a94009802e00140418009005a00fc033824700aa2d2429682e905da0a341828181015a0e4c1498007119a055c4ad4083807e001400b802d0a5a091c176829305020ba417787b916a2031c0428033072618b201fc005002e00b4296824705da0a4c3dc800716fe071c2ac4017800a00b4297852d002e01ac12685bd0242009c1ae80ab071e0ba41768bad05de0a040194017800a00b4297824d00ce04840128b710a5e0934033802d0242005c01285bd007e001438f80830c5a02bc042813316aa008c0d68552810f188c2c14085800e1c7c34a849f010d020e0028309005a2d242de803f000e021404685330a5a092c17482ed175a0bbc140869502862c84019839309b215bc26f8333010624da019c52f00ce00b409080cb1692048c2de800700661d640ab890e806723140a688da800f0014047826d000e00cc03ac08b001100ce002808f04da001c016852d048e0bb4149828105d20bbc3dc806b0a5e2d440198b49024201d4063812301960e442bd82310c5900ce016800504da027c003c08f00d600b4297803f000e0484013835d01560de41c881b701f9001e047803f000a001c025850109f6238c47788e703b6089c019862d092a0e2c243875d0d162ed2047c26d000a0274016852d048e0bb414987b90206054c37082250552023a0a9c52f02a6019c016812101962d240918005061214b4176828105d20bbc38f853316a2031c2bd8143046207a40f2862d0e161b7c1c9807b04d2119c3828715084e1c320a9c005005a14b417480070e3e1564472822503d207944738b5102a613640b482690d21054e47988df118614cc27d8503072623d41f3846717a623ba081c005013a00b4296824705da0a341748055009614bc0818067169204840658075060a0604056837902a60244030806302b1054e002802d0a5a091c1768281009615dc31b858901e20014016852d048e0bb414680070ee901d62978067005a048406580251692048c002852d048e0bb4149828105d20bbc3dc805500962d44063857b01320de40308b4d012201d44624103800a0274016809f8a5a091c176828d000e23a204ec0050a0a13ec04f81030b7a0274085c7ab0d960bdc14d4103817602e400280070482237a04fc005005a14bc28284fb0a5a027c11182e905da0bbc140810300ce16f45a48121175a0a6c091802501960bdc0fd815f0af5040e002802d0a5a088c174800711c6089c3a688e6813f0014016852f013e019c090802516e2040c01f871f009614b4085862d015e0e2c1c38bc3097e12d4260894503b61dc40f387a28217040c1bc852f013e019c016812101962d2409180050b7a00fc296824b09ba0ba41768bad05de0a042bd856f0706095c46b4103813e001407e824302060184031894682071c7c01f8005013e03f4121824b015e18b402580910ae618ec2af8103093e155449a40fd8a5e019c0168121019600945a481230b7a0014025852d05d20bb45d681fb05de0a042bd8061012215cc2bb863b0c6e166c2c4817301e2231204fc03f000e239c47888e3013e0dec479409f83b6001c4788063000a00b4025852d01222ed42bb855911ca18dc12585ab174e0bb201fc005000e00b428284fb0a5a08f417482ed05ee1d6c14d4005800e00b4025852f033a0014475878900ce16f4090809d004a009c065803f12de0d744b680ab06f20e441c7815303f605c44b9806102ae03f4048403f800e00143c488eb0a5e019c016812101960074012819d013a1c7c031803f125e1ee44a082c9093e18b4124809f0216055c4b981c787260a42085c04b00ea024204fc38312d901d602585770c6e16240e680f0807f018c00380050f1223ac2978067005a048406d88b71692048c0ce809d088e25440bb85610c7a15ac01f8149120625c4099889b06c601c201fc19d000a2544003878911d614bc033802d0242036c45b809d02ee157c31d85850ae6089c03180cb009614b404880f306f20e141e8844d12e500160ce8007005a14bc2968005007e))) (q (ReplayFast.packedGroup 6 0x18b429884f101de0216002887311020aac24f8754801b001443f8085013a00f400380050c5a03bc0068885070e131c0a8850509f60fec29c8079053e057402f8005012e03140c4818f024604dc2278867085e033c302810f0baa166204bc52f0a5a1afc07b88bb012e02440c78579089e188c300842e810b001443f8007007a001400688710c5a03bc177804f010a001421488850a7214bc296877f0f821ea2042c38701de131c0a8805f01ee028c05380050852221445d8539012215e431185d10c020b6c218828107a203fc042400d807a0034011409d80120274053809b000e0c0c01e850509f603540b5829f013e07dc07b8211015e23ec47f88c511f20a0c0eb867b020902be0fe850509f60a7c03c84c702a2017c29680af05ea02fc3a8834901fa040c464804d0f4212cc153880482071d44296804f0f422c7c25981d70fb60a0c46340fd9276249c02781d7163d02be28284fb053e24ac5ae82f30209027e28284fb053e0c0c26380af01fa23ec47e8911118a0a0c04f40fd80f2054402f82f5017e1d441a48237009a02442bc86230ba203f424f89290506041207ec1511276253414187f0815f02bc3dd84fc81ab001c01e80fd12ba03544ad409d800a21fc003803d013a03bc07e8103000a21b2082c2a70f85040e263800510e218b40a8805f017e013c1c380910aee18dc2ec82f5000a14bc2968103089a0f445c2887c820701a400280ab03ee07f43cf40fd800e0c0c01e80050a5e14b4443886d0852221417a8539106d03de034853116a607da06ac52f0a5a0fec29c871c813b001c181803d007e016e002888710e621b424f82ab03e100fe263852d015e24ac49e87bb12ba1aac4168801059606a431e85a9175e255201ec05b000e00f4034824503f6066c01f8191098e141427d852d0152057426e829f090a03bc0b0815d000a21c421488850f5221a402781bb0386034414180f680b714c4003803d00d209140fb81fb0336088401f80c5003e131c0a8805f00b602b41c98b9101de091403481fb033607dc0fe80050a5a21c42148b6f0f5203540a38b1c807f001c01e8069048a07dc0fd819b03fa131c0a8805f000a016c43a800510e221b45bb87a9009e0bd458f403d807a02740ae8161007e008a04ec03d000e141427d8303013a05ac14f802305560014438887510da21a417a82830f8500f6002803d10fd03be002887481af15e4048409d800e0c0c021c0050a5e21cc43a886d08520aac021403d800e00f204cc37b1771023e1a38790807b131c0a8805f000a21c4440887310ea013c061837b0556065c04885750af218f431185910b6617440f581fd040607fc432886f00ca010401e8115018a219c03e80cf0246043201ec2ab02a20014299852f0a5a21b401e82f50726112422687f108d60a0c1ed8868800f001c0454085800a14bc296887110d2221c214888505060212046c02d0121020e155803d8a66119c002852f08522214440886d08aa2062019c52f0f9a1f241a387c4800f001c017401780260274037400789f6001c05480ef0a021254053809b0a0a14b400b8935131e2eac019829f11ae0a0c3e587f30fee0aac16384b3128e1f5c13587f48067262c299852d02ba05ac4848467131a115429c885e802f001c05480ef0aae13ec28084950e9e2e4402f81450a0a023c14f801702c200cc03680890132020c046803d0b450236141808d0556232a041c083013f0aac1a2409989f6140424a874f00be24ec46e899513122444585828301a203043e58327178100ce27d8501092a1d3c5c885330a5a14c41ba813f0066026449b889311f60d8c10781270e6a0b3c39e40998a6214cc1ba8109020a03f2019c93b11ba2654453811105060d8c15587c4802f141427d808f053e001c05480ef0a0212545c8805f014e026c2998531006605bc00b820d011207dc0fd8375013207f40c880d1013e035c08183fb0212071403c408f800e02a4077816b011d005e00b894a8223017c4ca83ff0bb624441b180b700722e7a003c007011700144354007800e00be0028878800f017c017800700d208e40fb81fd011208340a8800510fe0014443838710e2013c04541098a6214cc1ba852d0506236444588d506c6083c24382cf1089040e04481e30a5a03f408285a3020624da07ec52f01fa1fa2082c52d090e260c44f810386c61f8425e87e281fb1fcc1a387de813f017c46e899507fe176c4c480d1013d023e27d8501092a0014297852d10e2221c43e8429069a2212017c00510d6001443c805f005e001c034823903ee07f4044820d1722165404740d79326261c49288a5013f0c2c01c8363016e01cc009809d840e15b204cc5310a660dd4297852d071a23644458363100e210c16787dc811f001443f808b800a21c4440886f10ca08cc01c8363016e01d63ec8072800f140427d8007005e09640a8896f125e2504316849f092a25b4094848702122092017c07511d60b74017407585ba0d82003c00510f213ec03a8501092a008c12c8505000e0a7c155808b126a235c4c78bab05061f2a045c02300ea0964155850509f6001c14f808a811b0a0c46a88dd046e041201ec937007a23ea045c00510e221a425c888680670aac08883fb00662662042c5390fdd020e28084fb128a125416882a70f9501d6002886b000e008c16e803f8a0a) (q (ReplayFast.packedGroup 6 0x10440c64041808208641b880808073089c0eb80b50072082c08c411b852a13fc14e411980ba22ba03ac05d00e90456027842a8227052458c40238292008a088c1490ead01662978ae68097012c02c410f809e0702039c05d00e501be02e806e80a30144194410d809e070a079c04d01e503d602680f481e30134078407180ba01c2085c6390c35042631c8612820b18fc2f541038c6e160207fc63b0d3102fe31d80be81fb183430540fb8c1a17f207cc60d0be903de30685ec81df18342f140d58c5e1882062c6430189033e32186168197188c2d040138c7a004a063c63d0b49031631984f88027154400940bf8a9a004a017c0b9009600ba05bc51b160501a603481f2816701ac1aa408180ca0202057c06b06ad029e02a81d0813f01540e9409d80d207ea04dc06903e902662968548812f14b42a340918a5a152a047c52f080502362978404811314bc200408580a603e203fc06500fd01f6032807c8107014c07d407980ce046a02dc0670231010e033811e801b0d04006403f80d21e6a01ec005110500d6002887c805f1ed402c402d817605da00cc4a90a6d003e0b0844c801b001c28284fb001a16f4085400d800e00342e38032801b00cc140800716a208f4031852d05ee0a3c17486d902da003c0168281001a001c11e852d05ee0ba40b6809516a20a3c36c801900c60014438888510e60e14116819704de07f40f6803d0b6500360078007047a14b417b82e902da2d4414786d900c60034016c20d01122ca40fe800510d621b4214886f10ca034401c8127016601bc08785690c76163a006c007047a14b417b82e916a20a3c36c809b000a21c4439822d093e0034443400f800e08f429682f705d205b40548b51051e1b6400c852f1192230c462803511b60e341c2802d001e20cc157881c805b001c147823d0a5a0bdc174816d11860e345a888c50a6614bc044813f1116049c39d82af0e71003e031852d119608dc11684dd11b212140608b2b0391001e019800f000e0014016887f10f2018c0ad8b490262048c09985bd000a21d443488bb10ca219c114804d02aa00dc017806f0ad618f42ba8099110100be00281fd040619fc439402d800a21e4002887f001e00b43dc82c90606001c03185bd000a21d45bb886910da01340aa82f5005e219c066803f02ce22141c280910ae615dc31d86370b3616240bc80f101e60a0420e8078807f00142de8869009a018c297852d1692048c0b9859f0b4218dc31185890af203cc04883d106f20e142268884805f001443988750a6204d4432821d04060a943c7402d800e16f428284fb053e003c18182a280470334078400f801e08ec3dc8055000e16f403380050a5e141427d802302b604cc064802f169204840638131004a0de432581cf05320bf4137849303fa05c443e887f10d22204432886700a2018c0aa80b7006e0d8c03a4023805e001c0808023050e003c3dc800510fe21cc01f849f110d008e0078007000a21fc01f8887000a1ee4439849f070e08bc2de8869009a21b40a580630476220401680910aea18f42d985e5004604740fe81ed002206541a7886f06c61c8c43240238af2188c2e885750c7a154411780050b7a21a4026886d0296018c14080670a5e0bbc16d8539110a059c09085cb10fa032c06d886f0616219c0ca803b0025003e003800f0b7a141427d829f000a21e40ad813302020a1c2de80230067001443b402385fa01e400285330a6221c443f886905060d1c1ba8022801f00bc00385bd0a0a13ec14f800e804700cc3e84019809a013c464400f82020a1c2de8067000a14bc296887110fe21b4434804f0466018c0a58283001a221c1c3849f10e619fc1068089047207ec0fe886f10ca0094059803900ea2c141a381670fde14e4442400d80c6013c002823f110200b41bd80910aee18dc2d5800d039206440cb81fb10e5003611f800e800f022c01780230556010c00680070f720014297853110ea021400c805b0ed21ff4129879304360664041405b800a071c2144019800e020c00c805a810b001443a887f0a62221c278808480b71ee402d80c500ca001443a80550a5e14c41248083033221bc10d81ff00fa1e4c0bd8ae50851020e124805505c9016e002887510fe14cc2978531043a219410187950f260dd40474043801a001c3dc805b02e2008c15581510f722dec002887f110e06a431e887d0aea0c2c04180051102221c24f8387019208ec021826f03fa07bc2dc86030bd20e7c1a7405b807e001a021c00505fa21da01fc23b0a5a124c48b4023800e1ee4011400d805e001443f8007001a0c0c3dc800510ea010c0e3805a801b00bc004800d000e1ee45bd803e81071d3c04880510d56127c4c4403f82a21ee40b88005110e21cc1c3849f05561aac0d4803d8c7a15d4046400d800e08ec296800d07261fe2006c00510f2001c3dc8005010621ca003c08b005e001443f805f02a2001c263803d013a003429884f1012e18b41c3803f01de027c002888109c2029c06280051102058443e818f08be0cc444140a7800a2204299852d0a6221941ba8363101a0b1c42340338a5a00cc16387e2807f001c01e8097007e14c427880850c59025e263815100be0bbc3168387012e03bc04fc069000a21c45b78881009e0244270879f0ae607f431d81f90b76066c3d48262812f) (ReplayFast.packedGroup 6 0x14c281852d09f614bc1f1844c859728445028331141901d61018074801b028c04982768013029402a80210b2e003400442c98a5227a2162c29f00160fdc11242c194aa0ccc52b401980420054192801906410ab64f3832b13d90aae1998ac08553280c09bcabd06722b1a01cc0a10126062c0c78123026e0bbc01c8a1e854f0a0c55b42a3808a0a8c152425380aa2a241298a86854b29c419e8a6e853f0a7c4d48a27067a28a42948a2285470764343429f853e0cd41998a250a5228aa14fc29f00160fd414e429f80a626944d3829f0a5226b214fc3d70cd90a764d683311355011624080448537024c0c7429980a22a8a08fc021002a047a116c481045906c6240821303610a561b8853685270a4c520812b142d0a4e096812514290a4623f8536851f193c07f428d83b2196a07ac283046603d2143c4ad00f60dda11dc2f9031d08ae02a89d500a626dc29185410a3e150c11d822b13ed09c6204853684db008400a84a508fe0c8a131c05d00c6194c4cd836d13d506ce32681c4817f09844f4400b801614a405f400b817e002c00a801f04da0fcc131849b093a196c08a86710cc206cc0d28a6884db09b40058021002a0ccc19c8263093a0c9454f426d8016008400a866b04c6127419286710632279a130c33306722a7a120c24104c21a1a12fc021002a11fc192422b85061a8205fc257001609ac1158055002a007c05f83331512196c13181d9093a097a05fc021002a280c19589fd04c6126c24e80bf0229085602a83331512098c24d821484d728441998aca84c719bc1d1867484c312741d1868e84bf06cc538425784ae146c12842418932127412083a30d4606fc363425984f2096212dc05513a229840ee8a76849b146c126425380aa0cc419e89d084870fbc1f586b28477284c2438a02817f0934192400b817e08ec005825b04a6090a12dca0b0cb6028c0498015003e096c0ec81db14e62a640d9849d04ed096e02a8a8a84a708ac12940bf847608ac0058055017e095c545425988da07042898b34817f002c11d822b017e095e1218253849a094633783ed0cd9093602983b107c5090e33783ef0cd5090634f81bf0d8908ae05280a10a3608aa11ec48703ae1a2205fc00b141602fc00582a1002a007c32d81d914e606cc24c82148477002c11d8ace842b196c10a8664847708ec1f6866e8477002c11bc05307be19b205fc00b017e014c1ef805515662a9c51c8a7f07ae14ac28c851d0d6e1a740df8682817f0294050852b017e08ae28b844a844b007400a80ea80170894293852900160fa402a80530042005411583f30cde19dc335850b08b2181c56a853f0a760b0c25b829d0cea199424e865b0ce20c940df831914f108ae00580a1014a112c2948aae844b14a400583e9014a02843398499046e02dc2258aae836b005400f84a9095a06d2005c529001508560df867281a3103429b400b801602dc068849b1546045633983270cd9034605280a30142024c02a8aaf14fa27b422284090cb6076c0ec8a9114d609cc10a8aea8017015402983f901a2002c115823a81a3008400a849d064a2a8c02fc9ed00a30cbc550401183b60764532400b80aa014c5578a3714fa08ec0058a9d05061992005c9ed00aa29f45518053146e0f44050801d0a8a2ac411a848707160894521805f029e034417d8a910176076c005811500220142068c053146e053c02f89ed14a202e4068423b93da015453e80a3012609dc548823983b6196a11bc66f0ce205c4335423193d20764534422f93d2076c547422d802a007c0d9417183ea05c2115c2df0235002e113800a844b10f4173422383fa080c04d89da809b01340ab8796843b061c233413f827e05a406d82e6843313ac57c420f87621494284420d87960f3c1da8322840f0c640fdc46f08f107e629182df012107de1db83e683d70c5c23c40d5883e035427b84f509422cc429d40d5883e03540f541f587de0c640be41f388da11e41b281f181ee18520f7c52507b907b6259819188de064425041eb883e0ff20f4c4ad00f60872084c1090c5507961ce84e283c70fd405f41d595aa14f20e6c0f9077d019e20c837480cb019403381cc83a7103c1f8817683a3068c0e7c46f08f507362098185027d02fe28d852a809f013c0c980be81a303440e241c988a6115c50641c782ca016a0b0c41106d614da064c0c902c202b205ac05307bd005e0268063093e268c50389d7135e02d401b82030616065c0668016838b01342e140fb890206ca07ac14916ca03d206ac0fb0c9217ec06a84b3094213cc29d41c3883201ec0a141c188da11ea0ddc0fd0c9106de20783c8835b0edc04741a981b6016a0cec3b3079106561fb8182832311e40c4c1090c3d060e20483b3079505f62f9861108f213dc1df417b8be60efa0bbc3b1079505c63048458805711d4239802a82df0ecc044416d899a02b2086c18302fa02b2005c04f0bba2e4c5998b9500160432022c045036505a6209814282c7019c21c8435015a007403c415f876e02220aec5210131056e0b1808482b3055414180f082a710dc23141518996025a0a6c521086e02420a5c16b0109051e2528536828b1cfc0ba4041808214da09ec0f3039615f209ac01f035904ce20a853682530a0415141278a42025a090c54504960baa08fc481064904762fb83fc8233)))) (q (q (ReplayFast.packedGroup 6 0x2e40018031006a037c049805500a60444080802f001a29ec51a813904c20524026841302d20104118400d820200bc004833d00f2000c05c80490276052400682f702ea167c41d8129004500be22780ec801b04440048101067204f4001833d0276033403c80b90062037c051802f05de00341dd841701c2050c2be80870e46072c2b281590cf229b2006c003001201e40808339022204f419e813b019a00bc1778149017200d406f80a3012601240108015001a09bc25384ed03860c8455a8abf0a6e08cc141838108262d3c0768656827b14a4129413b80a604b2017c0b9006205243ac8173005e0a0c2cf81d9156a040c53680e10776047a080c11100f20024001805500a62a8c5438a3b019a040417782f7054e1d62080c101148e028c049826f04ee129c01a80a1003a14dc20682e68203015454380df0146040409d87230519044603c865881ff052406680b90092157c2b281cb01fe032c0888175089e108400540798006028400e8123024a01e402d8a46825b14a451e40798006048c0048339027a0cf40968079143214a450f40798126005403f807d095a028400e807908160a7209ec125024600d404980150526291401c807e82732a8c076866e826b093c12d81d914cd005e00a81348013000c4f48017001103b622a800a8137024c00a821100f9018603081970025002600480a10126008400a809b07760fbc1de89f9064204e409e80ed0822062a09ec05307d2028400e813d0cda19bc4dd83df086601e209cc09b0776008400a83bd13f20c8420c80ed84be0a7204dc0df013603b44ce80350126005409c807f00fa12b429b836f14020cdc4fc413d9382049432c413987d2037c335866d082e05da076c0531366033407689bb029e04f403a40ed81420074173409b87d2014c0c186b107be106c219800a802f000c02989b313d20f440768a010592280c1ea8337140a005c4fc4075806e04ac0704017822611ac02a89d100a626cc01a80df014a028c0508093002a007c29b801904be11fc4ef818307960834113844d15b205841b88075013627fc4ce8155029e27644fa89bb040615140b186970246005a089c021002a103c16b4075940200d406f80a30092005400f846b0a6e006412f847f13be0f2c10680c315b20d7c0b08371013627fc4ce89d906f600dc03a410f8a0e0f32076c9e907a20944004c5291405000e00185290011006627783e48013006400482ad13d102d60e389b8809b051402540198032013419c80b481d3082c039404d809a00240018529153d02d60048298809b0ccc1978009000614a45504045878614da01cc36f0529002600480198a52000a004c00300120f144d38a2306662892004c00900660062004c003078600e40048225144500e61e18225134d0026010801500060f0c1908419003a0ccc0768a248007000c111841b016a007c10a8009007201140e48253009a2b1c52d833908aa0a8c55e404d80a6090c19d833d157628ec1e383d50d61011620d8009007202d40228243066a0cc41e9832d0d620f1c4fd4045883602d402a8053003e0934197833315822a2c51f804507b229cc0ec86828073028404981390315002600e80150826103c07440038446106c05a805500a6007c004818f042a000c01c83890226278c50589b713aa030c113832b07b227f432a8045009a272c599819303ae043c14189f708c60284049823b0499044e20d80b508c6094201cc41b016a014c5008a03136611441ea84630d65000e20d80b500a6000c1298039067a28ec54a83d5058900e6129841b00a6007c5638a97147a0ce41bf81db044e2af402282a508c600e452d84550cae044a001c41b016a0154029833506662a2c51f8a99071201240ab83d90caa02ec0ed822701fe07142af800300950b160ed8682853f00f429b429d806a14da10ac215053a28a419e8a26853b0cd41998a2a842b0a744d440098012063e16980f581ea0cd41998aac81eb2a9419e8aa28013088c004841b0a6e063c23280f509de003207ac41b016a0bdc10a80f504a2093620d80b500a6270c50589b708aa0f6435940f58712106c05a805500a60124199833514ba2a2c51f8ab901720f6432a80f4842b106c05a81c91602094410a8ac68393106c05a80531382280c0e489b307aa1aca0c7c0a101260bf4231818e8447028c14f800b058a088c00282cb06660cbc19a82cd049a2b04556846b07ca09b429b42cd85b22b02126c22305960a7c1628335065e0ccc0028021002a007c5608a990a6e011423f8a73064612b41b8824d14410b2e14f800b058a088c00f825305960cec19e8abb008a0a361468a6e859700140518021002a007c5528ac706722af416c804508d629c429b826d08fe0f941918a97095a0dc41268a1e849f093c0ed825a84470b14005829f05960b3416982231406280419b89f9003e01144e382d90146008400a846b0a6e09b423f83e50646277c1b884ad049a2672111c2d305960b340518021002a007c1118a0b065627f416c8045139611ac29b826d08fe0f9419189e306e212b44d0824d8416197a111c2d305960b340298331065a26d44fd83d705b2028c0108015003e11ac112853704da11fc1f28323049a27841b884ad0d26088c4cf42d9804200541e382d788220c82169c9e913de0cc44f642d1894e14da166c0a50142) (q (ReplayFast.packedGroup 6 0x212001c4d301561352000c053001200040018013066a0ccc51f401380a626dc19889b4801b1044575400b875a05ea000c001000714a40064001800600240008333066a0cbc5608113000a0034051846b0016006454c400b80aa08e454540038012002c20d83d9046d0006000825700120004196833113f6000c1eb800d01be044c23584630cda01544e980a50146008400a81d3086e047c19289c9093a12641f284db13c208f450740018002270c0048a0b065600bc4fe866f022611aa000c00d0012000c505832b06fa27f400b801f0226004c011801d019a01240788b4f0b0e017403180010afe2684504836d0099008e01e80a30186278c00cc0190a6d007600f8a0b014200740ab814f004609ac4de843505cd008e0048a0b065627f400f81130006037c05280a102ae09ac14f825f030605dc226401381420a040068003019a282c004837d0026028c02a89d5050627dc175801f065627f40898463086e08ac09080df022a0a7c24a825f0a0e0f2a00fc0a100060034066800914160df4009829a802f01544ea80a3044e08d44f18aef1425004e02a89d500920bf417c89e313ee089c061828302aa19345a7400d8012000c0298015003e00344d880cd13da0cac1be89e7005a055c1ec803113ba004c01b803b133606c44e24013807200d4006800300a626c406689ed00120cac4f3802d07b2005c2c3857f004601544e680330092010412f811f138a064c009830b13d60da429b404180a626c406680df0142024c1dd80e10246062c0e9866c807300340c789ed00120cac4f3803300420054190832307860a4201ac0170b0e15fc006800913da0cac4f3800300a626c4066805d0002098c4cd835f009900c602989b100aa273411380c3036500b6011800d005a063a00bc023001a00240c7800300a626c40668017005b27c422f800a804700344f6800906fa000c02989b1019a01544e680a30142024c02489bf0c9a0524060802f0cde00b441d8159004603cc4f2828107b227c401880d7019605e40ba82ef024604941758163137100c602a89cd037a196a016c0531362052402a89cd009200742cf8b9502ea08cc0918125016a2792006c00d00ae196a006c00906660154006829914fa19e41168a6a801b1584006802d000600241998053146e03342bf8ba900620284010801d002a00e4190804d0776286c0708075024600d201cc0a1003a0d7c1b68a1b00e2048c095803580b6290a016c00300120ccc0298a37019a015453e818f0ac215fc2af80310092008400a8aab00c60c2c027806114d62a3408f848107760f0c19180e10246026c0da8374802f055c1ec80f2801b002419980508013002400b800d04c22a8a006c0170012015453d8015003e2a8c05e800d0abe19e407d8a68801b005c004800300a628d4066800d00722a8c05e802d08be2a9c0ab837f00d2118401a8041151e0bec03785368083015453d804903b6089c147402d8012005c0018053146a2a8c05e805514f601240258aa702ae0dfc0228a8f0082089c016828f0abd011600b80090006014c51a80cd001a00e455180bd00962a9c0ab837f00d2015453d80350142024c17d806f031a048c03980f105020114010801504820c92039c009002e000c0188053146a2a8c05e80cd00aa29ec2c38ae90afe159407086790776047c534406980a628d402a8a7b0092046c54d8233050619445a7404b8836002a01cc00901ea005e00680090006005c2948039152e0cf454a40398a52012c0018009006200d403e80cd00d2094c01685610afe00e4026c0930042005403f832102460132034c0bb0062094c0ed802d0abe15840e58ba9018e08b41528069143a0cf450f40698326008400a806904160d7c0d58477064501a600f807301d207f4101807900d2298a03ec053147a0cf451d407980a628bc53680cd02b1012e00485290095005e00b80a3003101be0518093004200541368275095a12ac191401781be005c29480a500420054129804b06420c8c0c1848101660a940ec868d0d021a141a38ac3067a2b12025c137067a0cec55d401785fa0a74050809308320462006c009000601540068a4b0096293c00b806f042e01e41098a4903b2024c00a807f006a14dc34084130d0e0e6c52c407980de085c01a853706de021a037c0350146024c00a807d0102106429b84ef04e5005e0298a2d019a015452580310092008400a8a1700ba02c403c80b90ada01bc03881fd06be005c524867903261584009857f0626038452a83bb064102e603c8a170162014c51680cd00aa292c0188729020619e40708a490776047c043ca550672296203cc0a1003a048c043404b8006003400480a1003a012c0918079010f016c149407980060024006804b02460154525802d0ace156c11381db0176024c00a807d03fa0aec12e404b80a628b40668055149600b42af81cb02b2294c2b080c70afe00c407083bb14b2015452581db0042005400f83390582047c1928a4908ee064c0d581fd03fe01a4526400d8012014c03c800d0096052451a8a3b067a04b2025c00900060154029804b150e28ec54a802d03b6089c32780fe8097002400180b9006201540298339005e05d42cf87290206012c09a80ed005a28c40438a8081db014c5498a33010f047c066804d87760382020c055045e29ea006c0790012) (ReplayFast.packedGroup 6 0x135a089c11306620cf45034113941e0cd4564408d8a5e0232042c50b010902fe05f811313a60cec5414113867a0cdc4e740ed939629cc1998a70817f2754542832f1511017e05f805f04c20cac4f340e5825e0d9a05ac319016a011204dc0c10136030a071c11302ad035618a8327023d02ae3088b2f03f602ac07640b181620482064c4ab01a102be237813880570394071802a81530e8c064403f8a62088401f821e803b146c00e40498a220122021c2af0dcd005e02180af015206a400b4095886e053417c8468811704dc0458095030203520a4c043030504ce256813281df053421b814901dd057e21e815e81b712ac10d408d880e14da00bc017071e010e1d984090086036c0464125824a0f2a09dc3410275056e1f8815a824f10340d6410d881e0fdc56e852d0a6e13ac29a8218812f1324093408f8a4210fc04b403582de0374181843908760b8401a408b826e022a013c413011d0006000802681170004045402b800200aa077c001021900d6000803481ab000406a40ad800202b2006c4ad0019023e00080ee80d310f41db804105c607e428b808f00d105d62568aea82df101c0b740b189ee0552010c31b02fa182431480210162055a0b9c1a504b1054e1fa815281bf0c6c1a380df016206420b8c40907ee05be21a846282db0c7402d404988e201220b5c02102ae026e20d809a81cf01ec07340fb895603ea064c4b109c5022e064810d02b9001e045800682d30edc1f0411f87d62bcc08f833e82cf11b40f541658de60fbc376416387e604b20adc3b1036d010e021808c8123142c04840638a1a018a045c52d0115040625381008293104410e413b881205ba09bc521026d035e06b8149066a0cc419689fa81af0aa406b833b066e280206bcabb067a27e205fc0bf1545027e123809e816f035c569401d87e6002405b40138a3610f400e8041002607da095c515064e11b40df848e823b144c08e409d83360272042c4b70109013602584b70c8e157402640f188262bda00dc01b06450376209813a817b11b405e40d9881e0fdc231409188e212f4246404f8966013c0fd408581ba138a02dc4150791011e1f180d901e1009e02d809080130ec40bb83c9008e0c8c013830f061a0f741f1816b0a9e02140048007041d044e315810b01790326086812b0225026628f8439012f133c04b405b86020bfc06480988087016c02181670111028e0518159974207ea040c1e70101055e1d084e282ab0c6c23c40e7895a088200dc0270036039a0a8c3270921022e045862c825b0ec4096414f8956120a033c4ad00cd052e11f84d6810705ac041414982920aac4fe414986560cbc505401980321c0c15b86e6828b12b456d4143880e023209fc37706ea0c441a081ec827b12ac29b4127887a049a09dc18508c904e659a8478826f10fc0a840bd8a2602f209ac9c9066a29ba096c415063e0f22064c393019104ae2908441012104760df811c825314bc13840df875a11bc18d8479068e037a092c0470791022e1c9808a813b091404e408b84961362011c0230115048e124809e82130e7418b84e3021211e2028c0510941048630885f308fa09fc1e040178812005a060c3a30181047e2f985e0823b09ec142410f8956043c241408f881a023a08cc4090339045e28b80970496010208ac51f09a20262089c4cb02d9032611f80c8821b0b8c17080ac811f045c047410184d20882014c029004a14bc1738b250152165c00340d18a5e0342008c101138a004452f40a7876e029a080c10d020104461cd845c821b07740eb89cc82071bc421286ee820329d400889dc81d7011c075406780f6019a07fc27d052d029e206808880ef107c0534035821a02b403b8034811f0ee404740fb882614da07ac4b315e903ce1f586ee81e30f8c0a583dc81df118c2358439021903b623784a0809312c4024404f8c22013a074c0f915e100e6258803881c3105c1e540d584ce0c12065c4b301a900e601c86290c222cbc0e782050195037e08e860e81bb075431340c387de030a06bc0ef0c2903560d181cf021200e2066c4b30a762e840e7407d882e01f201cc46f09ca08041048039019711bc25140c783461b4a061c3a302e103060fa804e817b06fc24640bb95f20e4c02040b987de01ca05ac05308f901c618d807081670e741b240b1895e106c03040ab86820c441b940a7862a0e6c1f78afb0f4902960678626814712cc287853a81430c54579409b895e025a049c3a10966138a043c38f07220182040c4710962128a03fc3ed0ddd00c61a3803080fb0ec41f983c880f3109429d407589522b6a02ac3b107e60152037c39b08b1017602e8b3100dd01ce18c8071840e073430a406f897a142c29d4069810a0f9a031c4230a75018628b809680bb11c425e84a080b30e6c01940558a360f72029c0f90c290146597804f8c52138a026c3a309c5012e28584b70a750126193848a808b0c645794039831211ea01bc039006d010628b809080770ac43674039856e0afc1588736806f00dc15d82af0e5900de39782b50f6100d6209813e80670c5c0f9403189660352017c419050d00b606e815a800b001402c40238a5e010c0138b47015216340b2800680430e8422c401f8332029a00ec43d0359006615882af0dd1005e1d9808e802b059c0d4401381ba153a004c0d90516))) (q (q (ReplayFast.packedGroup 6 0x106c0ad800502c1001e37c8003001e0fcc00a86f3081e00340f1851b0dfa1bd400886fb01b2106c0038008801b0054379800f0006004437d86fd0046058c0064015801e000c00886fb0dfa005437583a100361bd424c86f70a16031c20d8054802b000c00783f300221bec37e812d0dea0e8c00d400f80221bec014800f07461bca007c0110df600d437a80290dfa1bbc2868003081e0fdc06c846b073a1bac06b8311005e003c0ca83b3002a050c1a081ed0df100be37e86f500221bec20d8003071e1be4003c4b3019a001c099802e806b00a400180110df60e8c1ce86f30dd60fdc18f80d680531bf4377800300221bec01a86f50046126437980290ded00d637c80110df61bf4377850d000612cc23780f500a2106c09d8102805301fc025400d873a1baa001c0290dea1bf437680030dd60c6c00886fb073a0032014c0030dd6004437d86fd09321bdc01a8066800700a437786ed01e6000c37a8319007203a430a403980061bd437682070df1000e01486ed0dfa03cc37780110df6126437b84b7064e00e42948003159900e637786f7064e1bf400886fb096e000c55440298052004437d86fd02ca00e437a84990dee12dc0b6809e807300a40b281e30dda0c6400c82a10dca1be437e850f00221bec05482cf0dcd00a637686fd00221bec00e86f500521bcc20883f50da61be401e80cb15be1b72014c0110df61bf406084b30df1007609b802500cd0046008801d0dda1bf4375849d0dea126c37b80290dde01140298166803b004400e86ea8023127424d86f700221b4a00ec6fd06be00e4379849d081e1bd424d86f70a1611b40b3801d0c1e1bbc00c80cf064e02dc24786e5037e1b4a01cc6fd06be00fc375839b062e11dc24d86f702ce185405280f701fa1bbc1b380e1003a1b34204812f08b61bc2014c6f50dda0c6c0b3861501ee03e407e80390de6059402c802900de1e941a086cd0836029c37840398dea059c3078afd07ea1b4c02186e916021b9408e86e680470fdc011803909321bda01cc6ef0a1a103c063841b08c5008e24c86f70dce021428580c7059e106c0a786e48037006c23b809080370ec41f9805b0622003602786f88003006423b8663001a1bdc03886d300460004375841502ea1b7412a801b0de60e8c274811b0c51006e20a83f7011e11aa006c477003611dc01185170a5a00e436e800d02661bcc04d86ec807311dc01180390df10036000800d0dd5008e011801b8dd6000637a806b033e00bc03d86ed062e000437d810d0202126c379806d0dee0e6c1b381f102cd000637a806b005e01ec37680010dca0c5c373827b0a2e0d7c04c86ef0a2a0234379840f07ee009c00d86f9075202ba046c31700fe048430881fb0df101ae37a806b00f61bb2035c6f5062e11f430780cf15fa1b9c36980010dca09ec04686f701321bbc28a806b0dde0c5c23e86110a2e1be405783af0de205c4379807f024102661af809181c204da046c12b023e1bba03dc3bb00f601c437b40018cc6000203dc46d02aa183c3738663000211b4372851304f603141d583ad0dde1bc40348136806b0e742858119018e021431486310836184408280fd02ce1bd4255807b0dd200d4046810307ea037409b403589561bcc20f86f1019204a436686ed02ca00a2017c035005d00ae20c84ad0055023e0c3817f022a02640564029862a0e6c0728110804702e437d40118df21bd4008852f0169004637a86f908e202e437e84bd0a161294008808f0c32122c08981770a52284c1998ad0802302e437886f90dea027437e84bd094a023c30c8091037213b437a8011028e1b9c0148023020e1b32008c1af006a004429480ec817314b437c849d0dea02d60a3809d882a102c20886ed0de202e4379408f8c2202ac10384150dd901ee16386e680e301ec37684990dea01c404786ee80e30eac1f5809d0dd601c437c409d882205d401a80b4811f1bb4331808f00f6054c07784070dd61be424c86f101be1bd203dc6f300f6126437a407b8dda145c04d806b89361bea033c6dd05661b9a01fc49d0de900be37186f503421b5a00ac131002900ae03d813e8053039c04e81e8804b0094240802e804b019c20c807b005612ac29b850309f61404282803f005205e401280eb0281019e035806681730eb405c40798a1a12cc03c4179890614c42844177956227cc1998aa881c3105c00e404787620fcc28d804701c104d6209815280030a84000411d859e0472076c0ed026a0cf419889c682df1b5415886d282470ae4381409f89522b5a041c09f02462be2020c523010601020b6c0030c5905ae2388050822f045c030415d8a5e102c56f402b863e00aa0acc52d0289053e1f883b103dd012e21184590376012a063c4b715e900d601a86d1034a1b7205bc3f7160102a625981590a79029618b80b702cd01961d583eb00e5012605480a5009100d60d380c6804f00d41328026806b06140328034824b00ec09b401b8796049400d83c882930ed40b6402780ca009a058c611016100ee15f803a82730ad4373411b8c22074437c4119896e0792058c31b0161005e0a4818302320c3400b410f87b6046a07fc2bd0dbd020e07f80830235000616f8523000100ae20b814f0056043a09bc6e7056a1b32090c6090c5205aa08fc11d017a0b0c257815c822b0b8408a4117822e) (ReplayFast.packedGroup 5 0x3e007870700161c5400680c30e19003e000800f0622005c382841500b6140c56f80fe802f0c5c007c0090e2e0034386800f0e16107c001870316021bfc005871501461c4a007c001001a1c340048717057a1b7c0ae87050e26003c00b400b80121c5c24d87110a160004333849d0e1e05bc0d280030e062c0437f8279037e05cc00585b10b9218640ef81e1050a0a2409580bd0452015c16a80d3098a0712006c019001a0fa41fb83f50e0e1c241d58001024a0af436f871300e61c3c24e80250e2a1c1418a801e801b03c4092400980121c3400d8709026a003401b401b803a1c1c004870d0a5a000400d870f00ca1c4a00ec0090e1a0fdc004870d0002006409282bd004e1b7a004c1250e2600740048710803b1264387802102b21b7c00e86110c5200bc011c49b0e29008624c870f00461c2438280e10e0e037c1f780210e16025c38a40238046126438740238052008a017c3a309d209540b7402989361c5423783ed021207ac257861500c2004e07e841b00dd002600987090012004c384849d00921c52009c0130e1600a40178031893a1c52011c0230e0900be009870b005211c429683a3096201441a380750e0900a638780230e0a037c0708706802712142968669081a00a4384815f087a021c08b82d10dbe004c0458122805310342968009027a0012004c52d0e1e002436f8145014a1c12011c1590009007e57885f100362b54296852f0e2e01e4385401d83a205ba00dc2bd007603ec36f40158e0a003e000800f0e2a12cc04980310c52189c385861115aa001403180c90e121c3c237847901620c4403e8706801f003c00040118682029a007c2bd0dbe129c068870b083e0d1c02e849b0e2100360f183f50129002e0d286110381002615e8000800f0afc000400581fe0002001c2b70003000437a801d000a1bd4000c00100050016002849d0df50016375839d0932000c28b8009000a006416f800702721b3409a8069008e1bcc37886ed02ca048418a800a800f000c16f80830dee1bbc1938a86800b1bac004839d09321bdc36980030a5a2be425780050dde14440a88619021617cc31580a102ae139c37686f304aa103c09e86dc800b000c57c84af01761bac00286e70932053437981570c522cbc003400989321bdc3698003037206fc372801916020a8416f81f9021e0102003c6f709be1be426b814b0102091406d86dc800b006424c8481000a007c36986f70dca06fc375839d0df202fc2588471000e038c379400787ee0fd437680d50ddd0016150805e8007000c37e800f07e6146c00a86f3081e078c00680d90012052400280070a1e1b9405b8018800b)) (q (ReplayFast.packedGroup 3 0x1c44003871500060fa4006870d07361274387803302ce02941a086150e12004c00183f30e0e003438680090e2e01dc38580a70249001e001800d0e1a002438b80070836108c20f87090e160fcc383800b0e0a046418a8629020a02cc00881248017003438680090e2e001c21187090746107c38583b7083612dc20580890e260d040b5400780121c5c006804d0e19000e006870d00121c5c005871500061c0c58086ff0a1e001c387800f074612640638710801f003438680090e2e106c211841f0e121c2c28d83b707b9001e00187031602003438680090e2e003c20d8423083e1c24385851b02d2001c01681270d9d) (ReplayFast.packedGroup 2 0x4158812500061c4c0118005000e1c3c006870d00121c5c0158014800f1264001c1250e22000c382800b000e1c5425280090e2e142c006870d0832003c385841f0a761914008870f01561c4a008c711000e00c2007c0030e0a1c440038715094a0342005c0090e2e1c4425e87128007))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok26181 : (runProg 6 (evenMask 217) (s26181,get4 s26181 0) p26181).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.H1 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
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
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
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
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z311 := (m.upC 6 0 [2, 14] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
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
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z666 := (m.upC 13 0 [15, 5, 29] (by decide))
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
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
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
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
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
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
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
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1713 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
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
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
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
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2903 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2954 := (m.upC 56 1 [58, 60] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2958 := (m.upC 56 1 [60, 48] (by decide))
  have Z2959 := (m.upC 56 1 [60, 40] (by decide))
  have Z2960 := (m.upC 56 1 [60, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3183 := (m.upC 61 0 [60, 29] (by decide))
  have Z3190 := (m.upC 61 0 [57, 29] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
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
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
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
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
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
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3931 := (m.poolC true [37] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3979 := (m.poolC true [11, 19] [4] 0 0 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3995 := (m.poolC true [11, 28] [4] 0 0 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4105 := (m.poolC true [13, 52] [2] 0 0 (by decide))
  have Z4121 := (m.poolC true [19, 21] [2] 0 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4146 := (m.poolC true [19, 37] [2] 1 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4158 := (m.poolC true [19, 44] [2] 1 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4174 := (m.poolC true [19, 52] [2] 1 0 (by decide))
  have Z4178 := (m.poolC true [19, 55] [2] 1 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4221 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4238 := (m.poolC true [21, 52] [2] 1 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4405 := (m.poolC true [28, 52] [2] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4645 := (m.poolC true [44, 62] [2] 0 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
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
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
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
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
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
  have Z6072 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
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
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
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
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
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
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6336 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6372 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  intro h12 h28 h30 h36 h64 h68 h76 h84 h90 h93 h99 h100 h104 h116 h117 h124 h128
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u94 := (R u30 Z1500 30)
  have u52 := (R u116 Z2666 116)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u30 Z3183 30) 62)
  have u58 := (R u62 (R u30 Z3190 30) 62)
  have u54 := (R u62 (R u30 Z3192 30) 62)
  have u46 := (R u62 (R u30 Z3193 30) 62)
  have u122 := (R u126 (R u124 (R u121 Z2992 121) 124) 126)
  have good : Claims4 f s26181 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z5517 u93 93) u117 117),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u30 Z1078 30),(R (R (R Z6864 u68 68) u99 99) u104 104),(R u30 Z1078 30),(R u30 Z1078 30)⟩,Z2342,Z3754⟩,⟨⟨Z296,(R (R Z6012 u68 68) u104 104),Z296,Z296⟩,⟨Z1341,(R Z7605 u99 99),Z1341,Z1341⟩,(R u116 Z2602 116),(R Z4146 u84 84)⟩,⟨⟨Z599,(R Z6312 u28 28),Z599,Z599⟩,(R (R Z1655 u94 94) u128 128),(R u121 Z2958 121),(R (R Z4812 u12 12) u76 76)⟩,⟨⟨Z798,(R Z6632 u99 99),Z798,Z798⟩,(R u7 Z1987 7),Z3415,(R (R Z5183 u84 84) u117 117)⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z5565 u93 93),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z1128 u94 94),(R Z7027 u104 104),(R Z1128 u94 94),(R Z1128 u94 94)⟩,Z2406,Z3806⟩,⟨⟨(R u71 Z327 71),Z6080,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u124 Z1427 124),(R (R Z7743 u28 28) u104 104),(R u124 Z1427 124),(R u124 Z1427 124)⟩,(R (R Z2740 u54 54) u61 61),Z4350⟩,⟨⟨(R Z651 u93 93),Z6380,(R Z651 u93 93),(R Z651 u93 93)⟩,(R Z1760 u100 100),(R u121 Z3056 121),(R (R (R Z4894 u12 12) u76 76) u117 117)⟩,⟨⟨Z875,(R Z6727 u68 68),Z875,Z875⟩,Z2044,Z3472,Z5295⟩⟩,⟨⟨⟨(R u65 Z67 65),Z5651,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u71 Z1167 71),(R Z7300 u99 99),(R u71 Z1167 71),(R u71 Z1167 71)⟩,Z2446,Z3880⟩,⟨⟨(R u7 Z343 7),Z6168,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u62 (R u30 Z1520 30) 62),(R Z7808 u104 104),(R u62 (R u30 Z1520 30) 62),(R u62 (R u30 Z1520 30) 62)⟩,Z2839,Z4646⟩,⟨⟨(R Z703 u94 94),Z6460,(R Z703 u94 94),(R Z703 u94 94)⟩,Z1871,Z3254,Z5035⟩,⟨⟨Z938,(R (R Z6786 u68 68) u99 99),Z938,Z938⟩,(R (R Z2161 u46 46) u58 58),Z3548,(R (R Z5414 u90 90) u117 117)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z5863 u117 117),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1206,(R Z7494 u99 99),Z1206,Z1206⟩,Z2493,(R (R (R Z3986 u12 12) u76 76) u90 90)⟩,⟨⟨(R Z462 u12 12),Z6240,(R Z462 u12 12),(R Z462 u12 12)⟩,Z1588,Z2888,(R (R Z4776 u12 12) u76 76)⟩,⟨⟨(R u71 Z740 71),(R (R Z6544 u28 28) u99 99),(R u71 Z740 71),(R u71 Z740 71)⟩,Z1925,Z3352,(R Z5093 u84 84)⟩,⟨⟨(R (R Z994 u28 28) u52 52),(R (R Z6834 u68 68) u104 104),(R (R Z994 u28 28) u52 52),(R (R Z994 u28 28) u52 52)⟩,Z2238,Z3653,(R Z5460 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R Z5537 u93 93),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u30 Z1087 30),(R Z6870 u68 68),(R u30 Z1087 30),(R u30 Z1087 30)⟩,(R u126 Z2380 126),Z3759⟩,⟨⟨(R u7 Z309 7),Z6032,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R Z1365 u28 28),(R Z7614 u99 99),(R Z1365 u28 28),(R Z1365 u28 28)⟩,Z2633,(R Z4170 u84 84)⟩,⟨⟨Z615,Z6328,Z615,Z615⟩,(R u1 Z1666 1),(R (R u121 Z2964 121) u122 122),(R (R (R Z4817 u12 12) u76 76) u93 93)⟩,⟨⟨(R Z805 u76 76),(R Z6652 u99 99),(R Z805 u76 76),(R Z805 u76 76)⟩,(R u7 Z1995 7),Z3425,(R (R Z5189 u84 84) u117 117)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z5580 u93 93),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u7 Z1137 7),(R Z7154 u99 99),(R u7 Z1137 7),(R u7 Z1137 7)⟩,Z2417,Z3827⟩,⟨⟨(R u71 Z331 71),Z6104,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u30 Z1455 30),(R (R Z7753 u28 28) u99 99),(R u30 Z1455 30),(R u30 Z1455 30)⟩,(R u126 Z2815 126),(R Z4396 u93 93)⟩,⟨⟨(R u30 Z655 30),Z6404,(R u30 Z655 30),(R u30 Z655 30)⟩,Z1791,(R u124 (R u116 Z3117 116) 124),(R (R Z4917 u84 84) u117 117)⟩,⟨⟨Z885,(R (R Z6741 u68 68) u99 99),Z885,Z885⟩,Z2083,Z3500,(R Z5307 u117 117)⟩⟩,⟨⟨⟨Z88,(R Z5792 u117 117),Z88,Z88⟩,⟨(R u71 Z1174 71),(R Z7404 u99 99),(R u71 Z1174 71),(R u71 Z1174 71)⟩,Z2451,Z3885⟩,⟨⟨(R u71 Z368 71),Z6184,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1558,(R (R Z7826 u99 99) u104 104),Z1558,Z1558⟩,Z2856,(R (R (R Z4733 u12 12) u76 76) u84 84)⟩,⟨⟨(R u7 Z710 7),(R Z6476 u104 104),(R u7 Z710 7),(R u7 Z710 7)⟩,Z1885,(R Z3259 u128 128),(R Z5053 u117 117)⟩,⟨⟨Z943,(R (R Z6801 u68 68) u104 104),Z943,Z943⟩,(R Z2183 u122 122),Z3574,(R Z5423 u93 93)⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R Z5964 u68 68),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1223,(R (R Z7524 u28 28) u99 99),Z1223,Z1223⟩,(R (R Z2505 u104 104) u128 128),(R (R (R Z3996 u12 12) u76 76) u93 93)⟩,⟨⟨(R Z488 u76 76),(R Z6256 u28 28),(R Z488 u76 76),(R Z488 u76 76)⟩,(R Z1603 u93 93),(R (R (R Z2904 u52 52) u54 54) u64 64),(R (R (R Z4786 u12 12) u76 76) u90 90)⟩,⟨⟨(R u71 Z748 71),(R Z6568 u28 28),(R u71 Z748 71),(R u71 Z748 71)⟩,Z1955,Z3372,(R (R Z5107 u84 84) u93 93)⟩,⟨⟨Z1038,(R (R (R Z6841 u28 28) u68 68) u99 99),Z1038,Z1038⟩,Z2242,Z3668,Z5483⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z5551 u93 93),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z1108,(R Z6878 u68 68),Z1108,Z1108⟩,(R u126 Z2388 126),Z3776⟩,⟨⟨(R u7 Z317 7),Z6048,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1375,(R (R Z7692 u28 28) u104 104),Z1375,Z1375⟩,(R Z2638 u52 52),(R Z4200 u93 93)⟩,⟨⟨Z623,Z6348,Z623,Z623⟩,Z1712,(R u57 Z3032 57),(R (R (R Z4821 u12 12) u76 76) u93 93)⟩,⟨⟨Z811,(R Z6676 u104 104),Z811,Z811⟩,(R u71 Z2019 71),Z3443,(R Z5224 u93 93)⟩⟩,⟨⟨⟨(R u1 Z37 1),Z5627,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u7 Z1145 7),(R Z7220 u99 99),(R u7 Z1145 7),(R u7 Z1145 7)⟩,Z2427,Z3831⟩,⟨⟨(R u7 Z335 7),Z6120,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u62 (R u30 Z1507 30) 62),(R (R Z7762 u28 28) u104 104),(R u62 (R u30 Z1507 30) 62),(R u62 (R u30 Z1507 30) 62)⟩,Z2826,Z4554⟩,⟨⟨Z679,Z6420,Z679,Z679⟩,(R u36 Z1823 36),(R u126 Z3197 126),(R (R Z4948 u90 90) u117 117)⟩,⟨⟨(R Z913 u84 84),(R (R Z6754 u28 28) u68 68),(R Z913 u84 84),(R Z913 u84 84)⟩,(R u121 Z2112 121),Z3509,(R (R Z5327 u90 90) u93 93)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z5815,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1187,(R (R Z7448 u28 28) u104 104),Z1187,Z1187⟩,Z2459,Z3915⟩,⟨⟨(R u1 Z398 1),Z6200,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1568,(R Z7845 u104 104),Z1568,Z1568⟩,Z2869,(R (R (R Z4751 u12 12) u76 76) u84 84)⟩,⟨⟨(R u7 Z719 7),Z6500,(R u7 Z719 7),(R u7 Z719 7)⟩,Z1895,Z3319,(R Z5064 u84 84)⟩,⟨⟨(R Z967 u84 84),(R (R Z6811 u68 68) u99 99),(R Z967 u84 84),(R Z967 u84 84)⟩,Z2189,Z3610,Z5432⟩⟩,⟨⟨⟨Z269,(R Z5980 u68 68),Z269,Z269⟩,⟨(R Z1230 u84 84),(R Z7548 u99 99),(R Z1230 u84 84),(R Z1230 u84 84)⟩,(R u57 Z2518 57),(R (R Z4026 u12 12) u76 76)⟩,⟨⟨(R Z514 u12 12),Z6272,(R Z514 u12 12),(R Z514 u12 12)⟩,(R u30 Z1608 30),(R (R Z2928 u104 104) u128 128),(R (R (R Z4791 u12 12) u76 76) u90 90)⟩,⟨⟨Z758,(R Z6584 u104 104),Z758,Z758⟩,Z1969,Z3378,(R (R Z5114 u84 84) u93 93)⟩,⟨⟨Z1049,(R (R Z6845 u28 28) u68 68),Z1049,Z1049⟩,Z2269,Z3707,Z5493⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z5559 u93 93),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1121,(R (R Z6994 u28 28) u99 99),Z1121,Z1121⟩,(R u126 Z2394 126),Z3786⟩,⟨⟨(R u71 Z322 71),(R Z6064 u28 28),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1390,(R Z7723 u104 104),Z1390,Z1390⟩,(R u124 (R u116 Z2694 116) 124),(R Z4240 u117 117)⟩,⟨⟨(R Z646 u93 93),(R Z6364 u28 28),(R Z646 u93 93),(R Z646 u93 93)⟩,(R u36 Z1726 36),(R u124 (R u121 Z3046 121) 124),(R (R (R Z4872 u12 12) u76 76) u117 117)⟩,⟨⟨(R u65 Z840 65),Z6708,(R u65 Z840 65),(R u65 Z840 65)⟩,(R u36 Z2036 36),Z3449,Z5239⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z5643 u117 117),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u71 Z1158 71),(R Z7254 u28 28),(R u71 Z1158 71),(R u71 Z1158 71)⟩,Z2435,Z3861⟩,⟨⟨(R u7 Z339 7),(R Z6144 u99 99),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u62 (R u30 Z1515 30) 62),(R Z7787 u104 104),(R u62 (R u30 Z1515 30) 62),(R u62 (R u30 Z1515 30) 62)⟩,Z2831,Z4603⟩,⟨⟨Z691,Z6440,Z691,Z691⟩,(R u36 Z1831 36),Z3231,(R Z4971 u93 93)⟩,⟨⟨Z917,(R (R Z6769 u28 28) u68 68),Z917,Z917⟩,(R u121 Z2128 121),Z3524,(R (R Z5393 u90 90) u117 117)⟩⟩,⟨⟨⟨(R Z162 u12 12),(R Z5832 u117 117),(R Z162 u12 12),(R Z162 u12 12)⟩,⟨Z1199,(R (R Z7469 u99 99) u104 104),Z1199,Z1199⟩,(R (R Z2475 u46 46) u64 64),(R (R Z3974 u12 12) u76 76)⟩,⟨⟨(R u65 Z415 65),(R Z6216 u104 104),(R u65 Z415 65),(R u65 Z415 65)⟩,Z1577,(R Z2875 u117 117),(R (R (R (R Z4764 u12 12) u76 76) u84 84) u117 117)⟩,⟨⟨(R u7 Z725 7),(R Z6516 u104 104),(R u7 Z725 7),(R u7 Z725 7)⟩,(R Z1921 u117 117),Z3324,(R Z5072 u84 84)⟩,⟨⟨Z973,(R (R Z6822 u68 68) u99 99),Z973,Z973⟩,Z2207,Z3645,(R Z5439 u117 117)⟩⟩,⟨⟨⟨Z289,(R Z5996 u68 68),Z289,Z289⟩,⟨(R u57 Z1239 57),(R Z7589 u28 28),(R u57 Z1239 57),(R u57 Z1239 57)⟩,(R (R (R Z2581 u52 52) u54 54) u58 58),(R Z4105 u117 117)⟩,⟨⟨(R Z540 u76 76),Z6296,(R Z540 u76 76),(R Z540 u76 76)⟩,Z1638,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R (R Z4795 u12 12) u76 76) u90 90) u117 117)⟩,⟨⟨(R Z783 u12 12),(R Z6612 u104 104),(R Z783 u12 12),(R Z783 u12 12)⟩,Z1977,Z3386,(R Z5140 u84 84)⟩,⟨⟨(R (R Z1074 u93 93) u117 117),(R (R Z6856 u68 68) u99 99),(R (R Z1074 u93 93) u117 117),(R (R Z1074 u93 93) u117 117)⟩,(R (R Z2290 u76 76) u100 100),Z3735,(R Z5505 u117 117)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z5518 u93 93),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1079,(R (R Z6865 u68 68) u99 99),Z1079,Z1079⟩,Z2344,Z3756⟩,⟨⟨Z297,(R Z6016 u68 68),Z297,Z297⟩,⟨Z1358,(R Z7607 u104 104),Z1358,Z1358⟩,(R Z2611 u122 122),(R Z4154 u84 84)⟩,⟨⟨Z605,Z6316,Z605,Z605⟩,(R (R Z1656 u94 94) u128 128),(R u121 Z2959 121),(R (R (R Z4813 u12 12) u76 76) u93 93)⟩,⟨⟨Z799,(R (R Z6636 u99 99) u104 104),Z799,Z799⟩,(R u7 Z1990 7),Z3417,(R Z5184 u84 84)⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z5571 u93 93),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1129,(R (R Z7130 u28 28) u99 99),Z1129,Z1129⟩,Z2407,Z3823⟩,⟨⟨(R u71 Z328 71),(R Z6084 u104 104),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R (R (R Z1441 u76 76) u84 84) u90 90),(R (R (R Z7749 u28 28) u99 99) u104 104),(R (R (R Z1441 u76 76) u84 84) u90 90),(R (R (R Z1441 u76 76) u84 84) u90 90)⟩,(R (R Z2741 u54 54) u61 61),Z4358⟩,⟨⟨Z652,(R Z6384 u104 104),Z652,Z652⟩,(R Z1761 u100 100),(R u121 Z3057 121),(R (R (R Z4900 u12 12) u76 76) u117 117)⟩,⟨⟨Z877,(R Z6730 u68 68),Z877,Z877⟩,(R u36 Z2047 36),Z3488,(R Z5303 u117 117)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z5731,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u71 Z1169 71),(R (R Z7357 u28 28) u104 104),(R u71 Z1169 71),(R u71 Z1169 71)⟩,Z2448,Z3881⟩,⟨⟨(R u7 Z344 7),Z6172,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1553,(R (R Z7818 u99 99) u104 104),Z1553,Z1553⟩,Z2840,Z4648⟩,⟨⟨(R Z704 u94 94),Z6464,(R Z704 u94 94),(R Z704 u94 94)⟩,Z1876,Z3256,(R Z5047 u117 117)⟩,⟨⟨Z940,(R Z6789 u68 68),Z940,Z940⟩,Z2173,Z3550,(R Z5418 u93 93)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z5867,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1207,(R Z7505 u99 99),Z1207,Z1207⟩,(R (R Z2501 u104 104) u128 128),(R (R (R Z3988 u12 12) u76 76) u90 90)⟩,⟨⟨Z473,Z6244,Z473,Z473⟩,Z1589,(R (R (R Z2899 u52 52) u54 54) u64 64),(R (R Z4778 u12 12) u76 76)⟩,⟨⟨(R u71 Z742 71),(R Z6548 u28 28),(R u71 Z742 71),(R u71 Z742 71)⟩,Z1928,Z3353,(R Z5094 u84 84)⟩,⟨⟨Z1023,(R Z6835 u68 68),Z1023,Z1023⟩,(R Z2239 u99 99),Z3658,Z5463⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R (R Z5538 u93 93) u117 117),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z1088,(R (R Z6874 u68 68) u104 104),Z1088,Z1088⟩,(R u126 Z2382 126),Z3762⟩,⟨⟨(R u7 Z311 7),Z6036,(R u7 Z311 7),(R u7 Z311 7)⟩,⟨Z1370,(R Z7623 u104 104),Z1370,Z1370⟩,(R Z2634 u52 52),(R Z4171 u84 84)⟩,⟨⟨Z618,(R Z6332 u104 104),Z618,Z618⟩,(R u1 Z1672 1),(R u57 Z3029 57),(R (R (R Z4818 u12 12) u76 76) u93 93)⟩,⟨⟨(R Z806 u76 76),(R Z6656 u104 104),(R Z806 u76 76),(R Z806 u76 76)⟩,(R u7 Z1996 7),Z3427,(R Z5191 u84 84)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z5581 u93 93) u117 117),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u7 Z1139 7),(R Z7163 u104 104),(R u7 Z1139 7),(R u7 Z1139 7)⟩,Z2418,Z3828⟩,⟨⟨(R u71 Z332 71),Z6108,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1461,(R (R Z7754 u28 28) u104 104),Z1461,Z1461⟩,(R u126 Z2816 126),(R (R Z4405 u93 93) u117 117)⟩,⟨⟨Z657,Z6408,Z657,Z657⟩,(R u36 Z1819 36),(R (R u124 (R Z3120 u122 122) 124) u128 128),Z4929⟩,⟨⟨Z887,(R (R Z6743 u68 68) u104 104),Z887,Z887⟩,(R u57 Z2086 57),Z3501,(R Z5309 u117 117)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z5795,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u71 Z1175 71),(R Z7416 u99 99),(R u71 Z1175 71),(R u71 Z1175 71)⟩,Z2452,Z3886⟩,⟨⟨Z387,Z6188,Z387,Z387⟩,⟨Z1560,(R Z7827 u99 99),Z1560,Z1560⟩,Z2859,(R (R Z4734 u12 12) u76 76)⟩,⟨⟨(R u7 Z713 7),Z6484,(R u7 Z713 7),(R u7 Z713 7)⟩,Z1888,(R Z3260 u128 128),Z5055⟩,⟨⟨Z958,(R Z6802 u68 68),Z958,Z958⟩,(R Z2185 u122 122),Z3579,(R Z5426 u93 93)⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R Z5968 u68 68),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1224,(R (R Z7526 u28 28) u104 104),Z1224,Z1224⟩,(R (R Z2506 u104 104) u128 128),(R (R Z4010 u12 12) u76 76)⟩,⟨⟨(R (R Z490 u76 76) u90 90),Z6260,(R (R Z490 u76 76) u90 90),(R (R Z490 u76 76) u90 90)⟩,Z1604,(R u116 Z2905 116),(R (R (R Z4788 u12 12) u76 76) u90 90)⟩,⟨⟨(R u71 Z749 71),Z6572,(R u71 Z749 71),(R u71 Z749 71)⟩,Z1956,Z3373,(R (R Z5110 u84 84) u93 93)⟩,⟨⟨Z1044,(R (R Z6842 u28 28) u68 68),Z1044,Z1044⟩,(R u36 Z2244 36),Z3672,(R Z5484 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z5552 u93 93),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1114,(R Z6880 u68 68),Z1114,Z1114⟩,(R u126 Z2390 126),Z3778⟩,⟨⟨(R u71 Z319 71),Z6052,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1384,(R Z7705 u99 99),Z1384,Z1384⟩,(R u116 Z2646 116),Z4218⟩,⟨⟨Z625,Z6352,Z625,Z625⟩,(R u36 Z1713 36),(R u57 Z3033 57),(R (R (R (R Z4822 u12 12) u76 76) u93 93) u117 117)⟩,⟨⟨(R u1 Z814 1),(R Z6680 u104 104),(R u1 Z814 1),(R u1 Z814 1)⟩,(R u71 Z2023 71),Z3445,(R Z5227 u93 93)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z5628 u117 117),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u7 Z1146 7),(R Z7241 u99 99),(R u7 Z1146 7),(R u7 Z1146 7)⟩,Z2428,Z3833⟩,⟨⟨(R u7 Z336 7),Z6124,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u62 (R u30 Z1509 30) 62),(R Z7763 u28 28),(R u62 (R u30 Z1509 30) 62),(R u62 (R u30 Z1509 30) 62)⟩,Z2827,Z4594⟩,⟨⟨Z680,(R Z6424 u99 99),Z680,Z680⟩,(R u36 Z1825 36),(R u126 Z3198 126),Z4953⟩,⟨⟨(R (R Z914 u84 84) u90 90),(R (R Z6757 u68 68) u99 99),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,(R u121 Z2115 121),Z3519,(R (R Z5348 u90 90) u117 117)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z5828 u117 117),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1193,(R Z7454 u99 99),Z1193,Z1193⟩,Z2461,Z3931⟩,⟨⟨(R u1 Z402 1),Z6204,(R u1 Z402 1),(R u1 Z402 1)⟩,Z1569,(R Z2872 u117 117),(R (R (R (R Z4752 u12 12) u76 76) u84 84) u90 90)⟩,⟨⟨(R u7 Z720 7),Z6504,(R u7 Z720 7),(R u7 Z720 7)⟩,Z1897,Z3320,(R Z5065 u84 84)⟩,⟨⟨(R Z968 u84 84),(R (R Z6813 u68 68) u104 104),(R Z968 u84 84),(R Z968 u84 84)⟩,Z2194,Z3611,Z5435⟩⟩,⟨⟨⟨Z270,(R Z5984 u68 68),Z270,Z270⟩,⟨(R Z1231 u84 84),(R Z7557 u104 104),(R Z1231 u84 84),(R Z1231 u84 84)⟩,(R u121 Z2541 121),(R (R Z4030 u12 12) u76 76)⟩,⟨⟨(R Z515 u12 12),(R Z6276 u104 104),(R Z515 u12 12),(R Z515 u12 12)⟩,(R u30 Z1609 30),(R u57 Z2939 57),(R (R (R Z4792 u12 12) u76 76) u90 90)⟩,⟨⟨(R Z779 u12 12),Z6592,(R Z779 u12 12),(R Z779 u12 12)⟩,(R Z1971 u104 104),Z3382,(R (R Z5123 u84 84) u117 117)⟩,⟨⟨(R Z1070 u93 93),(R (R Z6847 u28 28) u68 68),(R Z1070 u93 93),(R Z1070 u93 93)⟩,(R u124 Z2271 124),Z3708,(R Z5499 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z5561 u93 93),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z1124 u94 94),(R (R Z6996 u28 28) u104 104),(R Z1124 u94 94),(R Z1124 u94 94)⟩,Z2401,Z3787⟩,⟨⟨(R u71 Z324 71),Z6068,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1391,(R (R Z7734 u28 28) u99 99),Z1391,Z1391⟩,(R u124 (R u116 Z2697 116) 124),Z4319⟩,⟨⟨Z647,Z6368,Z647,Z647⟩,Z1729,(R u124 (R u121 Z3047 121) 124),(R (R (R Z4879 u12 12) u76 76) u117 117)⟩,⟨⟨(R u65 Z843 65),(R (R Z6721 u28 28) u68 68),(R u65 Z843 65),(R u65 Z843 65)⟩,(R u36 Z2041 36),Z3469,Z5246⟩⟩,⟨⟨⟨(R u1 Z43 1),Z5644,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u71 Z1161 71),(R (R Z7273 u99 99) u104 104),(R u71 Z1161 71),(R u71 Z1161 71)⟩,Z2437,Z3866⟩,⟨⟨(R u7 Z340 7),Z6148,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u62 (R u30 Z1516 30) 62),(R (R Z7798 u99 99) u104 104),(R u62 (R u30 Z1516 30) 62),(R u62 (R u30 Z1516 30) 62)⟩,Z2833,Z4624⟩,⟨⟨(R Z699 u94 94),Z6448,(R Z699 u94 94),(R Z699 u94 94)⟩,(R u36 Z1833 36),(R (R Z3232 u61 61) u64 64),Z4983⟩,⟨⟨Z919,(R (R Z6772 u68 68) u99 99),Z919,Z919⟩,Z2136,Z3545,(R (R Z5399 u90 90) u117 117)⟩⟩,⟨⟨⟨Z194,(R Z5834 u117 117),Z194,Z194⟩,⟨Z1200,(R Z7470 u99 99),Z1200,Z1200⟩,(R (R Z2478 u46 46) u64 64),(R (R (R Z3978 u12 12) u76 76) u84 84)⟩,⟨⟨(R u65 Z418 65),Z6224,(R u65 Z418 65),(R u65 Z418 65)⟩,Z1578,Z2876,(R (R (R Z4767 u12 12) u76 76) u84 84)⟩,⟨⟨(R u71 Z733 71),Z6524,(R u71 Z733 71),(R u71 Z733 71)⟩,(R Z1922 u117 117),Z3326,(R (R (R Z5084 u84 84) u90 90) u117 117)⟩,⟨⟨Z976,(R (R Z6824 u68 68) u104 104),Z976,Z976⟩,Z2222,Z3647,Z5442⟩⟩,⟨⟨⟨Z293,(R Z6000 u68 68),Z293,Z293⟩,⟨(R u57 Z1248 57),(R (R Z7590 u28 28) u99 99),(R u57 Z1248 57),(R u57 Z1248 57)⟩,(R (R (R Z2582 u52 52) u54 54) u58 58),(R Z4121 u84 84)⟩,⟨⟨(R Z541 u76 76),Z6300,(R Z541 u76 76),(R Z541 u76 76)⟩,Z1640,(R u121 Z2954 121),(R (R (R Z4796 u12 12) u76 76) u90 90)⟩,⟨⟨Z787,Z6616,Z787,Z787⟩,(R u7 Z1981 7),Z3388,(R Z5167 u84 84)⟩,⟨⟨(R (R Z1075 u93 93) u117 117),(R (R Z6858 u68 68) u104 104),(R (R Z1075 u93 93) u117 117),(R (R Z1075 u93 93) u117 117)⟩,Z2310,Z3738,(R Z5512 u93 93)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z5520 u93 93),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u30 Z1081 30),(R (R Z6866 u68 68) u99 99),(R u30 Z1081 30),(R u30 Z1081 30)⟩,Z2346,Z3757⟩,⟨⟨(R u7 Z304 7),(R Z6020 u68 68),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R Z1363 u28 28),Z7608,(R Z1363 u28 28),(R Z1363 u28 28)⟩,Z2613,(R Z4158 u84 84)⟩,⟨⟨Z606,Z6320,Z606,Z606⟩,(R (R Z1658 u94 94) u128 128),(R u121 Z2960 121),(R (R (R Z4815 u12 12) u76 76) u93 93)⟩,⟨⟨Z800,(R Z6640 u99 99),Z800,Z800⟩,(R u7 Z1992 7),Z3422,(R Z5186 u84 84)⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z5577 u93 93) u117 117),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u7 Z1132 7),(R (R Z7132 u28 28) u104 104),(R u7 Z1132 7),(R u7 Z1132 7)⟩,Z2413,Z3824⟩,⟨⟨(R u71 Z329 71),Z6092,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u30 Z1449 30),(R (R Z7750 u28 28) u99 99),(R u30 Z1449 30),(R u30 Z1449 30)⟩,(R u126 Z2812 126),(R Z4371 u93 93)⟩,⟨⟨Z653,Z6392,Z653,Z653⟩,(R Z1762 u100 100),(R u121 Z3060 121),(R Z4904 u84 84)⟩,⟨⟨Z879,(R Z6731 u68 68),Z879,Z879⟩,(R u36 Z2048 36),Z3489,Z5304⟩⟩,⟨⟨⟨(R u65 Z69 65),Z5746,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u71 Z1171 71),(R Z7370 u99 99),(R u71 Z1171 71),(R u71 Z1171 71)⟩,Z2449,Z3882⟩,⟨⟨(R u71 Z362 71),Z6176,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1554,(R Z7819 u99 99),Z1554,Z1554⟩,Z2842,Z4654⟩,⟨⟨Z705,(R Z6468 u99 99),Z705,Z705⟩,Z1877,Z3257,Z5048⟩,⟨⟨Z941,(R (R Z6796 u28 28) u68 68),Z941,Z941⟩,Z2177,Z3551,(R Z5420 u93 93)⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R Z5956 u68 68),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1210,(R Z7512 u28 28),Z1210,Z1210⟩,(R Z2503 u128 128),(R (R Z3990 u12 12) u76 76)⟩,⟨⟨Z484,Z6248,Z484,Z484⟩,(R Z1601 u93 93),(R (R (R Z2900 u52 52) u54 54) u64 64),(R (R (R Z4784 u12 12) u76 76) u90 90)⟩,⟨⟨(R u71 Z745 71),(R (R Z6552 u28 28) u104 104),(R u71 Z745 71),(R u71 Z745 71)⟩,(R (R Z1945 u46 46) u54 54),Z3355,(R Z5101 u84 84)⟩,⟨⟨Z1027,(R (R Z6839 u28 28) u68 68),Z1027,Z1027⟩,(R Z2240 u99 99),Z3663,Z5480⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z5539 u93 93),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1103,(R (R Z6875 u68 68) u104 104),Z1103,Z1103⟩,(R u126 Z2384 126),Z3763⟩,⟨⟨(R u7 Z314 7),Z6040,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1372,(R (R Z7647 u28 28) u104 104),Z1372,Z1372⟩,(R Z2635 u52 52),(R (R Z4174 u84 84) u117 117)⟩,⟨⟨Z620,Z6336,Z620,Z620⟩,(R u65 Z1692 65),(R u57 Z3030 57),(R (R (R Z4819 u12 12) u76 76) u93 93)⟩,⟨⟨Z808,Z6664,Z808,Z808⟩,(R u7 Z1997 7),Z3428,(R (R Z5204 u90 90) u117 117)⟩⟩,⟨⟨⟨Z35,(R (R Z5583 u93 93) u117 117),Z35,Z35⟩,⟨(R u7 Z1141 7),(R Z7195 u99 99),(R u7 Z1141 7),(R u7 Z1141 7)⟩,Z2423,Z3829⟩,⟨⟨(R u71 Z333 71),Z6112,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R Z1473 u61 61),(R (R Z7759 u28 28) u104 104),(R Z1473 u61 61),(R Z1473 u61 61)⟩,(R u126 Z2818 126),(R Z4420 u93 93)⟩,⟨⟨Z663,(R Z6412 u28 28),Z663,Z663⟩,(R u36 Z1820 36),(R u126 (R u121 Z3151 121) 126),(R (R Z4938 u90 90) u93 93)⟩,⟨⟨(R (R Z911 u84 84) u90 90),(R Z6744 u68 68),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,(R u57 Z2089 57),Z3503,Z5311⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z5801,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1177,(R Z7427 u99 99),Z1177,Z1177⟩,Z2453,(R (R Z3895 u12 12) u76 76)⟩,⟨⟨(R u1 Z389 1),Z6192,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1564,(R Z7829 u99 99),Z1564,Z1564⟩,Z2860,(R (R (R Z4735 u12 12) u76 76) u90 90)⟩,⟨⟨(R u7 Z714 7),Z6492,(R u7 Z714 7),(R u7 Z714 7)⟩,Z1893,Z3317,(R (R Z5057 u84 84) u90 90)⟩,⟨⟨(R Z964 u84 84),(R (R Z6808 u28 28) u68 68),(R Z964 u84 84),(R Z964 u84 84)⟩,(R Z2187 u122 122),Z3591,(R (R Z5427 u93 93) u117 117)⟩⟩,⟨⟨⟨Z247,(R Z5972 u68 68),Z247,Z247⟩,⟨Z1228,(R Z7532 u99 99),Z1228,Z1228⟩,(R u57 Z2509 57),(R (R Z4014 u12 12) u76 76)⟩,⟨⟨(R Z491 u90 90),Z6264,(R Z491 u90 90),(R Z491 u90 90)⟩,(R Z1605 u93 93),(R u116 Z2911 116),(R (R (R Z4789 u12 12) u76 76) u90 90)⟩,⟨⟨(R u71 Z751 71),(R Z6576 u99 99),(R u71 Z751 71),(R u71 Z751 71)⟩,Z1957,Z3375,(R (R (R Z5111 u84 84) u93 93) u117 117)⟩,⟨⟨Z1046,(R (R (R Z6843 u28 28) u68 68) u104 104),Z1046,Z1046⟩,(R u36 Z2247 36),Z3677,Z5485⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z5555 u93 93) u117 117),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1115,(R Z6925 u99 99),Z1115,Z1115⟩,(R u126 Z2391 126),Z3782⟩,⟨⟨(R u71 Z320 71),Z6056,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1388,(R (R Z7713 u99 99) u104 104),Z1388,Z1388⟩,(R Z2665 u99 99),Z4221⟩,⟨⟨Z626,Z6356,Z626,Z626⟩,(R u36 Z1723 36),(R u57 Z3034 57),(R (R (R Z4823 u12 12) u76 76) u93 93)⟩,⟨⟨(R u1 Z817 1),(R Z6688 u104 104),(R u1 Z817 1),(R u1 Z817 1)⟩,(R (R Z2024 u99 99) u104 104),Z3446,(R (R Z5231 u93 93) u117 117)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z5629,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u7 Z1148 7),(R (R Z7250 u28 28) u99 99),(R u7 Z1148 7),(R u7 Z1148 7)⟩,Z2430,Z3835⟩,⟨⟨(R u7 Z337 7),Z6128,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u62 (R u30 Z1510 30) 62),(R Z7769 u99 99),(R u62 (R u30 Z1510 30) 62),(R u62 (R u30 Z1510 30) 62)⟩,Z2828,Z4595⟩,⟨⟨Z683,Z6428,Z683,Z683⟩,(R u36 Z1827 36),(R u126 Z3207 126),Z4955⟩,⟨⟨(R Z915 u90 90),(R (R Z6759 u68 68) u104 104),(R Z915 u90 90),(R Z915 u90 90)⟩,(R u121 Z2117 121),Z3521,(R (R Z5369 u90 90) u117 117)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z5829,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1195,(R Z7461 u99 99),Z1195,Z1195⟩,Z2463,Z3939⟩,⟨⟨(R u1 Z404 1),(R Z6208 u99 99),(R u1 Z404 1),(R u1 Z404 1)⟩,Z1572,(R Z2873 u117 117),(R (R (R (R Z4754 u12 12) u76 76) u84 84) u93 93)⟩,⟨⟨(R u7 Z722 7),(R Z6508 u99 99),(R u7 Z722 7),(R u7 Z722 7)⟩,Z1919,Z3321,(R Z5068 u84 84)⟩,⟨⟨Z969,(R Z6814 u68 68),Z969,Z969⟩,Z2196,Z3613,Z5436⟩⟩,⟨⟨⟨Z271,(R Z5988 u68 68),Z271,Z271⟩,⟨Z1232,(R Z7578 u28 28),Z1232,Z1232⟩,(R u121 Z2542 121),(R (R Z4038 u12 12) u76 76)⟩,⟨⟨(R Z518 u12 12),Z6284,(R Z518 u12 12),(R Z518 u12 12)⟩,Z1614,(R u57 Z2940 57),(R (R (R Z4793 u12 12) u76 76) u90 90)⟩,⟨⟨(R Z780 u12 12),Z6600,(R Z780 u12 12),(R Z780 u12 12)⟩,(R Z1974 u104 104),Z3384,(R Z5124 u84 84)⟩,⟨⟨(R Z1072 u117 117),(R (R Z6849 u68 68) u99 99),(R Z1072 u117 117),(R Z1072 u117 117)⟩,(R u124 Z2274 124),Z3713,Z5500⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z5562 u93 93) u117 117),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z1126 u94 94),(R (R Z7017 u99 99) u104 104),(R Z1126 u94 94),(R Z1126 u94 94)⟩,Z2402,Z3803⟩,⟨⟨(R u71 Z325 71),Z6072,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1392,(R (R Z7736 u28 28) u104 104),Z1392,Z1392⟩,(R u124 (R u116 Z2703 116) 124),Z4334⟩,⟨⟨(R Z649 u93 93),Z6372,(R Z649 u93 93),(R Z649 u93 93)⟩,Z1743,(R u124 (R u121 Z3048 121) 124),(R (R Z4882 u12 12) u76 76)⟩,⟨⟨(R u65 Z849 65),(R (R Z6724 u68 68) u99 99),(R u65 Z849 65),(R u65 Z849 65)⟩,(R u36 Z2042 36),Z3470,(R Z5288 u117 117)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z5647 u117 117),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u71 Z1163 71),(R Z7274 u99 99),(R u71 Z1163 71),(R u71 Z1163 71)⟩,Z2439,Z3868⟩,⟨⟨(R u7 Z341 7),(R Z6152 u104 104),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u62 (R u30 Z1518 30) 62),(R Z7799 u99 99),(R u62 (R u30 Z1518 30) 62),(R u62 (R u30 Z1518 30) 62)⟩,Z2836,Z4630⟩,⟨⟨(R Z701 u94 94),Z6452,(R Z701 u94 94),(R Z701 u94 94)⟩,(R u36 Z1836 36),(R (R Z3233 u61 61) u64 64),Z5011⟩,⟨⟨Z922,(R Z6775 u68 68),Z922,Z922⟩,Z2151,Z3546,(R (R Z5404 u90 90) u117 117)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z5836,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1203,(R Z7479 u104 104),Z1203,Z1203⟩,(R (R Z2480 u46 46) u64 64),(R (R (R Z3979 u12 12) u76 76) u84 84)⟩,⟨⟨(R u65 Z424 65),Z6232,(R u65 Z424 65),(R u65 Z424 65)⟩,Z1579,(R Z2877 u117 117),(R (R (R Z4768 u12 12) u76 76) u90 90)⟩,⟨⟨(R u71 Z736 71),Z6532,(R u71 Z736 71),(R u71 Z736 71)⟩,(R Z1923 u117 117),Z3335,(R (R Z5088 u84 84) u93 93)⟩,⟨⟨Z982,(R (R Z6829 u28 28) u68 68),Z982,Z982⟩,(R Z2236 u99 99),Z3649,Z5456⟩⟩,⟨⟨⟨Z294,(R (R Z6004 u68 68) u99 99),Z294,Z294⟩,⟨(R u121 Z1277 121),(R (R Z7592 u28 28) u104 104),(R u121 Z1277 121),(R u121 Z1277 121)⟩,(R (R (R Z2586 u52 52) u54 54) u58 58),(R Z4123 u84 84)⟩,⟨⟨(R Z543 u76 76),Z6304,(R Z543 u76 76),(R Z543 u76 76)⟩,Z1649,(R u121 Z2956 121),(R (R (R Z4798 u12 12) u76 76) u90 90)⟩,⟨⟨Z788,Z6620,Z788,Z788⟩,(R u7 Z1984 7),Z3412,(R (R Z5168 u84 84) u117 117)⟩,⟨⟨Z1076,(R Z6859 u68 68),Z1076,Z1076⟩,(R (R Z2316 u46 46) u61 61),Z3739,(R Z5513 u93 93)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z5534 u93 93),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z1082,(R (R Z6868 u68 68) u99 99),Z1082,Z1082⟩,(R u126 Z2377 126),Z3758⟩,⟨⟨(R u7 Z308 7),(R Z6028 u68 68),(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R Z1364 u28 28),(R (R Z7613 u99 99) u104 104),(R Z1364 u28 28),(R Z1364 u28 28)⟩,Z2632,(R Z4162 u84 84)⟩,⟨⟨Z609,(R Z6324 u99 99),Z609,Z609⟩,Z1659,(R u121 Z2961 121),(R (R (R Z4816 u12 12) u76 76) u93 93)⟩,⟨⟨Z804,(R Z6644 u99 99),Z804,Z804⟩,(R u7 Z1993 7),Z3424,(R (R Z5187 u84 84) u117 117)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z5578 u93 93),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u7 Z1135 7),(R (R Z7153 u99 99) u104 104),(R u7 Z1135 7),(R u7 Z1135 7)⟩,Z2415,Z3826⟩,⟨⟨(R u71 Z330 71),Z6100,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u30 Z1450 30),(R (R Z7751 u28 28) u99 99),(R u30 Z1450 30),(R u30 Z1450 30)⟩,(R u126 Z2813 126),(R Z4392 u93 93)⟩,⟨⟨Z654,Z6400,Z654,Z654⟩,(R u36 Z1773 36),(R u124 (R u116 Z3105 116) 124),(R (R Z4907 u84 84) u93 93)⟩,⟨⟨Z882,(R (R Z6738 u28 28) u68 68),Z882,Z882⟩,Z2054,Z3498,Z5306⟩⟩,⟨⟨⟨(R u65 Z70 65),Z5751,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u71 Z1172 71),(R (R Z7378 u99 99) u104 104),(R u71 Z1172 71),(R u71 Z1172 71)⟩,Z2450,Z3884⟩,⟨⟨(R u71 Z363 71),Z6180,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1557,(R (R Z7823 u99 99) u104 104),Z1557,Z1557⟩,Z2850,Z4698⟩,⟨⟨(R u7 Z707 7),Z6472,(R u7 Z707 7),(R u7 Z707 7)⟩,Z1879,(R Z3258 u128 128),Z5050⟩,⟨⟨Z942,(R (R Z6799 u68 68) u99 99),Z942,Z942⟩,Z2180,Z3572,(R Z5422 u93 93)⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R Z5960 u68 68),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1217,(R Z7515 u99 99),Z1217,Z1217⟩,(R (R Z2504 u104 104) u128 128),(R (R (R Z3995 u12 12) u76 76) u93 93)⟩,⟨⟨(R (R Z487 u76 76) u90 90),Z6252,(R (R Z487 u76 76) u90 90),(R (R Z487 u76 76) u90 90)⟩,(R Z1602 u93 93),(R (R Z2903 u52 52) u64 64),(R (R (R (R Z4785 u12 12) u76 76) u90 90) u93 93)⟩,⟨⟨(R u71 Z746 71),(R Z6560 u28 28),(R u71 Z746 71),(R u71 Z746 71)⟩,(R (R Z1950 u46 46) u54 54),Z3357,(R (R Z5102 u84 84) u93 93)⟩,⟨⟨Z1032,(R (R Z6840 u28 28) u68 68),Z1032,Z1032⟩,(R Z2241 u99 99),Z3666,Z5481⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z5541 u93 93),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1105,(R (R Z6877 u68 68) u104 104),Z1105,Z1105⟩,(R u126 Z2386 126),Z3775⟩,⟨⟨(R u7 Z316 7),Z6044,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1373,(R (R Z7690 u28 28) u99 99),Z1373,Z1373⟩,(R Z2637 u52 52),(R Z4178 u84 84)⟩,⟨⟨Z621,Z6340,Z621,Z621⟩,(R u65 Z1695 65),(R u57 Z3031 57),(R (R (R Z4820 u12 12) u76 76) u93 93)⟩,⟨⟨(R Z809 u76 76),Z6672,(R Z809 u76 76),(R Z809 u76 76)⟩,(R u71 Z2018 71),Z3441,(R Z5222 u93 93)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z5585 u93 93),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u7 Z1143 7),(R Z7208 u99 99),(R u7 Z1143 7),(R u7 Z1143 7)⟩,Z2425,Z3830⟩,⟨⟨Z334,Z6116,Z334,Z334⟩,⟨(R u62 (R u30 Z1504 30) 62),(R (R Z7760 u28 28) u104 104),(R u62 (R u30 Z1504 30) 62),(R u62 (R u30 Z1504 30) 62)⟩,Z2825,Z4467⟩,⟨⟨(R u30 Z666 30),Z6416,(R u30 Z666 30),(R u30 Z666 30)⟩,(R u36 Z1822 36),(R u126 (R u121 Z3156 121) 126),(R Z4939 u90 90)⟩,⟨⟨(R (R Z912 u84 84) u90 90),(R Z6747 u68 68),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,(R u57 Z2095 57),Z3505,(R (R Z5323 u90 90) u117 117)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z5810,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1182,(R Z7437 u99 99),Z1182,Z1182⟩,Z2454,(R Z3903 u84 84)⟩,⟨⟨(R u1 Z392 1),(R Z6196 u28 28),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1566,(R Z7843 u104 104),Z1566,Z1566⟩,Z2868,(R (R (R Z4737 u12 12) u76 76) u93 93)⟩,⟨⟨(R u7 Z716 7),(R Z6496 u28 28),(R u7 Z716 7),(R u7 Z716 7)⟩,Z1894,Z3318,(R (R Z5059 u84 84) u93 93)⟩,⟨⟨(R Z966 u84 84),(R Z6810 u68 68),(R Z966 u84 84),(R Z966 u84 84)⟩,(R Z2188 u122 122),Z3609,(R Z5430 u93 93)⟩⟩,⟨⟨⟨Z268,(R Z5976 u68 68),Z268,Z268⟩,⟨(R Z1229 u84 84),(R (R Z7547 u99 99) u104 104),(R Z1229 u84 84),(R Z1229 u84 84)⟩,(R u57 Z2512 57),(R (R Z4022 u12 12) u76 76)⟩,⟨⟨Z493,(R Z6268 u99 99),Z493,Z493⟩,Z1606,(R u116 Z2917 116),(R (R (R Z4790 u12 12) u76 76) u90 90)⟩,⟨⟨Z754,Z6580,Z754,Z754⟩,Z1968,Z3376,(R (R Z5112 u84 84) u93 93)⟩,⟨⟨Z1047,(R (R Z6844 u28 28) u68 68),Z1047,Z1047⟩,(R u36 Z2253 36),Z3689,Z5487⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z5558 u93 93),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1118,(R Z6939 u99 99),Z1118,Z1118⟩,(R u126 Z2393 126),Z3784⟩,⟨⟨(R u71 Z321 71),Z6060,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1389,(R Z7714 u99 99),Z1389,Z1389⟩,(R u116 Z2693 116),(R Z4238 u117 117)⟩,⟨⟨Z632,Z6360,Z632,Z632⟩,(R u36 Z1724 36),(R u124 (R u121 Z3045 121) 124),(R (R (R Z4825 u12 12) u76 76) u93 93)⟩,⟨⟨(R u1 Z823 1),Z6700,(R u1 Z823 1),(R u1 Z823 1)⟩,(R u36 Z2035 36),Z3447,Z5238⟩⟩,⟨⟨⟨(R u1 Z40 1),Z5631,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u7 Z1149 7),(R (R Z7252 u28 28) u104 104),(R u7 Z1149 7),(R u7 Z1149 7)⟩,Z2433,Z3854⟩,⟨⟨(R u7 Z338 7),Z6136,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u62 (R u30 Z1513 30) 62),(R (R Z7777 u99 99) u104 104),(R u62 (R u30 Z1513 30) 62),(R u62 (R u30 Z1513 30) 62)⟩,Z2830,Z4602⟩,⟨⟨Z689,(R Z6432 u104 104),Z689,Z689⟩,(R u36 Z1829 36),(R (R u126 (R (R Z3210 u94 94) u122 122) 126) u128 128),(R Z4966 u93 93)⟩,⟨⟨(R (R Z916 u84 84) u90 90),(R Z6760 u68 68),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,(R u121 Z2121 121),Z3522,(R (R Z5386 u90 90) u117 117)⟩⟩,⟨⟨⟨(R u36 Z160 36),Z5831,(R u36 Z160 36),(R u36 Z160 36)⟩,⟨Z1197,(R Z7463 u104 104),Z1197,Z1197⟩,Z2472,Z3947⟩,⟨⟨(R u1 Z405 1),Z6212,(R u1 Z405 1),(R u1 Z405 1)⟩,Z1574,(R Z2874 u117 117),(R (R (R Z4762 u12 12) u76 76) u84 84)⟩,⟨⟨(R u7 Z723 7),Z6512,(R u7 Z723 7),(R u7 Z723 7)⟩,(R Z1920 u117 117),Z3322,(R (R Z5069 u84 84) u117 117)⟩,⟨⟨Z971,(R Z6817 u68 68),Z971,Z971⟩,Z2198,Z3620,Z5438⟩⟩,⟨⟨⟨Z287,(R (R Z5992 u28 28) u68 68),Z287,Z287⟩,⟨(R Z1233 u84 84),(R Z7581 u99 99),(R Z1233 u84 84),(R Z1233 u84 84)⟩,Z2560,(R (R Z4046 u12 12) u76 76)⟩,⟨⟨Z519,Z6292,Z519,Z519⟩,Z1637,(R u57 Z2945 57),(R (R (R Z4794 u12 12) u76 76) u90 90)⟩,⟨⟨Z782,(R Z6604 u99 99),Z782,Z782⟩,(R Z1976 u104 104),Z3385,(R Z5126 u84 84)⟩,⟨⟨(R (R Z1073 u93 93) u117 117),(R Z6852 u68 68),(R (R Z1073 u93 93) u117 117),(R (R Z1073 u93 93) u117 117)⟩,(R u124 Z2280 124),Z3733,Z5502⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z5563 u93 93),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z1127 u94 94),(R Z7018 u99 99),(R Z1127 u94 94),(R Z1127 u94 94)⟩,Z2404,Z3805⟩,⟨⟨(R u71 Z326 71),(R Z6076 u99 99),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1393,(R (R Z7741 u28 28) u99 99),Z1393,Z1393⟩,Z2735,Z4342⟩,⟨⟨(R Z650 u93 93),(R Z6376 u99 99),(R Z650 u93 93),(R Z650 u93 93)⟩,Z1755,(R u121 Z3055 121),(R (R (R Z4885 u12 12) u76 76) u117 117)⟩,⟨⟨Z864,(R (R Z6726 u68 68) u104 104),Z864,Z864⟩,(R u36 Z2043 36),Z3471,Z5289⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z5649 u117 117),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u71 Z1165 71),(R Z7283 u104 104),(R u71 Z1165 71),(R u71 Z1165 71)⟩,Z2444,Z3875⟩,⟨⟨(R u7 Z342 7),Z6160,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u62 (R u30 Z1519 30) 62),(R Z7802 u99 99),(R u62 (R u30 Z1519 30) 62),(R u62 (R u30 Z1519 30) 62)⟩,Z2837,Z4645⟩,⟨⟨(R Z702 u94 94),(R Z6456 u28 28),(R Z702 u94 94),(R Z702 u94 94)⟩,(R (R u36 Z1839 36) u52 52),(R (R Z3234 u61 61) u64 64),(R Z5032 u117 117)⟩,⟨⟨Z926,(R (R Z6783 u28 28) u68 68),Z926,Z926⟩,(R (R Z2157 u46 46) u58 58),Z3547,(R (R Z5408 u90 90) u117 117)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z5846,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1205,(R Z7491 u28 28),Z1205,Z1205⟩,Z2487,(R (R Z3982 u12 12) u76 76)⟩,⟨⟨Z440,Z6236,Z440,Z440⟩,Z1586,Z2878,(R (R (R Z4770 u12 12) u76 76) u93 93)⟩,⟨⟨(R u71 Z739 71),(R Z6536 u28 28),(R u71 Z739 71),(R u71 Z739 71)⟩,Z1924,Z3351,(R Z5091 u84 84)⟩,⟨⟨(R (R Z992 u28 28) u52 52),(R (R Z6832 u68 68) u99 99),(R (R Z992 u28 28) u52 52),(R (R Z992 u28 28) u52 52)⟩,(R Z2237 u99 99),Z3651,Z5459⟩⟩,⟨⟨⟨Z295,(R Z6008 u68 68),Z295,Z295⟩,⟨(R u30 Z1305 30),(R Z7594 u28 28),(R u30 Z1305 30),(R u30 Z1305 30)⟩,(R u116 Z2598 116),(R Z4124 u84 84)⟩,⟨⟨(R Z544 u76 76),Z6308,(R Z544 u76 76),(R Z544 u76 76)⟩,(R (R Z1654 u94 94) u128 128),(R u121 Z2957 121),(R (R (R Z4799 u12 12) u76 76) u93 93)⟩,⟨⟨Z794,Z6628,Z794,Z794⟩,(R u7 Z1986 7),Z3413,(R Z5171 u84 84)⟩,⟨⟨Z1077,(R (R Z6863 u68 68) u99 99),Z1077,Z1077⟩,(R (R Z2318 u46 46) u61 61),Z3752,(R Z5514 u93 93)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p26181 ok26181)
