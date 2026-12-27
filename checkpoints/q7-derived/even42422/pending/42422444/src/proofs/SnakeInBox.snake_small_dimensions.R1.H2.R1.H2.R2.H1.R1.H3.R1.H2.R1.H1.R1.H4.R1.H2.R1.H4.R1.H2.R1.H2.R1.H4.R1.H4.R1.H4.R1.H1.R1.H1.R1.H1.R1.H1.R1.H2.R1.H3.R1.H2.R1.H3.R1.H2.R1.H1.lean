import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1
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
private def s37253 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3227975) (lf 127558248497246) (lf 57349)) (node (lf 10805829787) (lf 837755296490520604) (lf 10805829787) (lf 10805829787)) (node (lf 96111964126363120197550110) (lf 126456722931776) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 1859779) (lf 5903633724897170210836) (lf 1859779) (lf 1859779))) (node (node (lf 79791760605864921497911300) (lf 3391869) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 94569074278532) (lf 94563771711528) (lf 94569074278532) (lf 94569074278532)) (node (lf 15369543875) (lf 909804098797781004) (lf 15369543875) (lf 15369543875)) (node (lf 130857051963562) (lf 7010555464011580047382) (lf 130857051963562) (lf 130857051963562))) (node (node (lf 9731940489) (lf 837764098019508268) (lf 9731940489) (lf 9731940489)) (node (lf 103915460059277) (lf 981879282806980652) (lf 103915460059277) (lf 103915460059277)) (node (lf 778319) (lf 7969714090555602108424) (lf 778319) (lf 778319)) (node (lf 1153058410315186392) (lf 7010555469509138186272) (lf 1153058410315186392) (lf 1153058410315186392))) (node (node (lf 14563942537) (lf 105562176667712) (lf 14563942537) (lf 14563942537)) (node (lf 1387172460461703188) (lf 136347495612468) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 51133398212635) (lf 8781316788803793485836) (lf 51133398212635) (lf 51133398212635)) (node (lf 3375389) (lf 855785095410728998) (lf 3375389) (lf 3375389)))) (node (node (node (lf 1204357) (lf 3342673) (lf 1044953873959813188) (lf 1204357)) (node (lf 87046201075363972919820304) (lf 819740897712701468) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 175926223028272) (lf 126457259802696) (lf 175926223028272) (lf 175926223028272)) (node (lf 1044961022799544484) (lf 8781370836397368541204) (lf 1044961022799544484) (lf 1044961022799544484))) (node (node (lf 24740957888517) (lf 85771235426332) (lf 24740957888517) (lf 24740957888517)) (node (lf 100617059360931) (lf 136347495333928) (lf 100617059360931) (lf 100617059360931)) (node (lf 1035937878814244998) (lf 882802292242808880) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 16040911023) (lf 8191210135125922136086) (lf 16040911023) (lf 16040911023))) (node (node (lf 14161191059) (lf 100064618266676) (lf 14161191059) (lf 14161191059)) (node (lf 7449485359) (lf 105564659515436) (lf 7449485359) (lf 7449485359)) (node (lf 647241) (lf 828759097586614280) (lf 647241) (lf 647241)) (node (lf 17248821441) (lf 7969876233336327274528) (lf 17248821441) (lf 17248821441))) (node (node (lf 102815008792731) (lf 13422362631) (lf 102815008792731) (lf 102815008792731)) (node (lf 135802102669463) (lf 7379562420672666271798) (lf 135802102669463) (lf 135802102669463)) (node (lf 6241869853) (lf 7010456379322219577356) (lf 6241869853) (lf 6241869853)) (node (lf 3309863) (lf 855785095679164458) (lf 3309863) (lf 3309863)))) (node (node (node (lf 1409359877) (lf 3318163) (lf 1409359877) (lf 1409359877)) (node (lf 15101075617) (lf 102265050841116) (lf 15101075617) (lf 15101075617)) (node (lf 141300197695665) (lf 14630469718) (lf 141300197695665) (lf 141300197695665)) (node (lf 128108608413863) (lf 7305766418486741418004) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 253963) (lf 94567328481320) (lf 253963) (lf 253963)) (node (lf 10994466657705893576714) (lf 12482723880) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 128106595147973) (lf 7305541231908302716936) (lf 128106595147973) (lf 128106595147973)) (node (lf 2023635) (lf 7305631313796454940698) (lf 2023635) (lf 2023635))) (node (node (lf 1286293) (lf 126452897726516) (lf 1286293) (lf 1286293)) (node (lf 16040583343) (lf 119858310889516) (lf 16040583343) (lf 16040583343)) (node (lf 14161584277) (lf 1071957875511640072) (lf 14161584277) (lf 14161584277)) (node (lf 3260681) (lf 7231871364596804927524) (lf 3260681) (lf 3260681))) (node (node (lf 51129237069845) (lf 126452897726550) (lf 51129237069845) (lf 51129237069845)) (node (lf 16711622839) (lf 8486529194683838267446) (lf 16711622839) (lf 16711622839)) (node (lf 123160269275294) (lf 8191093036038052151308) (lf 123160269275294) (lf 123160269275294)) (node (lf 3244337) (lf 1044939578966261808) (lf 3244337) (lf 3244337)))) (node (node (node (lf 13221666949) (lf 3482023) (lf 13221666949) (lf 13221666949)) (node (lf 1351717) (lf 8265123215508996046876) (lf 1351717) (lf 1351717)) (node (lf 15235326147) (lf 126458870415456) (lf 15235326147) (lf 15235326147)) (node (lf 136904835915977) (lf 6125039690877872898070) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 1695879) (lf 123154631229480) (lf 1695879) (lf 1695879)) (node (lf 59926403964965) (lf 704552) (lf 59926403964965) (lf 59926403964965)) (node (lf 12175202411205714526218) (lf 6493929528659879837704) (lf 12175202411205714526218) (lf 12175202411205714526218)) (node (lf 16712130791) (lf 127555698114586) (lf 16712130791) (lf 16712130791))) (node (node (lf 10805764245) (lf 1008906381418037302) (lf 10805764245) (lf 10805764245)) (node (lf 864788446912544912) (lf 1026926274868150324) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 66526426882121) (lf 1044957168468213768) (lf 66526426882121) (lf 66526426882121)) (node (lf 3195157) (lf 999900283352629284) (lf 3195157) (lf 3195157))) (node (node (lf 720662262378037388) (lf 15033491552) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 855787295844221082) (lf 126456320278586) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 123709958062240) (lf 891813890684928012) (lf 123709958062240) (lf 123709958062240)) (node (lf 3309887) (lf 891820490707484740) (lf 3309887) (lf 3309887))))) (node (node (node (node (lf 548869) (lf 3490121) (lf 7969876249829001691198) (lf 548869)) (node (lf 10671579287) (lf 1008892084880736284) (lf 10671579287) (lf 10671579287)) (node (lf 106115691405471) (lf 1117002666804346952) (lf 106115691405471) (lf 106115691405471)) (node (lf 13134604257418382426148) (lf 6125012668180596998164) (lf 13134604257418382426148) (lf 13134604257418382426148))) (node (node (lf 13490069641) (lf 3506557) (lf 13490069641) (lf 13490069641)) (node (lf 1026915284114751620) (lf 1116987273641295912) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 1026930679425286276) (lf 765696607303057434) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 892973) (lf 7969786155846221561878) (lf 892973) (lf 892973))) (node (node (lf 11879456905) (lf 94563771711499) (lf 11879456905) (lf 11879456905)) (node (lf 130304007577741) (lf 1116987273641361452) (lf 130304007577741) (lf 130304007577741)) (node (lf 7449731147) (lf 828752500516749320) (lf 7449731147) (lf 7449731147)) (node (lf 1007707) (lf 1044931881311010848) (lf 1007707) (lf 1007707))) (node (node (lf 972865490509791368) (lf 12886007872) (lf 972865490509791368) (lf 972865490509791368)) (node (lf 34638307581975) (lf 14630469684) (lf 34638307581975) (lf 34638307581975)) (node (lf 104576584825608357357895706) (lf 6272568601973985820684) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 3522845) (lf 972878685722574886) (lf 3522845) (lf 3522845)))) (node (node (node (lf 1204359) (lf 3227993) (lf 8781623065464292442182) (lf 1204359)) (node (lf 106113677910173) (lf 1008892084880834588) (lf 106113677910173) (lf 106113677910173)) (node (lf 175926222913568) (lf 704588) (lf 175926222913568) (lf 175926222913568)) (node (lf 61029808365639) (lf 8191093040436098662420) (lf 61029808365639) (lf 61029808365639))) (node (node (lf 81000834017446539126980612) (lf 819740903148535836) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 1035927981061849222) (lf 100060658843688) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 4899528773) (lf 127555160989744) (lf 4899528773) (lf 4899528773)) (node (lf 892977) (lf 7969885235038023893014) (lf 892977) (lf 892977))) (node (node (lf 12013756563) (lf 109960223064116) (lf 12013756563) (lf 12013756563)) (node (lf 4228243495) (lf 8486403088396713525292) (lf 4228243495) (lf 4228243495)) (node (lf 794697) (lf 7453277314084833198088) (lf 794697) (lf 794697)) (node (lf 3195139) (lf 8191246169420499304480) (lf 3195139) (lf 3195139))) (node (node (lf 120409073885339) (lf 119852807847947) (lf 120409073885339) (lf 120409073885339)) (node (lf 105015642742935) (lf 900819986804178998) (lf 105015642742935) (lf 105015642742935)) (node (lf 1826911) (lf 6272613637970259607564) (lf 1826911) (lf 1826911)) (node (lf 3522857) (lf 8781541985277836836906) (lf 3522857) (lf 3522857)))) (node (node (node (lf 2483134469) (lf 3514795) (lf 2483134469) (lf 2483134469)) (node (lf 2885984291) (lf 105563585773596) (lf 2885984291) (lf 2885984291)) (node (lf 9445602264933595545776) (lf 15301640278) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 135805726941383) (lf 8781532965983954173972) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 647215) (lf 100064618266664) (lf 647215) (lf 647215)) (node (lf 11745468587) (lf 1026926274868150312) (lf 11745468587) (lf 11745468587)) (node (lf 128106595147913) (lf 5903624711100845686792) (lf 128106595147913) (lf 128106595147913)) (node (lf 1728691) (lf 6493992588950267789338) (lf 1728691) (lf 1728691))) (node (node (lf 47830836371475) (lf 1105972) (lf 47830836371475) (lf 47830836371475)) (node (lf 3288719401) (lf 8486529189186280128556) (lf 3288719401) (lf 3288719401)) (node (lf 118761350267028) (lf 1044939576281907208) (lf 118761350267028) (lf 118761350267028)) (node (lf 3195149) (lf 7010528450110397169700) (lf 3195149) (lf 3195149))) (node (node (lf 51129237020685) (lf 1008926169741606923) (lf 51129237020685) (lf 51129237020685)) (node (lf 34638576050203) (lf 7379562422871689527354) (lf 34638576050203) (lf 34638576050203)) (node (lf 6510338137) (lf 1044926382410612748) (lf 6510338137) (lf 6510338137)) (node (lf 3391797) (lf 8191246178216592326704) (lf 3391797) (lf 3391797)))) (node (node (node (lf 73735) (lf 3506547) (lf 73735) (lf 73735)) (node (lf 24741763391493) (lf 8486511165991677591580) (lf 24741763391493) (lf 24741763391493)) (node (lf 14161633475) (lf 720650715424620552) (lf 14161633475) (lf 14161633475)) (node (lf 136355080093896) (lf 7305631311597431685142) (lf 136355080093896) (lf 136355080093896))) (node (node (lf 7600842271574581133446) (lf 126452897726504) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 11068532859376786292772) (lf 1035951066443415592) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 14698504387) (lf 5903651732698609958920) (lf 14698504387) (lf 14698504387)) (node (lf 2039929) (lf 6125057710773940551712) (lf 2039929) (lf 2039929))) (node (node (lf 10805764233) (lf 1116992772206690358) (lf 10805764233) (lf 10805764233)) (node (lf 3691421747) (lf 109956263641140) (lf 3691421747) (lf 3691421747)) (node (lf 1549304248956297288) (lf 6051198665889813790732) (lf 1549304248956297288) (lf 1549304248956297288)) (node (lf 3162391) (lf 8191246171619522560036) (lf 3162391) (lf 3162391))) (node (node (lf 846764701413179532) (lf 1117018060974129252) (lf 846764701413179532) (lf 846764701413179532)) (node (lf 12953559227) (lf 109964048269376) (lf 12953559227) (lf 12953559227)) (node (lf 1859683) (lf 7305766414088694906892) (lf 1859683) (lf 1859683)) (node (lf 3440961) (lf 1071964475802632260) (lf 3440961) (lf 3440961))))) (node (node (node (node (lf 286731) (lf 3342667) (lf 8191327250706466537534) (lf 286731)) (node (lf 14966579351) (lf 774704901304713244) (lf 14966579351) (lf 14966579351)) (node (lf 7084410014100092207262) (lf 1117002666804428872) (lf 7084410014100092207262) (lf 7084410014100092207262)) (node (lf 128108474425541) (lf 7305604288900155785236) (lf 128108474425541) (lf 128108474425541))) (node (node (lf 221195) (lf 9060024331) (lf 221195) (lf 221195)) (node (lf 56628003282983) (lf 105557411659816) (lf 56628003282983) (lf 56628003282983)) (node (lf 98531217785703672605851654) (lf 792723702222815268) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1941733) (lf 855785094336987158) (lf 1941733) (lf 1941733))) (node (node (lf 1543675923) (lf 1008900883859898412) (lf 1543675923) (lf 1543675923)) (node (lf 8707655931444491223180) (lf 100067101294636) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 13893198023) (lf 1044925282630533128) (lf 13893198023) (lf 13893198023)) (node (lf 893021) (lf 972878685319921696) (lf 893021) (lf 893021))) (node (node (lf 972878685320413320) (lf 109960223178824) (lf 972878685320413320) (lf 972878685320413320)) (node (lf 105015777091763) (lf 1035953265466703924) (lf 105015777091763) (lf 105015777091763)) (node (lf 122610245001371) (lf 7305586270103599759372) (lf 122610245001371) (lf 122610245001371)) (node (lf 3277089) (lf 8191210143922015158310) (lf 3277089) (lf 3277089)))) (node (node (node (lf 1335435) (lf 3359067) (lf 1044957173836922968) (lf 1335435)) (node (lf 10805813393) (lf 819740899189112860) (lf 10805813393) (lf 10805813393)) (node (lf 106115691389089) (lf 14630469708) (lf 106115691389089) (lf 106115691389089)) (node (lf 131407277777123) (lf 7010555462912068419604) (lf 131407277777123) (lf 131407277777123))) (node (node (lf 6346382602072256233604) (lf 85771235721244) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 22542605918217) (lf 1035927976698888232) (lf 22542605918217) (lf 22542605918217)) (node (lf 4899528713) (lf 15570763899) (lf 4899528713) (lf 4899528713)) (node (lf 974899) (lf 8191327228716233981974) (lf 974899) (lf 974899))) (node (node (lf 29139004465171) (lf 9060401204) (lf 29139004465171) (lf 29139004465171)) (node (lf 11879702695) (lf 1008900880974053420) (lf 11879702695) (lf 11879702695)) (node (lf 5839151123) (lf 8781442887394336833544) (lf 5839151123) (lf 5839151123)) (node (lf 3318163) (lf 8191264183819008819232) (lf 3318163) (lf 3318163))) (node (node (lf 8043492070650799079562) (lf 125351037075467) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 7010591510958326464662) (lf 12214435894) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 12913153249393756454942) (lf 7305631306099873546252) (lf 12913153249393756454942) (lf 12913153249393756454942)) (node (lf 3309867) (lf 909828291610361904) (lf 3309867) (lf 3309867)))) (node (node (node (lf 9463472261) (lf 3457381) (lf 9463472261) (lf 9463472261)) (node (lf 12013838499) (lf 109961632350236) (lf 12013838499) (lf 12013838499)) (node (lf 9445602263833815416992) (lf 9150593986731289870426) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 9076870068535266394310) (lf 8781541973183208931348) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 1302673) (lf 102263909990440) (lf 1302673) (lf 1302673)) (node (lf 11745452195) (lf 5771984936) (lf 11745452195) (lf 11745452195)) (node (lf 128107668906121) (lf 828743704423596040) (lf 128107668906121) (lf 128107668906121)) (node (lf 958517) (lf 6494001596149522546714) (lf 958517) (lf 958517))) (node (node (lf 10256777044238822162438) (lf 837769595577647158) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 4362477613) (lf 864791188308672564) (lf 4362477613) (lf 4362477613)) (node (lf 52232775720983) (lf 1044942874816839688) (lf 52232775720983) (lf 52232775720983)) (node (lf 3326221) (lf 7305703376888051138596) (lf 3326221) (lf 3326221))) (node (node (lf 10478164980977407000588) (lf 1035947770123173978) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 105016045559979) (lf 1008908577555447866) (lf 105016045559979) (lf 105016045559979)) (node (lf 6510321697) (lf 828759097855049740) (lf 6510321697) (lf 6510321697)) (node (lf 3359031) (lf 1044953872617635888) (lf 3359031) (lf 3359031)))) (node (node (node (lf 1122439) (lf 3424633) (lf 1122439) (lf 1122439)) (node (lf 55528088969221) (lf 125354795368476) (lf 55528088969221) (lf 55528088969221)) (node (lf 42336097181763) (lf 972852294557827080) (lf 42336097181763) (lf 42336097181763)) (node (lf 15906463915) (lf 6493992586751244533782) (lf 15906463915) (lf 15906463915))) (node (node (lf 3288473613) (lf 1105960) (lf 3288473613) (lf 3288473613)) (node (lf 11068532859376786243596) (lf 15301640232) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 42336231399437) (lf 828747002958528520) (lf 42336231399437) (lf 42336231399437)) (node (lf 206716307144792) (lf 7305649331493499338784) (lf 206716307144792) (lf 206716307144792))) (node (node (lf 14563860617) (lf 1008908580441292858) (lf 14563860617) (lf 14563860617)) (node (lf 12550856883) (lf 119852807847988) (lf 12550856883) (lf 12550856883)) (node (lf 16711885001) (lf 828743704692031500) (lf 16711885001) (lf 16711885001)) (node (lf 3293463) (lf 828755801064947750) (lf 3293463) (lf 3293463))) (node (node (lf 4228128799) (lf 15436144742) (lf 4228128799) (lf 4228128799)) (node (lf 12953559197) (lf 12885606464) (lf 12953559197) (lf 12953559197)) (node (lf 6913024035) (lf 7969885229540465754124) (lf 6913024035) (lf 6913024035)) (node (lf 3547567) (lf 127556637884486) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 548899) (lf 3178833) (lf 8191246189211708604484) (lf 548899)) (node (lf 53330676293649) (lf 8264916049926136627228) (lf 53330676293649) (lf 53330676293649)) (node (lf 864796144030826654) (lf 8486511190180933402696) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 128108474179749) (lf 7010483405318030360596) (lf 128108474179749) (lf 128108474179749))) (node (node (lf 1269899) (lf 9060401163) (lf 1269899) (lf 1269899)) (node (lf 88859811084653856798556166) (lf 119852807651368) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 127007083520195) (lf 101166210785318) (lf 127007083520195) (lf 127007083520195)) (node (lf 7449927759) (lf 127555698081814) (lf 7449927759) (lf 7449927759))) (node (node (lf 1812127763) (lf 1035922481355735084) (lf 1812127763) (lf 1812127763)) (node (lf 1433647) (lf 864785692227010604) (lf 1433647) (lf 1433647)) (node (lf 16040714439) (lf 7969741112153366380552) (lf 16040714439) (lf 16040714439)) (node (lf 1941693) (lf 7305766425083811184672) (lf 1941693) (lf 1941693))) (node (node (lf 85231410240267290920763402) (lf 1026930672914726923) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 105015777091735) (lf 16643981364) (lf 105015777091735) (lf 105015777091735)) (node (lf 122060489179290) (lf 6125012663782550487052) (lf 122060489179290) (lf 122060489179290)) (node (lf 3162407) (lf 8191327237512327004198) (lf 3162407) (lf 3162407)))) (node (node (node (lf 1597603) (lf 3162463) (lf 1597603) (lf 1597603)) (node (lf 123705863938193) (lf 100066027552796) (lf 123705863938193) (lf 123705863938193)) (node (lf 106115557171377) (lf 1117018059967332428) (lf 106115557171377) (lf 106115557171377)) (node (lf 131407277777095) (lf 882806691967041556) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 774704907278172292) (lf 1116978477548142603) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 1333091880732508168) (lf 102260353220648) (lf 1333091880732508168) (lf 1333091880732508168)) (node (lf 48933166948361) (lf 6051162634893771505672) (lf 48933166948361) (lf 48933166948361)) (node (lf 811059) (lf 6125039693076896153626) (lf 811059) (lf 811059))) (node (node (lf 10537312403) (lf 125351036878855) (lf 10537312403) (lf 10537312403)) (node (lf 12819226795) (lf 1008900880974135340) (lf 12819226795) (lf 12819226795)) (node (lf 14698569923) (lf 909828288926007304) (lf 14698569923) (lf 14698569923)) (node (lf 3547567) (lf 6272640672762163413028) (lf 3547567) (lf 3547567))) (node (node (lf 1286173) (lf 1105996) (lf 1286173) (lf 1286173)) (node (lf 9076653869361651826838) (lf 119858981978166) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 123160269373646) (lf 6493992581253686394892) (lf 123160269373646) (lf 123160269373646)) (node (lf 3457325) (lf 1071957878195994672) (lf 3457325) (lf 3457325)))) (node (node (node (lf 10000375941) (lf 3309935) (lf 10000375941) (lf 10000375941)) (node (lf 15235080355) (lf 1035913683047907356) (lf 15235080355) (lf 15235080355)) (node (lf 5033746499) (lf 136354072559706) (lf 5033746499) (lf 5033746499)) (node (lf 9076870068535266164902) (lf 6051225692985136201750) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 1433739) (lf 9060401192) (lf 1433739) (lf 1433739)) (node (lf 1417261) (lf 126450682921000) (lf 1417261) (lf 1417261)) (node (lf 1044953874296258696) (lf 8191020976244990836744) (lf 1044953874296258696) (lf 1044953874296258696)) (node (lf 8121147447) (lf 855785094605422618) (lf 8121147447) (lf 8121147447))) (node (node (lf 12282159251) (lf 100060658843659) (lf 12282159251) (lf 12282159251)) (node (lf 106114751766673) (lf 12214255668) (lf 106114751766673) (lf 106114751766673)) (node (lf 103367511432038939215151126) (lf 1044943974328483848) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 3260687) (lf 1044931881579446308) (lf 3260687) (lf 3260687))) (node (node (lf 103914654638235) (lf 1026943867054456843) (lf 103914654638235) (lf 103914654638235)) (node (lf 105015911276699) (lf 8265123232001670463546) (lf 105015911276699) (lf 105015911276699)) (node (lf 123710025179297) (lf 7969786150348663422988) (lf 123710025179297) (lf 123710025179297)) (node (lf 3440955) (lf 972881985465417790) (lf 3440955) (lf 3440955)))) (node (node (node (lf 1122313) (lf 3539321) (lf 1122313) (lf 1122313)) (node (lf 88253503491431971867082756) (lf 837764092583575592) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 97926681079912863791333380) (lf 693631316683603980) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 130857723248842) (lf 7969741119849947774998) (lf 130857723248842) (lf 130857723248842))) (node (node (lf 139273) (lf 819749699241558060) (lf 139273) (lf 139273)) (node (lf 130304007577771) (lf 864785690750517292) (lf 130304007577771) (lf 130304007577771)) (node (lf 100344827939107644646129676) (lf 6125039683181291503624) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 141303956185305) (lf 828753601639006240) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 12416360585) (lf 12482723851) (lf 12416360585) (lf 12416360585)) (node (lf 12550824083) (lf 136347495530548) (lf 12550824083) (lf 12550824083)) (node (lf 15101272265) (lf 7453151215494289850380) (lf 15101272265) (lf 15101272265)) (node (lf 3244315) (lf 7305703377987562766374) (lf 3244315) (lf 3244315))) (node (node (lf 6375596059) (lf 16644137080) (lf 6375596059) (lf 6375596059)) (node (lf 35738356244535) (lf 8486511185782886891584) (lf 35738356244535) (lf 35738356244535)) (node (lf 15369789603) (lf 8191327223218675843084) (lf 15369789603) (lf 15369789603)) (node (lf 3260741) (lf 1071967774337515594) (lf 3260741) (lf 3260741)))))) (node (node (node (node (node (lf 90117) (lf 3260743) (lf 1071978769453793374) (lf 90117)) (node (lf 10805829783) (lf 864776894657396764) (lf 10805829783) (lf 10805829783)) (node (lf 11732417495893667069982) (lf 136352327729216) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 1859747) (lf 6493929535256949604372) (lf 1859747) (lf 1859747))) (node (node (lf 9740205152083120300038) (lf 3416479) (lf 9740205152083120300038) (lf 9740205152083120300038)) (node (lf 125355869642914) (lf 1008900880973791272) (lf 125355869642914) (lf 125355869642914)) (node (lf 15369576645) (lf 972854493581082636) (lf 15369576645) (lf 15369576645)) (node (lf 1941613) (lf 7231916392896497319958) (lf 1941613) (lf 1941613))) (node (node (lf 10805715085) (lf 900814488306286603) (lf 10805715085) (lf 10805715085)) (node (lf 130303739125901) (lf 1008900880973856812) (lf 130303739125901) (lf 130303739125901)) (node (lf 909391) (lf 1044923083607244808) (lf 909391) (lf 909391)) (node (lf 1153058410315055288) (lf 7231916398394055458848) (lf 1153058410315055288) (lf 1153058410315055288))) (node (node (lf 14564139169) (lf 1008911878707740736) (lf 14564139169) (lf 14564139169)) (node (lf 11363716796102272647188) (lf 704564) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 52232909840411) (lf 5682272791614206427148) (lf 52232909840411) (lf 52232909840411)) (node (lf 3391773) (lf 882806693175001126) (lf 3391773) (lf 3391773)))) (node (node (node (lf 1335429) (lf 3359063) (lf 1044957172494745668) (lf 1335429)) (node (lf 10625756967207516225552) (lf 837755296490618908) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 175926223028256) (lf 136352864600136) (lf 175926223028256) (lf 175926223028256)) (node (lf 1062975421309026468) (lf 6125057704176870785044) (lf 1062975421309026468) (lf 1062975421309026468))) (node (node (lf 42334217805837) (lf 774704907143184412) (lf 42334217805837) (lf 42334217805837)) (node (lf 127005875298467) (lf 426024) (lf 127005875298467) (lf 127005875298467)) (node (lf 1035941177416278150) (lf 891809491497566256) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 131407076245678) (lf 8781505945485701529622) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 10403111059) (lf 100064886702132) (lf 10403111059) (lf 10403111059)) (node (lf 3154468903) (lf 900814488574951468) (lf 3154468903) (lf 3154468903)) (node (lf 6510190665) (lf 7010555456314998652936) (lf 6510190665) (lf 6510190665)) (node (lf 141303889002688) (lf 8191237162221244547104) (lf 141303889002688) (lf 141303889002688))) (node (node (lf 120407194837147) (lf 13422878792) (lf 120407194837147) (lf 120407194837147)) (node (lf 105015642841255) (lf 864791189114060854) (lf 105015642841255) (lf 105015642841255)) (node (lf 6510321741) (lf 7305604284502109274124) (lf 6510321741) (lf 6510321741)) (node (lf 3408169) (lf 891813892698193962) (lf 3408169) (lf 3408169)))) (node (node (node (lf 2483101701) (lf 3342687) (lf 2483101701) (lf 2483101701)) (node (lf 8265006124671624773776) (lf 7379562406379015110684) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 141300197695649) (lf 1026943867054456918) (lf 141300197695649) (lf 141300197695649)) (node (lf 131407143526599) (lf 8191210134026410508308) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 385035) (lf 9060122664) (lf 385035) (lf 385035)) (node (lf 10994520702001000833034) (lf 105558217064488) (lf 10994520702001000833034) (lf 10994520702001000833034)) (node (lf 110514274869385) (lf 7969624018563054534664) (lf 110514274869385) (lf 110514274869385)) (node (lf 2023603) (lf 7969714100451206758426) (lf 2023603) (lf 2023603))) (node (node (lf 1220741) (lf 136347495333895) (lf 1220741) (lf 1220741)) (node (lf 1450033) (lf 8412724198492798189612) (lf 1450033) (lf 1450033)) (node (lf 14564237461) (lf 7305766411889671651336) (lf 14564237461) (lf 14564237461)) (node (lf 3293449) (lf 7305658340891777351716) (lf 3293449) (lf 3293449))) (node (node (lf 18143888187405) (lf 1106006) (lf 18143888187405) (lf 18143888187405)) (node (lf 16711688377) (lf 125356540198966) (lf 16711688377) (lf 16711688377)) (node (lf 122610177917086) (lf 6272640659568023879692) (lf 122610177917086) (lf 122610177917086)) (node (lf 3260721) (lf 7305793455477668479024) (lf 3260721) (lf 3260721)))) (node (node (node (lf 13221798021) (lf 3539313) (lf 13221798021) (lf 13221798021)) (node (lf 29139809902627) (lf 8412697168098940895260) (lf 29139809902627) (lf 29139809902627)) (node (lf 13624729795) (lf 136354475212896) (lf 13624729795) (lf 13624729795)) (node (lf 136904835899593) (lf 6493974572352735019030) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 1433759) (lf 125351036780551) (lf 1433759) (lf 1433759)) (node (lf 26941055082509) (lf 1008926169741606952) (lf 26941055082509) (lf 26941055082509)) (node (lf 12175256455500754599946) (lf 828744803935240200) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 16712130743) (lf 8191210137324945391642) (lf 16712130743) (lf 16712130743))) (node (node (lf 10134659209) (lf 1026920779659116598) (lf 10134659209) (lf 10134659209)) (node (lf 105564995960976) (lf 1035933474257109044) (lf 105564995960976) (lf 105564995960976)) (node (lf 66526963769417) (lf 5534689831825006821388) (lf 66526963769417) (lf 66526963769417)) (node (lf 3227925) (lf 127555698196516) (lf 3227925) (lf 3227925))) (node (node (lf 846764701413228692) (lf 15033171979) (lf 846764701413228692) (lf 846764701413228692)) (node (lf 855787295844155546) (lf 136351925076026) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 1153045214564909216) (lf 909828289194442764) (lf 1153045214564909216) (lf 1153045214564909216)) (node (lf 3350935) (lf 909834889216999492) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 155655) (lf 3162443) (lf 7969885257028256448574) (lf 155655)) (node (lf 12819095707) (lf 1026906483658653724) (lf 12819095707) (lf 12819095707)) (node (lf 106115691372703) (lf 13422395464) (lf 106115691372703) (lf 106115691372703)) (node (lf 13134604253569890156580) (lf 6272586620770541846548) (lf 13134604253569890156580) (lf 13134604253569890156580))) (node (node (lf 900799099506311300) (lf 3539325) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 125355869642884) (lf 11543085096) (lf 125355869642884) (lf 125355869642884)) (node (lf 1630279) (lf 909811795379175450) (lf 1630279) (lf 1630279)) (node (lf 7315693645) (lf 8191147084731138834454) (lf 7315693645) (lf 7315693645))) (node (node (lf 11879587985) (lf 981879282806915083) (lf 11879587985) (lf 11879587985)) (node (lf 130303739076749) (lf 11543150636) (lf 130303739076749) (lf 130303739076749)) (node (lf 6375989319) (lf 7010501413119470108680) (lf 6375989319) (lf 6375989319)) (node (lf 1007675) (lf 855785095008075808) (lf 1007675) (lf 1007675))) (node (node (lf 972878685320429716) (lf 12885426187) (lf 972878685320429716) (lf 972878685320429716)) (node (lf 11437512784544503578662) (lf 1026943867054456884) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 104576584816600607743361050) (lf 6493929530858903093260) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 3178785) (lf 999900283486847014) (lf 3178785) (lf 3178785)))) (node (node (node (lf 1335431) (lf 3277145) (lf 1044957172628963398) (lf 1335431)) (node (lf 123705863954589) (lf 1026906483658752028) (lf 123705863954589) (lf 123705863954589)) (node (lf 106115691421881) (lf 1008926169741606988) (lf 106115691421881) (lf 106115691421881)) (node (lf 61029808136231) (lf 6494001592850987663380) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 95117487743109) (lf 819740903416971292) (lf 95117487743109) (lf 95117487743109)) (node (lf 1035927981531652230) (lf 100061329932328) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 48933166964805) (lf 118759604789336) (lf 48933166964805) (lf 48933166964805)) (node (lf 202317522370608) (lf 1044943975268007958) (lf 202317522370608) (lf 202317522370608))) (node (node (lf 14161240211) (lf 109955995041803) (lf 14161240211) (lf 14161240211)) (node (lf 7449468967) (lf 109962706092076) (lf 7449468967) (lf 7449468967)) (node (lf 12396644405983100600336) (lf 7969786148149640167432) (lf 12396644405983100600336) (lf 12396644405983100600336)) (node (lf 3227907) (lf 1044943975939096608) (lf 3227907) (lf 3227907))) (node (node (lf 120407194820755) (lf 119856096297036) (lf 120407194820755) (lf 120407194820755)) (node (lf 135802505322663) (lf 8265042165009354391606) (lf 135802505322663) (lf 135802505322663)) (node (lf 53332690034775) (lf 6493974566855176880140) (lf 53332690034775) (lf 53332690034775)) (node (lf 3162411) (lf 855785096081817648) (lf 3162411) (lf 3162411)))) (node (node (node (lf 4630618117) (lf 3375461) (lf 4630618117) (lf 4630618117)) (node (lf 2886000675) (lf 900805692481929244) (lf 2886000675) (lf 2886000675)) (node (lf 9445602264933595545760) (lf 15435874390) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 135805726941351) (lf 7969885233938512265236) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 81605370723245044590002182) (lf 100059182333963) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 102815948431523) (lf 1116998268757737512) (lf 102815948431523) (lf 102815948431523)) (node (lf 128107668906181) (lf 6051198663690790535176) (lf 128107668906181) (lf 128107668906181)) (node (lf 135255098540210) (lf 7969732114849716273178) (lf 135255098540210) (lf 135255098540210))) (node (node (lf 47832447049751) (lf 425995) (lf 47832447049751) (lf 47832447049751)) (node (lf 4362477615) (lf 9150611975841031946284) (lf 4362477615) (lf 4362477615)) (node (lf 14094467220) (lf 7305793433487435923464) (lf 14094467220) (lf 14094467220)) (node (lf 3244301) (lf 828759099465662500) (lf 3244301) (lf 3244301))) (node (node (lf 10477894764999764770828) (lf 1008926172627337306) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 11585104751532957909034) (lf 900822185156345914) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 53332690018337) (lf 7010528436916257636364) (lf 53332690018337) (lf 53332690018337)) (node (lf 3424565) (lf 1044943977012838448) (lf 3424565) (lf 3424565)))) (node (node (node (lf 188423) (lf 3252619) (lf 188423) (lf 188423)) (node (lf 55528357437477) (lf 123155772080156) (lf 55528357437477) (lf 55528357437477)) (node (lf 15235375299) (lf 792708309060026376) (lf 15235375299) (lf 15235375299)) (node (lf 136355080077512) (lf 1044923084546768918) (lf 136355080077512) (lf 136355080077512))) (node (node (lf 1187857) (lf 126453166161960) (lf 1187857) (lf 1187857)) (node (lf 90673421184014633310388236) (lf 15033172008) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 981897982089117834) (lf 6125012661583527231496) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 1693419988264583256) (lf 6493992592248802672672) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 12416458903) (lf 12214919222) (lf 12416458903) (lf 12416458903)) (node (lf 3959857203) (lf 109956934729780) (lf 3959857203) (lf 3959857203)) (node (lf 15101272265) (lf 6124985642184786214924) (lf 15101272265) (lf 15101272265)) (node (lf 3211543) (lf 1044943976207532068) (lf 3211543) (lf 3211543))) (node (node (lf 1302559) (lf 1117018059967332363) (lf 1302559) (lf 1302559)) (node (lf 12685107373) (lf 981890277923455040) (lf 12685107373) (lf 12685107373)) (node (lf 6913040483) (lf 8191210129628363997196) (lf 6913040483) (lf 6913040483)) (node (lf 3473729) (lf 909835988728627270) (lf 3473729) (lf 3473729))))) (node (node (node (node (lf 548875) (lf 3457357) (lf 8781623061066245931070) (lf 548875)) (node (lf 14966841503) (lf 7379472334386467536924) (lf 14966841503) (lf 14966841503)) (node (lf 864796144299327662) (lf 13422477384) (lf 864796144299327662) (lf 864796144299327662)) (node (lf 125909316706469) (lf 7969687075554907602964) (lf 125909316706469) (lf 125909316706469))) (node (node (lf 352267) (lf 100064618266635) (lf 352267) (lf 352267)) (node (lf 56628540153895) (lf 109955995041832) (lf 56628540153895) (lf 56628540153895)) (node (lf 98531217821735768226848774) (lf 792723702625468452) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 1941677) (lf 891813891356016662) (lf 1941677) (lf 1941677))) (node (node (lf 1812111379) (lf 1026915279751708679) (lf 1812111379) (lf 1812111379)) (node (lf 8707709976289488486540) (lf 837764093791649836) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 14966972619) (lf 6494001586253917896712) (lf 14966972619) (lf 14966972619)) (node (lf 1711434936395595868) (lf 999900283084193824) (lf 1711434936395595868) (lf 1711434936395595868))) (node (node (lf 1269787) (lf 109956934729739) (lf 1269787) (lf 1269787)) (node (lf 101717107957927) (lf 1117018059967332404) (lf 101717107957927) (lf 101717107957927)) (node (lf 120410684874907) (lf 7453160222693544607756) (lf 120410684874907) (lf 120410684874907)) (node (lf 3326241) (lf 1044939578295173158) (lf 3326241) (lf 3326241)))) (node (node (node (lf 1597579) (lf 3391835) (lf 1071984269562069086) (lf 1597579)) (node (lf 12953329821) (lf 8043600157037493141532) (lf 12953329821) (lf 12953329821)) (node (lf 141300197744825) (lf 1026943867054456908) (lf 141300197744825) (lf 141300197744825)) (node (lf 128108608643271) (lf 7231916391796985692180) (lf 128108608643271) (lf 128108608643271))) (node (node (lf 702640716170477700) (lf 981870490002604060) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 26940786663433) (lf 12214255656) (lf 26940786663433) (lf 26940786663433)) (node (lf 48933166964745) (lf 5460866824533992112136) (lf 48933166964745) (lf 48933166964745)) (node (lf 1007715) (lf 1044953870872805398) (lf 1007715) (lf 1007715))) (node (node (lf 10182836931262867980292) (lf 5771788299) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 12819243183) (lf 1026915279751970860) (lf 12819243183) (lf 12819243183)) (node (lf 1794259) (lf 855785093397463048) (lf 1794259) (lf 1794259)) (node (lf 3350935) (lf 1044953871543894048) (lf 3350935) (lf 3350935))) (node (node (lf 8043618172539944263818) (lf 126452897726540) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 9076653869361651925158) (lf 1008906378532274230) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 12913153249393488019486) (lf 7969714092754625363980) (lf 12913153249393488019486) (lf 12913153249393488019486)) (node (lf 3375405) (lf 972878686393663536) (lf 3375405) (lf 3375405)))) (node (node (node (lf 10000343173) (lf 3539301) (lf 10000343173) (lf 10000343173)) (node (lf 15235063971) (lf 85767678951452) (lf 15235063971) (lf 15235063971)) (node (lf 1597507) (lf 123159932829786) (lf 1597507) (lf 1597507)) (node (lf 9076870068535266394278) (lf 8191327227616722354196) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 1433745) (lf 109960223064104) (lf 1433745) (lf 1433745)) (node (lf 12550791339) (lf 119852807847976) (lf 12550791339) (lf 12550791339)) (node (lf 972888033719779464) (lf 7231790284410349322248) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 2023543) (lf 828753601236353050) (lf 2023543) (lf 2023543))) (node (node (lf 10256777044239291965446) (lf 864791193073483830) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 4362477609) (lf 100060658843700) (lf 4362477609) (lf 4362477609)) (node (lf 48934106488855) (lf 7453376393276635529224) (lf 48934106488855) (lf 48934106488855)) (node (lf 3162383) (lf 7453277329477995986980) (lf 3162383) (lf 3162383))) (node (node (lf 10478164982626875768844) (lf 14630838362) (lf 10478164982626875768844) (lf 10478164982626875768844)) (node (lf 105016045559963) (lf 1026922976333365306) (lf 105016045559963) (lf 105016045559963)) (node (lf 6510288929) (lf 7010555458514021908492) (lf 6510288929) (lf 6510288929)) (node (lf 3522871) (lf 8781623053369664536624) (lf 3522871) (lf 3522871)))) (node (node (node (lf 1237127) (lf 3449251) (lf 1237127) (lf 1237127)) (node (lf 29140078338053) (lf 136349911810076) (lf 29140078338053) (lf 29140078338053)) (node (lf 55530505150531) (lf 666609718516678668) (lf 55530505150531) (lf 55530505150531)) (node (lf 16040878283) (lf 6494001593950499291158) (lf 16040878283) (lf 16040878283))) (node (node (lf 139277) (lf 327691) (lf 139277) (lf 139277)) (node (lf 97318390292645) (lf 15435874344) (lf 97318390292645) (lf 97318390292645)) (node (lf 6241755205) (lf 7305604282303086018568) (lf 6241755205) (lf 6241755205)) (node (lf 141303956300009) (lf 7453223284083444187168) (lf 141303956300009) (lf 141303956300009))) (node (node (lf 14564139159) (lf 1026922976333217803) (lf 14564139159) (lf 14564139159)) (node (lf 12282388643) (lf 123151745384500) (lf 12282388643) (lf 12282388643)) (node (lf 1777865) (lf 7010429357724455305228) (lf 1777865) (lf 1777865)) (node (lf 3326231) (lf 828759099599880230) (lf 3326231) (lf 3326231))) (node (node (lf 6375612447) (lf 15435874315) (lf 6375612447) (lf 6375612447)) (node (lf 12684992669) (lf 8265123235300205346880) (lf 12684992669) (lf 12684992669)) (node (lf 15504023779) (lf 1044943974596919308) (lf 15504023779) (lf 15504023779)) (node (lf 3178821) (lf 1071965575314260038) (lf 3178821) (lf 3178821))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3211601) (lf 1044943978355015748) (lf 77978150488493595035746308)) (node (lf 10625612834976808796176) (lf 8412490002516081475612) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 860289795624386718) (lf 9150593976835685220424) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 130307497435301) (lf 7231844334202947633172) (lf 130307497435301) (lf 130307497435301))) (node (node (lf 1400971) (lf 123154362793995) (lf 1400971) (lf 1400971)) (node (lf 88859811120682653817520134) (lf 123151745187880) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 127007486189767) (lf 101166210834470) (lf 127007486189767) (lf 127007486189767)) (node (lf 7449927727) (lf 1071957876451164182) (lf 7449927727) (lf 7449927727))) (node (node (lf 10134659219) (lf 1116987273641295883) (lf 10134659219) (lf 10134659219)) (node (lf 3288719403) (lf 8265006130714777223212) (lf 3288719403) (lf 3288719403)) (node (lf 16040845519) (lf 1044926382142177288) (lf 16040845519) (lf 16040845519)) (node (lf 17181802684) (lf 7969849211738563002400) (lf 17181802684) (lf 17181802684))) (node (node (lf 85232590831888008332066826) (lf 1035937874518523976) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 135802505339063) (lf 8264979114614571089974) (lf 135802505339063) (lf 135802505339063)) (node (lf 120410617757850) (lf 6272586616372495335436) (lf 120410617757850) (lf 120410617757850)) (node (lf 3211559) (lf 1044957170481479718) (lf 3211559) (lf 3211559)))) (node (node (node (lf 7158066364012550996100) (lf 3211615) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 123708011454621) (lf 837755297698627612) (lf 123708011454621) (lf 123708011454621)) (node (lf 106115557171361) (lf 15301640268) (lf 106115557171361) (lf 106115557171361)) (node (lf 131407277777063) (lf 891813891221798932) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 253969) (lf 10470088732) (lf 253969) (lf 253969)) (node (lf 1333091880732491784) (lf 1008908577555300392) (lf 1333091880732491784) (lf 1333091880732491784)) (node (lf 5973286921) (lf 6272523563778688778248) (lf 5973286921) (lf 5973286921)) (node (lf 679987) (lf 6272613645666841002010) (lf 679987) (lf 679987))) (node (node (lf 1220755) (lf 125353386082356) (lf 1220755) (lf 1220755)) (node (lf 16040452267) (lf 1026915279752052780) (lf 16040452267) (lf 16040452267)) (node (lf 14698569875) (lf 972878683709308936) (lf 14698569875) (lf 14698569875)) (node (lf 3178761) (lf 6494001601647080685604) (lf 3178761) (lf 3178761))) (node (node (lf 18143888236565) (lf 622603) (lf 18143888236565) (lf 18143888236565)) (node (lf 9076653868811560468630) (lf 8412724203990356328502) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1008928926708908190) (lf 828752500785184780) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3506477) (lf 7305766433879904206896) (lf 3506477) (lf 3506477)))) (node (node (node (lf 11074117765) (lf 3408241) (lf 11074117765) (lf 11074117765)) (node (lf 12013887651) (lf 1026906483659030556) (lf 12013887651) (lf 12013887651)) (node (lf 13356277955) (lf 8486529217773582450784) (lf 13356277955) (lf 13356277955)) (node (lf 9076870067985174806694) (lf 6272586621870053474326) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 1695883) (lf 119856096297000) (lf 1695883) (lf 1695883)) (node (lf 26941055131685) (lf 622632) (lf 26941055131685) (lf 26941055131685)) (node (lf 1044953874296242312) (lf 5682272789415183171592) (lf 1044953874296242312) (lf 1044953874296242312)) (node (lf 7986798679) (lf 891813891624452122) (lf 7986798679) (lf 7986798679))) (node (node (lf 12282224791) (lf 100064618528822) (lf 12282224791) (lf 12282224791)) (node (lf 864788446912544912) (lf 102259682132020) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 1777753) (lf 8191327221019652587528) (lf 1777753) (lf 1777753)) (node (lf 3293455) (lf 855785095276511268) (lf 3293455) (lf 3293455))) (node (node (lf 86322065875085) (lf 1035951068658057312) (lf 86322065875085) (lf 86322065875085)) (node (lf 105015911211163) (lf 119859250413626) (lf 105015911211163) (lf 105015911211163)) (node (lf 141302345490593) (lf 1044931879968833548) (lf 141302345490593) (lf 141302345490593)) (node (lf 3473723) (lf 999903583229689918) (lf 3473723) (lf 3473723)))) (node (node (node (lf 40134926016521) (lf 3187075) (lf 40134926016521) (lf 40134926016521)) (node (lf 88255274378863047984037892) (lf 864785690750451752) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 11953940559313576148996) (lf 792710508485935116) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 130857723248810) (lf 8191102048734865047574) (lf 130857723248810) (lf 130857723248810))) (node (node (lf 3288604689) (lf 819749693805658123) (lf 3288604689) (lf 3288604689)) (node (lf 103915460059301) (lf 900814488306352172) (lf 103915460059301) (lf 103915460059301)) (node (lf 1695823) (lf 6493974564656153624584) (lf 1695823) (lf 1695823)) (node (lf 141303956185273) (lf 7305658338692754096160) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 14563844233) (lf 900825487650652224) (lf 14563844233) (lf 14563844233)) (node (lf 837769598262853778) (lf 622644) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 16711950553) (lf 7969660049559096819724) (lf 16711950553) (lf 16711950553)) (node (lf 3277083) (lf 7969786164642314584102) (lf 3277083) (lf 3277083))) (node (node (lf 4228112407) (lf 774704900767809564) (lf 4228112407) (lf 4228112407)) (node (lf 35738356244527) (lf 123158187999296) (lf 35738356244527) (lf 35738356244527)) (node (lf 1892579) (lf 1044953870201716748) (lf 1892579) (lf 1892579)) (node (lf 3342661) (lf 999917876880851032) (lf 3342661) (lf 3342661)))))) (node (node (node (node (node (lf 155653) (lf 3293511) (lf 130857454469230) (lf 155653)) (node (lf 12819112095) (lf 85767007567900) (lf 12819112095) (lf 12819112095)) (node (lf 106115691405495) (lf 981894675969966152) (lf 106115691405495) (lf 106115691405495)) (node (lf 1876069) (lf 7305586274501646270484) (lf 1876069) (lf 1876069))) (node (node (lf 9731907717) (lf 3441021) (lf 9731907717) (lf 9731907717)) (node (lf 1026915284114751620) (lf 1026915279751708712) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 13490495621) (lf 1071933685383413772) (lf 13490495621) (lf 13490495621)) (node (lf 893029) (lf 7305703369191469744150) (lf 893029) (lf 893029))) (node (node (lf 11879456909) (lf 94563100622859) (lf 11879456909) (lf 11879456909)) (node (lf 97318390243469) (lf 1026915279751774252) (lf 97318390243469) (lf 97318390243469)) (node (lf 5302214727) (lf 6272631650169745866760) (lf 5302214727) (lf 5302214727)) (node (lf 1121531562716496056) (lf 7305703374689027883040) (lf 1121531562716496056) (lf 1121531562716496056))) (node (node (lf 14564139145) (lf 1008911876090232843) (lf 14564139145) (lf 14564139145)) (node (lf 1387172460461588500) (lf 1008926169741606964) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 104576584825608357357961290) (lf 5903633720499123699724) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 3440925) (lf 891813892429758502) (lf 3440925) (lf 3440925)))) (node (node (node (lf 1597573) (lf 3490135) (lf 8191327255104513048646) (lf 1597573)) (node (lf 10625756967207516209168) (lf 864776894657495068) (lf 10625756967207516209168) (lf 10625756967207516209168)) (node (lf 1441187619047604256) (lf 119852807929932) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 1062977070777794724) (lf 6493992585651732906004) (lf 1062977070777794724) (lf 1062977070777794724))) (node (node (lf 80999653353768227677749252) (lf 85770967089180) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 819750800901554310) (lf 837769590141796392) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 1035941177349128326) (lf 972874284790382640) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 909421) (lf 7453367393773962166294) (lf 909421) (lf 909421))) (node (node (lf 12013723795) (lf 102263909990452) (lf 12013723795) (lf 12013723795)) (node (lf 4228243499) (lf 900814489246040108) (lf 4228243499) (lf 4228243499)) (node (lf 630857) (lf 7231916385199915925512) (lf 630857) (lf 630857)) (node (lf 3162371) (lf 8781532972581023940640) (lf 3162371) (lf 3162371))) (node (node (lf 102814874558611) (lf 13422362635) (lf 102814874558611) (lf 102814874558611)) (node (lf 105015642841239) (lf 8412580088802280210486) (lf 105015642841239) (lf 105015642841239)) (node (lf 6510321693) (lf 7453178237092054122508) (lf 6510321693) (lf 6510321693)) (node (lf 3424553) (lf 999900283755282474) (lf 3424553) (lf 3424553)))) (node (node (node (lf 4630585349) (lf 3440993) (lf 4630585349) (lf 4630585349)) (node (lf 1335331) (lf 864776895462899740) (lf 1335331) (lf 1335331)) (node (lf 141300197630113) (lf 1117015860944044118) (lf 141300197630113) (lf 141300197630113)) (node (lf 131407143526567) (lf 7305793440084505690132) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 385055) (lf 3489988619) (lf 385055) (lf 385055)) (node (lf 10994520702000933650442) (lf 105558888153128) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 128107668906183) (lf 5534689829625983565832) (lf 128107668906183) (lf 128107668906183)) (node (lf 1859795) (lf 6125057707475405668378) (lf 1859795) (lf 1859795))) (node (node (lf 10537312389) (lf 136348502523956) (lf 10537312389) (lf 10537312389)) (node (lf 26941189365801) (lf 8486511174787770613804) (lf 26941189365801) (lf 26941189365801)) (node (lf 14497235140) (lf 7969849198544423469064) (lf 14497235140) (lf 14497235140)) (node (lf 3326217) (lf 7969741127546529169444) (lf 3326217) (lf 3326217))) (node (node (lf 51129505521685) (lf 704523) (lf 51129505521685) (lf 51129505521685)) (node (lf 136352328261814) (lf 126456051843126) (lf 136352328261814) (lf 136352328261814)) (node (lf 1843297) (lf 828753600296828940) (lf 1843297) (lf 1843297)) (node (lf 3309873) (lf 7969876242132420296752) (lf 3309873) (lf 3309873)))) (node (node (node (lf 7231862348606289805445) (lf 3359091) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 55528894275619) (lf 119857237147676) (lf 55528894275619) (lf 55528894275619)) (node (lf 14161600707) (lf 126459138850916) (lf 14161600707) (lf 14161600707)) (node (lf 136355080093924) (lf 828750302432985110) (lf 136355080093924) (lf 136355080093924))) (node (node (lf 1695903) (lf 125353386082344) (lf 1695903) (lf 1695903)) (node (lf 59926403915789) (lf 14630469672) (lf 59926403915789) (lf 59926403915789)) (node (lf 13893198019) (lf 7305586267904576503816) (lf 13893198019) (lf 13893198019)) (node (lf 16577781943) (lf 7969885237237047148570) (lf 16577781943) (lf 16577781943))) (node (node (lf 12416376981) (lf 1026920777309929483) (lf 12416376981) (lf 12416376981)) (node (lf 105564995944592) (lf 1116998268757737524) (lf 105564995944592) (lf 105564995944592)) (node (lf 1549291054346977352) (lf 5682263784414951669772) (lf 1549291054346977352) (lf 1549291054346977352)) (node (lf 3277077) (lf 8191210142822503530532) (lf 3277077) (lf 3277077))) (node (node (lf 846764701413228684) (lf 1035953267681312868) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 846779546229620890) (lf 900825483691229248) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 140752589668512) (lf 972878683977744396) (lf 140752589668512) (lf 140752589668512)) (node (lf 3375425) (lf 972885284000301124) (lf 3375425) (lf 3375425))))) (node (node (node (node (lf 548871) (lf 3195211) (lf 8191246185913173721150) (lf 548871)) (node (lf 14966579355) (lf 1035913683047612444) (lf 14966579355) (lf 14966579355)) (node (lf 105015911309487) (lf 1008916274136924232) (lf 105015911309487) (lf 105015911309487)) (node (lf 107598678076771388835266596) (lf 828747003763834900) (lf 107598678076771388835266596) (lf 107598678076771388835266596))) (node (node (lf 1138699) (lf 3383707) (lf 1138699) (lf 1138699)) (node (lf 1368103) (lf 100059182432296) (lf 1368103) (lf 1368103)) (node (lf 56630687899719) (lf 891800695404544032) (lf 56630687899719) (lf 56630687899719)) (node (lf 7315693613) (lf 1044931880639922198) (lf 7315693613) (lf 7315693613))) (node (node (lf 792721505079361672) (lf 981879286095626284) (lf 792721505079361672) (lf 792721505079361672)) (node (lf 6936768500368374268044) (lf 8412535047308448284716) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 7449731143) (lf 7305649318299359805448) (lf 7449731143) (lf 7449731143)) (node (lf 1007725) (lf 891813892027105312) (lf 1007725) (lf 1007725))) (node (node (lf 972878684649324680) (lf 109956263641095) (lf 972878684649324680) (lf 972878684649324680)) (node (lf 11437512784544503578646) (lf 1117015860944044084) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 122610245066955) (lf 828744804203675660) (lf 122610245066955) (lf 122610245066955)) (node (lf 3211553) (lf 127555698212902) (lf 3211553) (lf 3211553)))) (node (node (node (lf 1597575) (lf 3293529) (lf 8781650087062056714310) (lf 1597575)) (node (lf 12953329823) (lf 1116978477548339228) (lf 12953329823) (lf 12953329823)) (node (lf 106115691421857) (lf 1026940568519524428) (lf 106115691421857) (lf 106115691421857)) (node (lf 13208400242012121219142) (lf 828753600833699860) (lf 13208400242012121219142) (lf 13208400242012121219142))) (node (node (lf 95118293082253) (lf 837755301926486044) (lf 95118293082253) (lf 95118293082253)) (node (lf 8486322024707295297670) (lf 1008906378532012072) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 40136939708425) (lf 118759604838488) (lf 40136939708425) (lf 40136939708425)) (node (lf 1007735) (lf 8781541974282720559126) (lf 1007735) (lf 1007735))) (node (node (lf 7748434236364146507923) (lf 5100699659) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 7449600047) (lf 94563771973676) (lf 7449600047) (lf 7449600047)) (node (lf 1728595) (lf 8191147077034557440008) (lf 1728595) (lf 1728595)) (node (lf 3260675) (lf 8781541979780278698016) (lf 3260675) (lf 3260675))) (node (node (lf 120409073868947) (lf 123154631229516) (lf 120409073868947) (lf 120409073868947)) (node (lf 135802505322647) (lf 109963377180726) (lf 135802505322647) (lf 135802505322647)) (node (lf 53332690001951) (lf 828750301761896460) (lf 53332690001951) (lf 53332690001951)) (node (lf 3195179) (lf 882806693846089776) (lf 3195179) (lf 3195179)))) (node (node (node (lf 2483200005) (lf 3391845) (lf 2483200005) (lf 2483200005)) (node (lf 11208532131) (lf 8043681221830785957916) (lf 11208532131) (lf 11208532131)) (node (lf 9445602264933595480224) (lf 16643981398) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 131407143297191) (lf 8191246162823429537812) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 1187979) (lf 100064886702120) (lf 1187979) (lf 1187979)) (node (lf 11611234467) (lf 12885426216) (lf 11611234467) (lf 11611234467)) (node (lf 119310502109321) (lf 6124985639985762959368) (lf 119310502109321) (lf 119310502109321)) (node (lf 991349) (lf 8191093043734633545754) (lf 991349) (lf 991349))) (node (node (lf 10256632915856606773254) (lf 1138740) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 35737416605737) (lf 125355869110316) (lf 35737416605737) (lf 35737416605737)) (node (lf 14497120404) (lf 7969876220142187741192) (lf 14497120404) (lf 14497120404)) (node (lf 3260685) (lf 7010555471708161441828) (lf 3260685) (lf 3260685))) (node (node (lf 10478164982626875818004) (lf 1026940568519524363) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 11585104751532957909018) (lf 109963645616186) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 6510338081) (lf 7305676342096147333132) (lf 6510338081) (lf 6510338081)) (node (lf 3473717) (lf 8781541988576371720240) (lf 3473717) (lf 3473717)))) (node (node (node (lf 319495) (lf 3375481) (lf 319495) (lf 319495)) (node (lf 29139809902597) (lf 8486529180390187106332) (lf 29139809902597) (lf 29139809902597)) (node (lf 8338874188302428700867) (lf 792708309462679560) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 16040960227) (lf 6125057705276382412822) (lf 16040960227) (lf 16040960227))) (node (node (lf 1140957193) (lf 136348502523944) (lf 1140957193) (lf 1140957193)) (node (lf 11068532859376786292748) (lf 1035953265466703912) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 5167996997) (lf 6272586614173472079880) (lf 5167996997) (lf 5167996997)) (node (lf 206716307161204) (lf 828752502127362080) (lf 206716307161204) (lf 206716307161204))) (node (node (lf 14563942551) (lf 102263910219834) (lf 14563942551) (lf 14563942551)) (node (lf 3557187603) (lf 1008916274136809524) (lf 3557187603) (lf 3557187603)) (node (lf 16711950553) (lf 6272559594774731063308) (lf 16711950553) (lf 16711950553)) (node (lf 3227927) (lf 8191327236412815376420) (lf 3227927) (lf 3227927))) (node (node (lf 2214846491) (lf 15301927012) (lf 2214846491) (lf 2214846491)) (node (lf 12685107357) (lf 1008911876090331200) (lf 12685107357) (lf 12685107357)) (node (lf 6778806339) (lf 7969876222341210996748) (lf 6778806339) (lf 6778806339)) (node (lf 3506497) (lf 972886383511928902) (lf 3506497) (lf 3506497))))) (node (node (node (node (lf 286739) (lf 3490125) (lf 1071984267414585406) (lf 286739)) (node (lf 1318945) (lf 774704902915325980) (lf 1318945) (lf 1318945)) (node (lf 864796144299327646) (lf 8265123239698251857992) (lf 864796144299327646) (lf 864796144299327646)) (node (lf 130307766132933) (lf 6272613642368306118676) (lf 130307766132933) (lf 130307766132933))) (node (node (lf 614411) (lf 102263641554955) (lf 614411) (lf 614411)) (node (lf 56628540203047) (lf 5100699688) (lf 56628540203047) (lf 56628540203047)) (node (lf 98531217821735768159698950) (lf 101166076616740) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 15906676909) (lf 972878684648833046) (lf 15906676909) (lf 15906676909))) (node (node (lf 3422724115) (lf 1026915279751708683) (lf 3422724115) (lf 3422724115)) (node (lf 8707709974640019669132) (lf 102266124582956) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 16040714443) (lf 828753600028393480) (lf 16040714443) (lf 16040714443)) (node (lf 2105581) (lf 127555698163744) (lf 2105581) (lf 2105581))) (node (node (lf 50031738724379) (lf 1008916276754251848) (lf 50031738724379) (lf 50031738724379)) (node (lf 101717107957911) (lf 15301640244) (lf 101717107957911) (lf 101717107957911)) (node (lf 122060489244874) (lf 8781325796003048243212) (lf 122060489244874) (lf 122060489244874)) (node (lf 3195173) (lf 7969885243834116915238) (lf 3195173) (lf 3195173)))) (node (node (node (lf 1335443) (lf 3440987) (lf 1335443) (lf 1335443)) (node (lf 15100813469) (lf 8264961085922410414108) (lf 15100813469) (lf 15100813469)) (node (lf 106115691323553) (lf 1117015860944044108) (lf 106115691323553) (lf 106115691323553)) (node (lf 128108608643239) (lf 7305703368091958116372) (lf 128108608643239) (lf 128108608643239))) (node (node (lf 774698310208405636) (lf 1026906486007955484) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 26940786647049) (lf 864793387331960872) (lf 26940786647049) (lf 26940786647049)) (node (lf 5973286981) (lf 5682227753418909384712) (lf 5973286981) (lf 5973286981)) (node (lf 1007667) (lf 8781623039076013375510) (lf 1007667) (lf 1007667))) (node (node (lf 1243008891726479364) (lf 119852807651339) (lf 1243008891726479364) (lf 1243008891726479364)) (node (lf 16040468655) (lf 1116987273641558060) (lf 16040468655) (lf 16040468655)) (node (lf 1728707) (lf 882806691161735176) (lf 1728707) (lf 1728707)) (node (lf 3449251) (lf 8781623044573571514400) (lf 3449251) (lf 3449251))) (node (node (lf 8043618171440365453450) (lf 136348502523980) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 9076653869361651925142) (lf 1026920777310191670) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 123710025195727) (lf 8191075021639542636556) (lf 123710025195727) (lf 123710025195727)) (node (lf 3391789) (lf 999900284157935664) (lf 3391789) (lf 3391789)))) (node (node (node (lf 11074084997) (lf 3457383) (lf 11074084997) (lf 11074084997)) (node (lf 11476983971) (lf 1008892084881031196) (lf 11476983971) (lf 11476983971)) (node (lf 4765294659) (lf 125358956118106) (lf 4765294659) (lf 4765294659)) (node (lf 8781695141208057757862) (lf 1044953870738587668) (lf 8781695141208057757862) (lf 8781695141208057757862))) (node (node (lf 1695889) (lf 9060319272) (lf 1695889) (lf 1695889)) (node (lf 12550758563) (lf 123151745384488) (lf 12550758563) (lf 12550758563)) (node (lf 1044945627757707400) (lf 7305577260705321746440) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 8121147495) (lf 6494019610548032061466) (lf 8121147495) (lf 8121147495))) (node (node (lf 84023517546408279781031942) (lf 900819990092513334) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 91880723694654925561987088) (lf 1026920777309929524) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 52232641372183) (lf 7969885227341442498568) (lf 52232641372183) (lf 52232641372183)) (node (lf 3211535) (lf 7969786163542802956324) (lf 3211535) (lf 3211535))) (node (node (lf 88521223397525) (lf 14630469643) (lf 88521223397525) (lf 88521223397525)) (node (lf 103916399583387) (lf 12482871354) (lf 103916399583387) (lf 103916399583387)) (node (lf 12986944728738600517664) (lf 7231916387398939181068) (lf 12986944728738600517664) (lf 12986944728738600517664)) (node (lf 3359035) (lf 891817192172601406) (lf 3359035) (lf 3359035)))) (node (node (node (lf 1368199) (lf 3473785) (lf 1368199) (lf 1368199)) (node (lf 55528894341157) (lf 94561490010152) (lf 55528894341157) (lf 55528894341157)) (node (lf 55530505183301) (lf 666609718919331852) (lf 55530505183301) (lf 55530505183301)) (node (lf 16040878251) (lf 828753600967917590) (lf 16040878251) (lf 16040878251))) (node (node (lf 2214731785) (lf 94561490010123) (lf 2214731785) (lf 2214731785)) (node (lf 103915728511147) (lf 16643981352) (lf 103915728511147) (lf 103915728511147)) (node (lf 5167947789) (lf 7969687068957837836296) (lf 5167947789) (lf 5167947789)) (node (lf 141303956299961) (lf 8191093047033168429088) (lf 141303956299961) (lf 141303956299961))) (node (node (lf 10805747849) (lf 1116994970222805003) (lf 10805747849) (lf 10805747849)) (node (lf 12282388627) (lf 125351037075508) (lf 12282388627) (lf 12282388627)) (node (lf 2040025) (lf 7231790286609372577804) (lf 2040025) (lf 2040025)) (node (lf 3162395) (lf 7010555472807673069606) (lf 3162395) (lf 3162395))) (node (node (lf 2080595991) (lf 16644104312) (lf 2080595991) (lf 2080595991)) (node (lf 864795044787617948) (lf 119859653066816) (lf 864795044787617948) (lf 864795044787617948)) (node (lf 1876195) (lf 8781541968785162420236) (lf 1876195) (lf 1876195)) (node (lf 3195205) (lf 999910180299456586) (lf 3195205) (lf 3195205))))) (node (node (node (node (lf 1106053) (lf 3244369) (lf 8781541999571487998020) (lf 1106053)) (node (lf 10625756950164884652048) (lf 8486276978811053899804) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 1581121) (lf 123158724870216) (lf 1581121) (lf 1581121)) (node (lf 1062977070778040516) (lf 7305631310497920057364) (lf 1062977070778040516) (lf 1062977070778040516))) (node (node (lf 1663115) (lf 1105931) (lf 1663115) (lf 1663115)) (node (lf 88859811120685952419553286) (lf 125351036878888) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 927851487757353094) (lf 909820591472197674) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 1648378493358686254) (lf 7305766419586253045782) (lf 1648378493358686254) (lf 1648378493358686254))) (node (node (lf 10403094675) (lf 11543830572) (lf 10403094675) (lf 10403094675)) (node (lf 3288719399) (lf 8412580083304722071596) (lf 3288719399) (lf 3288719399)) (node (lf 1071978770998051014) (lf 6494019600652427411464) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 17249018081) (lf 8191210140623480274976) (lf 17249018081) (lf 17249018081))) (node (node (lf 85232590957989897477251082) (lf 1117002667811340360) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 101717107859607) (lf 8412553067204515938358) (lf 101717107859607) (lf 101717107859607)) (node (lf 6510321755) (lf 6493947545257412608012) (lf 6510321755) (lf 6510321755)) (node (lf 3227943) (lf 7305703380186586021930) (lf 3227943) (lf 3227943)))) (node (node (node (lf 1089541) (lf 3244383) (lf 1089541) (lf 1089541)) (node (lf 12953329809) (lf 8043618171436002656284) (lf 12953329809) (lf 12953329809)) (node (lf 106115557105825) (lf 15435874380) (lf 106115557105825) (lf 106115557105825)) (node (lf 135805324288199) (lf 972878684514615316) (lf 135805324288199) (lf 135805324288199))) (node (node (lf 385041) (lf 10469212171) (lf 385041) (lf 385041)) (node (lf 1400875) (lf 1035930175722176552) (lf 1400875) (lf 1400875)) (node (lf 12101460469257547055112) (lf 6493884492663606050824) (lf 12101460469257547055112) (lf 12101460469257547055112)) (node (lf 111830139851395718072385586) (lf 828750302701420570) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 10537312403) (lf 125351036878859) (lf 10537312403) (lf 10537312403)) (node (lf 12819226791) (lf 11543429164) (lf 12819226791) (lf 12819226791)) (node (lf 14564352197) (lf 999900281473581064) (lf 14564352197) (lf 14564352197)) (node (lf 3211529) (lf 828753601907441700) (lf 3211529) (lf 3211529))) (node (node (lf 18143888236557) (lf 123154362794070) (lf 18143888236557) (lf 18143888236557)) (node (lf 12953526455) (lf 8486511180285328752694) (lf 12953526455) (lf 12953526455)) (node (lf 123160269373598) (lf 7010501415318493364236) (lf 123160269373598) (lf 123160269373598)) (node (lf 3522861) (lf 7969849220534656024624) (lf 3522861) (lf 3522861)))) (node (node (node (lf 13221601413) (lf 3441009) (lf 13221601413) (lf 13221601413)) (node (lf 15235113123) (lf 1116978477548617756) (lf 15235113123) (lf 15235113123)) (node (lf 13624713411) (lf 9150612004428334268512) (lf 13624713411) (lf 13624713411)) (node (lf 136904835916005) (lf 7010456384819777716246) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 1302663) (lf 123154362794024) (lf 1302663) (lf 1302663)) (node (lf 26941055131661) (lf 123151745466408) (lf 26941055131661) (lf 26941055131661)) (node (lf 1663051) (lf 6051207670890045292552) (lf 1663051) (lf 1663051)) (node (lf 7986798647) (lf 972878684917268506) (lf 7986798647) (lf 7986798647))) (node (node (lf 100615985488019) (lf 981884783653765174) (lf 100615985488019) (lf 100615985488019)) (node (lf 105564995961004) (lf 12482723892) (lf 105564995961004) (lf 105564995961004)) (node (lf 53332287348809) (lf 1044953869933281288) (lf 53332287348809) (lf 53332287348809)) (node (lf 3326223) (lf 891813892295540772) (lf 3326223) (lf 3326223))) (node (node (lf 88521223348365) (lf 1117015861950873696) (lf 88521223348365) (lf 88521223348365)) (node (lf 102816351084699) (lf 123157785346106) (lf 102816351084699) (lf 102816351084699)) (node (lf 141302345441441) (lf 855785093665898508) (lf 141302345441441) (lf 141302345441441)) (node (lf 3162431) (lf 127556101013566) (lf 3162431) (lf 3162431)))) (node (node (node (lf 9740061023700435124228) (lf 3219847) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 125905692565667) (lf 900814488306286632) (lf 125905692565667) (lf 125905692565667)) (node (lf 11953940561512800755716) (lf 855760903269236748) (lf 11953940561512800755716) (lf 11953940561512800755716)) (node (lf 130857723052202) (lf 6494019608349008805910) (lf 130857723052202) (lf 130857723052202))) (node (node (lf 270353) (lf 819749699509993516) (lf 270353) (lf 270353)) (node (lf 95119232770189) (lf 94563100688428) (lf 95119232770189) (lf 95119232770189)) (node (lf 647243) (lf 828750301493461000) (lf 647243) (lf 647243)) (node (lf 141303956054201) (lf 7305676353091263610912) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 14564139157) (lf 900825483422728203) (lf 14564139157) (lf 14564139157)) (node (lf 29140480991253) (lf 123151745466420) (lf 29140480991253) (lf 29140480991253)) (node (lf 16711885001) (lf 8191020978444014092300) (lf 16711885001) (lf 16711885001)) (node (lf 3293467) (lf 1044931881713664038) (lf 3293467) (lf 3293467))) (node (node (lf 6375596055) (lf 85765396955164) (lf 6375596055) (lf 6375596055)) (node (lf 35738356211743) (lf 9150611986836148224064) (lf 35738356211743) (lf 35738356211743)) (node (lf 15504007363) (lf 1071984264059142156) (lf 15504007363) (lf 15504007363)) (node (lf 3162439) (lf 127557845844056) (lf 3162439) (lf 3162439)))))) (node (node (node (node (node (lf 286725) (lf 3342663) (lf 7305793463174249873470) (lf 286725)) (node (lf 14966595743) (lf 981870486713860124) (lf 14966595743) (lf 14966595743)) (node (lf 106115691405487) (lf 1008916274136842312) (lf 106115691405487) (lf 106115691405487)) (node (lf 13134604257418382426180) (lf 8191029990041315360788) (lf 13134604257418382426180) (lf 13134604257418382426180))) (node (node (lf 13490004101) (lf 3473789) (lf 13490004101) (lf 13490004101)) (node (lf 125355399856260) (lf 1035922479140667432) (lf 125355399856260) (lf 125355399856260)) (node (lf 15369543813) (lf 720658412006014998) (lf 15369543813) (lf 15369543813)) (node (lf 893005) (lf 7453277321781414592534) (lf 893005) (lf 893005))) (node (node (lf 10805715081) (lf 94567328743468) (lf 10805715081) (lf 10805715081)) (node (lf 130304007577765) (lf 1035922479140732972) (lf 130304007577765) (lf 130304007577765)) (node (lf 6375989323) (lf 6493992579054663139336) (lf 6375989323) (lf 6375989323)) (node (lf 1153058409375531192) (lf 7969786161343779700768) (lf 1153058409375531192) (lf 1153058409375531192))) (node (node (lf 828750302433935496) (lf 1035933476472012864) (lf 828750302433935496) (lf 828750302433935496)) (node (lf 1499191) (lf 1117012562409111604) (lf 1499191) (lf 1499191)) (node (lf 104576584825608357357961242) (lf 6051207673089068548108) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 3490077) (lf 909828290939273254) (lf 3490077) (lf 3490077)))) (node (node (node (lf 1138823) (lf 3178841) (lf 1044953874094030918) (lf 1138823)) (node (lf 10805829789) (lf 85767007666204) (lf 10805829789) (lf 10805829789)) (node (lf 1441187619047604256) (lf 125351037157452) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 1892455) (lf 7305649324896429572116) (lf 1892455) (lf 1892455))) (node (node (lf 81000833945388945089052676) (lf 85771235524636) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 1035923583015338118) (lf 864791188308672552) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 1646665) (lf 999895882152001584) (lf 1646665) (lf 1646665)) (node (lf 909361) (lf 8781532967083465801750) (lf 909361) (lf 909361))) (node (node (lf 14161207443) (lf 105562176487476) (lf 14161207443) (lf 14161207443)) (node (lf 7449468971) (lf 8265042159511796252716) (lf 7449468971) (lf 7449468971)) (node (lf 794701) (lf 7305703361494888349704) (lf 794701) (lf 794701)) (node (lf 3187075) (lf 7969885240535582031904) (lf 3187075) (lf 3187075))) (node (node (lf 120407060603027) (lf 13422911560) (lf 120407060603027) (lf 120407060603027)) (node (lf 100617327796375) (lf 105565330604086) (lf 100617327796375) (lf 100617327796375)) (node (lf 6241755165) (lf 7969687071156861091852) (lf 6241755165) (lf 6241755165)) (node (lf 3457321) (lf 127555698245674) (lf 3457321) (lf 3457321)))) (node (node (node (lf 1409392645) (lf 3490145) (lf 1409392645) (lf 1409392645)) (node (lf 2617548835) (lf 8043645193033766928412) (lf 2617548835) (lf 2617548835)) (node (lf 7121298999747529801888) (lf 15033172054) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 127008828350631) (lf 7969876226739257507860) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 647199) (lf 9328558120) (lf 647199) (lf 647199)) (node (lf 96218878664867) (lf 1008911876090232872) (lf 96218878664867) (lf 96218878664867)) (node (lf 119310502125705) (lf 5682263782215928414216) (lf 119310502125705) (lf 119310502125705)) (node (lf 1859763) (lf 6272631660065350516762) (lf 1859763) (lf 1859763))) (node (node (lf 1237015) (lf 136347495333899) (lf 1237015) (lf 1237015)) (node (lf 35737416622121) (lf 123156845821996) (lf 35737416622121) (lf 35737416622121)) (node (lf 14497235092) (lf 8191210127429340741640) (lf 14497235092) (lf 14497235092)) (node (lf 3178765) (lf 1044926384021225508) (lf 3178765) (lf 3178765))) (node (node (lf 51129505521677) (lf 1138774) (lf 51129505521677) (lf 51129505521677)) (node (lf 1531963) (lf 136351656640566) (lf 1531963) (lf 1531963)) (node (lf 6510338141) (lf 7305658327697637818380) (lf 6510338141) (lf 6510338141)) (node (lf 3375413) (lf 7969885249331675054128) (lf 3375413) (lf 3375413)))) (node (node (node (lf 1105927) (lf 3424627) (lf 1105927) (lf 1105927)) (node (lf 29140078370853) (lf 8412724189696705167388) (lf 29140078370853) (lf 29140078370853)) (node (lf 15235342531) (lf 136354743648356) (lf 15235342531) (lf 15235342531)) (node (lf 128108541542600) (lf 7010483406417541988374) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 1695919) (lf 125353654517800) (lf 1695919) (lf 1695919)) (node (lf 11068262641749675245580) (lf 1026943867054456872) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 14698537163) (lf 7969669054559328321544) (lf 14698537163) (lf 14698537163)) (node (lf 136356019617974) (lf 8191327230915257237530) (lf 136356019617974) (lf 136356019617974))) (node (node (lf 14563860629) (lf 1026920779927552054) (lf 14563860629) (lf 14563860629)) (node (lf 1466419) (lf 12885426228) (lf 1466419) (lf 1466419)) (node (lf 1549304248486510664) (lf 5903624713299868942348) (lf 1549304248486510664) (lf 1549304248486510664)) (node (lf 3326229) (lf 7969885242734605287460) (lf 3326229) (lf 3326229))) (node (node (lf 846763051944411276) (lf 1117018059967332359) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 855786745484361882) (lf 8043681241621995257920) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 140752589619360) (lf 127555697999884) (lf 140752589619360) (lf 140752589619360)) (node (lf 3408193) (lf 127556503666756) (lf 3408193) (lf 3408193))))) (node (node (node (node (lf 155659) (lf 3244363) (lf 1044943977952362558) (lf 155659)) (node (lf 12819095703) (lf 10469310492) (lf 12819095703) (lf 12819095703)) (node (lf 105015911309471) (lf 1026930672914841672) (lf 105015911309471) (lf 105015911309471)) (node (lf 13134604257418382180388) (lf 7010456383720266088468) (lf 13134604257418382180388) (lf 13134604257418382180388))) (node (node (lf 106507) (lf 85770966892555) (lf 106507) (lf 106507)) (node (lf 30239321546787) (lf 102258474123304) (lf 30239321546787) (lf 30239321546787)) (node (lf 98530627489893313900199942) (lf 972865488697360416) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 7315497005) (lf 8781442895090918227990) (lf 7315497005) (lf 7315497005))) (node (node (lf 1204243) (lf 1008900880973791243) (lf 1204243) (lf 1204243)) (node (lf 8707709976289488486564) (lf 8486322023603420708908) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 7449862223) (lf 7969732104954111623176) (lf 7449862223) (lf 7449862223)) (node (lf 1007709) (lf 909828290536620064) (lf 1007709) (lf 1007709))) (node (node (lf 972878685320429704) (lf 109960491532360) (lf 972878685320429704) (lf 972878685320429704)) (node (lf 11437512780695877238806) (lf 15033172020) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 122610245066907) (lf 7231799293808627335180) (lf 122610245066907) (lf 122610245066907)) (node (lf 3244321) (lf 1071957877524906022) (lf 3244321) (lf 3244321)))) (node (node (node (lf 1204363) (lf 3342681) (lf 8191327257303536304202) (lf 1204363)) (node (lf 15100813471) (lf 10469408796) (lf 15100813471) (lf 15100813471)) (node (lf 106115691389105) (lf 1117012562409111628) (lf 106115691389105) (lf 106115691389105)) (node (lf 13208400242012121219110) (lf 7305658332095684329492) (lf 13208400242012121219110) (lf 13208400242012121219110))) (node (node (lf 95118293049477) (lf 85767007469579) (lf 95118293049477) (lf 95118293049477)) (node (lf 26940786663461) (lf 1026920777309929512) (lf 26940786663461) (lf 26940786663461)) (node (lf 5973286983) (lf 122058139721822) (lf 5973286983) (lf 5973286983)) (node (lf 974947) (lf 8781559988681230073878) (lf 974947) (lf 974947))) (node (node (lf 1220629) (lf 9328754740) (lf 1220629) (lf 1220629)) (node (lf 11879702699) (lf 981879282807177260) (lf 11879702699) (lf 11879702699)) (node (lf 6107619411) (lf 1044931879700398088) (lf 6107619411) (lf 6107619411)) (node (lf 3285391) (lf 7969903254934091546656) (lf 3285391) (lf 3285391))) (node (node (lf 6862900449933387776138) (lf 125353386082380) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 135801968320663) (lf 981884780365316150) (lf 135801968320663) (lf 135801968320663)) (node (lf 105784551419033653416149022) (lf 7010483400919983849484) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3244331) (lf 891813893100847152) (lf 3244331) (lf 3244331)))) (node (node (node (lf 4630683653) (lf 3424613) (lf 4630683653) (lf 4630683653)) (node (lf 11476967587) (lf 8265042150715703230492) (lf 11476967587) (lf 11476967587)) (node (lf 9445602264933327044768) (lf 8412724223781565628506) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 135805189808295) (lf 1044943975133790228) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 1187975) (lf 102263641554984) (lf 1187975) (lf 1187975)) (node (lf 12550774955) (lf 13422362664) (lf 12550774955) (lf 12550774955)) (node (lf 128106595131529) (lf 6493920521460625080328) (lf 128106595131529) (lf 128106595131529)) (node (lf 958565) (lf 6272640667264605274138) (lf 958565) (lf 958565))) (node (node (lf 10256777031044682629126) (lf 837769590141796363) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 3288703017) (lf 136350985551916) (lf 3288703017) (lf 3288703017)) (node (lf 52232775721031) (lf 8191237149027105013768) (lf 52232775721031) (lf 52232775721031)) (node (lf 3293453) (lf 7231916400593078714404) (lf 3293453) (lf 3293453))) (node (node (lf 10478164982626875817996) (lf 1026940571136852058) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 11585104749883086422042) (lf 981886979388571706) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 6510321753) (lf 1044928581433901068) (lf 6510321753) (lf 6510321753)) (node (lf 3522869) (lf 8191327243009885143088) (lf 3522869) (lf 3522869)))) (node (node (node (lf 581639) (lf 3408249) (lf 581639) (lf 581639)) (node (lf 55528894308389) (lf 9150611967044938924060) (lf 55528894308389) (lf 55528894308389)) (node (lf 1613893) (lf 101164197568520) (lf 1613893) (lf 1613893)) (node (lf 16040960203) (lf 6272631657866327261206) (lf 16040960203) (lf 16040960203))) (node (node (lf 2214731789) (lf 136347495235595) (lf 2214731789) (lf 2214731789)) (node (lf 11068532857727317475340) (lf 1117018059967332392) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 5167996941) (lf 6493947543058389352456) (lf 5167996941) (lf 5167996941)) (node (lf 1693419988264583256) (lf 7231862355198526914592) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 12416376969) (lf 981886982677020730) (lf 12416376969) (lf 12416376969)) (node (lf 3959873587) (lf 13422362676) (lf 3959873587) (lf 3959873587)) (node (lf 1843417) (lf 6493920523659648335884) (lf 1843417) (lf 1843417)) (node (lf 3277079) (lf 1044953871812329508) (lf 3277079) (lf 3277079))) (node (node (lf 2214846487) (lf 15301640203) (lf 2214846487) (lf 2214846487)) (node (lf 12953559213) (lf 12885524544) (lf 12953559213) (lf 12953559213)) (node (lf 6778806307) (lf 8781532961585907662860) (lf 6778806307) (lf 6778806307)) (node (lf 3522881) (lf 999907981276201030) (lf 3522881) (lf 3522881))))) (node (node (node (node (lf 548883) (lf 3539277) (lf 7969885260326791331908) (lf 548883)) (node (lf 53330676293661) (lf 8043555121041219354652) (lf 53330676293661) (lf 53330676293661)) (node (lf 864796144299262110) (lf 119860189937736) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 130307766132901) (lf 828750302298767380) (lf 130307766132901) (lf 130307766132901))) (node (node (lf 1155211) (lf 105562176487435) (lf 1155211) (lf 1155211)) (node (lf 88858040197222780681601030) (lf 5771788328) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 113812943986883) (lf 792724802137096230) (lf 113812943986883) (lf 113812943986883)) (node (lf 1957999) (lf 999900282413105174) (lf 1957999) (lf 1957999))) (node (node (lf 5570207763) (lf 1026915282369413164) (lf 5570207763) (lf 5570207763)) (node (lf 8707709976289488437388) (lf 864785691555921964) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 14966972615) (lf 7305658325498614562824) (lf 14966972615) (lf 14966972615)) (node (lf 2105533) (lf 7231979448788838760480) (lf 2105533) (lf 2105533))) (node (node (lf 50031738740763) (lf 1026930675263766600) (lf 50031738740763) (lf 50031738740763)) (node (lf 105015777091751) (lf 15435874356) (lf 105015777091751) (lf 105015777091751)) (node (lf 122060489244826) (lf 6051225687487578062860) (lf 122060489244826) (lf 122060489244826)) (node (lf 3309861) (lf 8191246172719034187814) (lf 3309861) (lf 3309861)))) (node (node (node (lf 1597587) (lf 3490139) (lf 1597587) (lf 1597587)) (node (lf 106113677893777) (lf 8412535038512355262492) (lf 106113677893777) (lf 106113677893777)) (node (lf 141300197744801) (lf 15033172044) (lf 141300197744801) (lf 141300197744801)) (node (lf 135805726957799) (lf 1044931880505704468) (lf 135805726957799) (lf 135805726957799))) (node (node (lf 774704907479523466) (lf 1035913685262712860) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 1333091880732508196) (lf 102259682132008) (lf 1333091880732508196) (lf 1333091880732508196)) (node (lf 4899512329) (lf 5903588682303826657288) (lf 4899512329) (lf 4899512329)) (node (lf 811091) (lf 6051252716781923729434) (lf 811091) (lf 811091))) (node (node (lf 1243022085866012676) (lf 119856096297012) (lf 1243022085866012676) (lf 1243022085866012676)) (node (lf 11745452199) (lf 11543347244) (lf 11745452199) (lf 11745452199)) (node (lf 1728659) (lf 891813890416492552) (lf 1728659) (lf 1728659)) (node (lf 3482023) (lf 1044957170078826528) (lf 3482023) (lf 3482023))) (node (node (lf 8043618172539877081226) (lf 136347495530507) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 9076626847213796245654) (lf 12214517814) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 123710025195679) (lf 8781370831999322030092) (lf 123710025195679) (lf 123710025195679)) (node (lf 3440941) (lf 127555698294832) (lf 3440941) (lf 3440941)))) (node (node (node (lf 13221568645) (lf 3285391) (lf 13221568645) (lf 13221568645)) (node (lf 12013854883) (lf 1026906483658948636) (lf 12013854883) (lf 12013854883)) (node (lf 5033730115) (lf 126458467762266) (lf 5033730115) (lf 5033730115)) (node (lf 9076843046387410583718) (lf 5903651740395191353366) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 1302667) (lf 9328754728) (lf 1302667) (lf 1302667)) (node (lf 6862972516324592599178) (lf 125351037075496) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 8560262138234951729288) (lf 7969660047360073564168) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 8121147479) (lf 7010528444612839030810) (lf 8121147479) (lf 8121147479))) (node (node (lf 10671546515) (lf 100064618446902) (lf 10671546515) (lf 10671546515)) (node (lf 106114751783085) (lf 1035927976698888244) (lf 106114751783085) (lf 106114751783085)) (node (lf 103367511432038939215151174) (lf 8191246156226359771144) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 3244303) (lf 8191147092427720228900) (lf 3244303) (lf 3244303))) (node (node (lf 88521223397517) (lf 14630871130) (lf 88521223397517) (lf 88521223397517)) (node (lf 105015911276715) (lf 12482953274) (lf 105015911276715) (lf 105015911276715)) (node (lf 141302345490649) (lf 7305703363693911605260) (lf 141302345490649) (lf 141302345490649)) (node (lf 3391803) (lf 909831590682116158) (lf 3391803) (lf 3391803)))) (node (node (node (lf 1630343) (lf 3506553) (lf 1630343) (lf 1630343)) (node (lf 55528894275589) (lf 819749693805658152) (lf 55528894275589) (lf 55528894275589)) (node (lf 11953832472922519257092) (lf 675616918174089228) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 16040681643) (lf 7305658333195195957270) (lf 16040681643) (lf 16040681643))) (node (node (lf 3288473609) (lf 94567328546860) (lf 3288473609) (lf 3288473609)) (node (lf 97318390292621) (lf 819749693805723692) (lf 97318390292621) (lf 97318390292621)) (node (lf 7315496973) (lf 6051252706886319079432) (lf 7315496973) (lf 7315496973)) (node (lf 136905775456441) (lf 6494001599448057430048) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 12416458901) (lf 12483354682) (lf 12416458901) (lf 12416458901)) (node (lf 12550824099) (lf 126450682921012) (lf 12550824099) (lf 12550824099)) (node (lf 136904298930377) (lf 7305577262904345001996) (lf 136904298930377) (lf 136904298930377)) (node (lf 3195163) (lf 7231916401692590342182) (lf 3195163) (lf 3195163))) (node (node (lf 4228112411) (lf 16643981323) (lf 4228112411) (lf 4228112411)) (node (lf 1564735) (lf 8412724209487914467392) (lf 1564735) (lf 1564735)) (node (lf 15369789635) (lf 1044946173620207628) (lf 15369789635) (lf 15369789635)) (node (lf 3227973) (lf 127556906319946) (lf 3227973) (lf 3227973))))) (node (node (node (node (lf 1138821) (lf 3260753) (lf 8191327254005001420868) (lf 1138821)) (node (lf 10625756967207516225564) (lf 94568469331996) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 35738356162593) (lf 125357748158536) (lf 35738356162593) (lf 35738356162593)) (node (lf 1062977070778040484) (lf 7969714097152671875092) (lf 1062977070778040484) (lf 1062977070778040484))) (node (node (lf 1155085) (lf 85770966990876) (lf 1155085) (lf 1155085)) (node (lf 88859811120685952352403462) (lf 126450682724392) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 8486430125394151096454) (lf 101166881923120) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 16040911055) (lf 7969849206241004863510) (lf 16040911055) (lf 16040911055))) (node (node (lf 12013707411) (lf 11543085067) (lf 12013707411) (lf 12013707411)) (node (lf 4228259887) (lf 9150449846254446313516) (lf 4228259887) (lf 4228259887)) (node (lf 6510207049) (lf 7305676339897124077576) (lf 6510207049) (lf 6510207049)) (node (lf 17249018049) (lf 7305793446681575456800) (lf 17249018049) (lf 17249018049))) (node (node (lf 85232590957989897410068490) (lf 1117002666804314123) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 135802102669479) (lf 102266795671606) (lf 135802102669479) (lf 135802102669479)) (node (lf 6241869901) (lf 828747003226963980) (lf 6241869901) (lf 6241869901)) (node (lf 3260711) (lf 1044931881982099498) (lf 3260711) (lf 3260711)))) (node (node (node (lf 872488965) (lf 3277151) (lf 872488965) (lf 872488965)) (node (lf 15100813457) (lf 8264979100320919928860) (lf 15100813457) (lf 15100813457)) (node (lf 106115288670369) (lf 16643981388) (lf 106115288670369) (lf 106115288670369)) (node (lf 135805324288167) (lf 127555698065428) (lf 135805324288167) (lf 135805324288167))) (node (node (lf 647185) (lf 94567060045864) (lf 647185) (lf 647185)) (node (lf 90067113590792198824411146) (lf 1116994970222805032) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 119310502125765) (lf 828739306377019400) (lf 119310502125765) (lf 119310502125765)) (node (lf 2023651) (lf 7010483408616565243930) (lf 2023651) (lf 2023651))) (node (node (lf 10537312389) (lf 125353654517812) (lf 10537312389) (lf 10537312389)) (node (lf 16040452263) (lf 8265123224305089069100) (lf 16040452263) (lf 16040452263)) (node (lf 14564352149) (lf 127555697967112) (lf 14564352149) (lf 14564352149)) (node (lf 3227913) (lf 7010510435711887654948) (lf 3227913) (lf 3227913))) (node (node (lf 15944730714125) (lf 125353386082390) (lf 15944730714125) (lf 15944730714125)) (node (lf 136902151184567) (lf 123157516910646) (lf 136902151184567) (lf 136902151184567)) (node (lf 1008928926708908190) (lf 7453223273088327909388) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3178801) (lf 8191210149419573297200) (lf 3178801) (lf 3178801)))) (node (node (node (lf 11074183301) (lf 3457393) (lf 11074183301) (lf 11074183301)) (node (lf 8338730055520019054755) (lf 10469687324) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 14161584323) (lf 125359358771296) (lf 14161584323) (lf 14161584323)) (node (lf 128108608659657) (lf 8191048005539336503318) (lf 128108608659657) (lf 128108608659657))) (node (node (lf 1433735) (lf 123151745089547) (lf 1433735) (lf 1433735)) (node (lf 24741897609229) (lf 125351037157416) (lf 24741897609229) (lf 24741897609229)) (node (lf 99739700883462732043010058) (lf 6124994647185017716744) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 7986667575) (lf 999900282681540634) (lf 7986667575) (lf 7986667575))) (node (node (lf 819742003734659206) (lf 1008906381149601846) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 97318457409680) (lf 105558217064500) (lf 97318457409680) (lf 97318457409680)) (node (lf 66526963769431) (lf 8781623031379431981064) (lf 66526963769431) (lf 66526963769431)) (node (lf 3178773) (lf 972878685588357156) (lf 3178773) (lf 3178773))) (node (node (lf 103914654638221) (lf 1117015860944044043) (lf 103914654638221) (lf 103914654638221)) (node (lf 855787295844221098) (lf 125356808634426) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 140752589668568) (lf 882806691430170636) (lf 140752589668568) (lf 140752589668568)) (node (lf 3244351) (lf 1071961177267748926) (lf 3244351) (lf 3244351)))) (node (node (node (lf 9740205138888510980100) (lf 3375485) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 125905692565637) (lf 94563100622888) (lf 125905692565637) (lf 125905692565637)) (node (lf 13490495683) (lf 891789700288266252) (lf 13490495683) (lf 13490495683)) (node (lf 129757540335786) (lf 828759098526138390) (lf 129757540335786) (lf 129757540335786))) (node (node (lf 401425) (lf 837764092583575563) (lf 401425) (lf 401425)) (node (lf 130303739125925) (lf 94563771777068) (lf 130303739125925) (lf 130303739125925)) (node (lf 647239) (lf 7305631303900850290696) (lf 647239) (lf 647239)) (node (lf 136904835801273) (lf 828759099197227040) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 12416458889) (lf 105558217064455) (lf 12416458889) (lf 12416458889)) (node (lf 1387172460461703204) (lf 125351037157428) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 1794139) (lf 1044916486805815308) (lf 1794139) (lf 1794139)) (node (lf 3326235) (lf 8781442903887011250214) (lf 3326235) (lf 3326235))) (node (node (lf 6375858207) (lf 819740897712603164) (lf 6375858207) (lf 6375858207)) (node (lf 34638576148527) (lf 125357211287616) (lf 34638576148527) (lf 34638576148527)) (node (lf 15504007331) (lf 5682272796012252938260) (lf 15504007331) (lf 15504007331)) (node (lf 3211591) (lf 1071975470918910040) (lf 3211591) (lf 3211591)))))))
set_option maxRecDepth 524288 in
private def p37253 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1ff439d473180d20254398917ea33b1fc43f78428a2934524111519b88b2138a86fc32321bd46663ff880d90fa20328cbc09b065e03a28cac06901961d4c43d873b0102001c8b5517b80d245ea8c9c0692325436e06590db029d464e03f8009091d464603a833101d1463e25b852aa30f07dc0489186a31b0354073835e9487107c521518b87121e828c4c51b0b85461e08c83892231461601f80a8a30703541b1517f89fa01a422c917ea30301a48bfc4b1092145f606587570e7e02028bdc00900fd1d763ae80caa2f30b641af517780d2053a8bac0d101c60d7a8b9c3f9043545c61c382a4a2df1cfc40e516d8ea6032a8b5c28b053145a603482b1008601f23e0c73f0f81459e86e8082a2cb03d4159831d0f41100e0f580d101c6100c875c41d06c51e86034910b10821e8414b8015000e43aa885c0690e861dc488550ef819643bc111516385b20d6a3d8c8410f611fde43587f6a2c3093c18948078fc6201a399c7330195457e02d82fd22bb093c14047558eaa032a87cc3c9019643e40cc5063819614ac8318752a247010403480f5037601fc8918132a2b7446c10d477b849a1dea8acc06901da029403f91578e7e1d2a15fc3c9057d45562ce852f0b56161a8a9c5ab18bd435e03a90d6a28f038c8a3515181260afa8a7c2b70f4e21d28a6c34d0851452e1878315020a44fa3ebc8830fad4526883878ea28f03441b1514582160d8a8a1c8210fc61d428a0c7b110821d3a89fc33106c544f612085e6a27721c43f4513980c6152a89bc331054944d637691338e2621bc4418880a2631f343d3c8610f4d44be2b78546a1af0cc486b4845908a1752419c883106544b632e861ea2570d4c210487190e621c23adc75b019544a6368836b0701449e1b5837ea24b082c20d4271820609c2891c76110fa1cf2890c24d0501447e0c2911e911b1b441b5888ca23f05e42a350f785821eb606590f70f591eae43d87aaa23b092c315829e8f3b21ac3ce511b8f1e1cfe435873ea0ab01b41599054a23301ac06590db02a942b607f80ca911b0dfc85683cc8fab22343ea50e38da20dfc86086eca0ab010403e474990fa1d22432c6bd0e264154432484b8c121af4871884aa21f024c036824b221e0b0488bc79b222b21f43d6479980da443a3b4c1ed037a032c05387338ea621ec3a34731900e032c399875c8e4f1e643d087270e621cec4028768a2271d5c06547698ed20202888c0cb09221d5c400c86b1001443e1258298a21b0464397510b80fa00140a65109a1b6032a397c72f0195441e435876ca1b71db443587568e5f1cbc3ac47c58e621f123b4c009092109c604b81dd21b509b643d876884d309a4138826d16094416035804301ea440e03e90dd8196437439d477b867a01d41cb82a48edf215c3bd472f8e5e1dbc0a650e7a1ce1e62880c1f5029943fe32f8286a1fb21ec3cc477790fa1dda3fec87b0ff943ee06590f98eee43de43e8754a1eb10d420b50f38e4e43c63c5821ca1df43743c541b3813206ca876c76f10ae1e7a875c14d00fa43a63b490e790f61cea872c87d0ec1438e4468864a1c31cc43d0428b8f42032c398875a85070a0c011828a836f02640db50df84960a5a0dbc123036d1efe1aa80cb0f7e437643d8752a1b7016405850d980ea0cf486bc24d0549217e35587378e6e217a86ac6d71679434e03b845b094143460128039050121fe43f8712a19f120c2a250cd813206da3e9c5170b8510561e087028827105407184128e731ce43e950ada15a1f52865c25704b21b2a864c2931cf1431e2b890c58cc21c02861c12f0311430643787c991061f2239ac8710e6a1fa421050bf8686108285ec5330a8d42ee371871f077e1c0a85cd07b007542de127805b05091f963f287d1911a1f4285ac0e70b8142ce10b8422a16308c4857c14103c542b644687c6a0fb0e043e5c71320fa1f2a855c36905260e2a418c831111a1e02854c88d1061219e35e883510e6219a411c88d1045429e3c290a590e61f2a851c33905ad42862b6871d0e01211643888731089427e128824f07c9427628b9076a0bf118c82f509b8e3a1c1a84cc3eb07c9425e06880d50b75425628b82110b751f7643d87dca1270fbc38d5091895e356224ec0770939423e0048005000213fc2578553091e053c846c8032117215c3b75089893e421e319863d0d95421606d80e10075420e34290818d9e183c83fc713109e41f64398884a0f7094412986caa0f301dc288849c9ca701dc38086e10949393628d80e89c0f394c70385531c9941de10385baa0eb1b84382483990f620e2839c0cf01ba090a838c36320df038c121506d8cd6199c37086caa0d701c4084808aa0d301c4267808aa0cf042c21f8362a0cb14ac3fe906390f62062830c3350d45417e04e851109d516f6390871a8b7316f407285b8a0bb1c4c210888111061f9a82dc3f30e3541661f8871aa0af1614389883120ab223443f505384aa0b5a828c6cd0dda1824827c86f109b220c426504d85d2412e38987b910c2221a824c71d0782411e2bd8702a08b04ac0d850438d8a1b0432b8651067e0a92377c6cd0db21bba820c5350a6e00ea81fc70b06de0fe41e5503d84aa0cdc156503b8b3a1c242d5852f0b0940e681c8ba90ac62eca81cc55f0ac22eaa81bc3510d120ba2375c6cd0dd540d629285291869) (ReplayFast.packedGroup 6 0x22a8dfc603237d49862bf85baa4bf00dc08f8121094a190e32186490d9549762bf85c2a4b714cc2cd446788ce119436550f981260c9487c47ad81260c941e487aca4b3439c14c443d888a10f438d52578666042c21a835aa4ab0e1c20c5253848e45a487382968267099c0995251821648e2927c4c1093d4936280880aa49701cc10780e8a49310e438d5247807e12dc27a807f248b455c05347e58fca1082878c26d21e1490e2fa861ca46f105c20c83ed246d49062ce872ca47f0cd41af51ad80e646b291ec333228948ee1939112a47310d41b1523786e20f9291ac42f24670ccc1b14409881203a2918c2131c9948be351922d8bf619fa915c5d30a5548a622a848ea44f1a4c18a52258236057a911c0370939488610e80a7243f1d243c6521d8a36478a90dc517094939361a08e4ca433145c25152178bea19fa90ac5fb0cad484e8b7852aa42312ec2e9808322360872907c45b241b145c24e520b86d60f2a904c4f5014d481e1c38410a40b06fc09a520386fe1f24900c7e7084147fe2e9821ca3fb130424e51fba0f60a1a8fcc14f21da0a7a8fbc14f2116006a8fac6190dfe19aa8f9c59b0b8547c637f86270cd110ce219871aa3df116c24e51ed807212228f4c80b0eba1cec40391e8a3d712ec04151e98102002424751e7829e09b43af41558aaa05528f2c80b21e1427e84f8280a3c70d043514825904a08728f0c45b0949477e0158280a3bb189c25251db878e06628ecd07b0511475e39f8080a3ab14648e9c45b093d47460dc8134a39f41540208760a39b115424843118fde1c4a186c3110e320c328e5c685109147261a084168c1b41fc30651c7843620968bb878e8d7b209435e51b5823207b43a587470e9a441c3ba8791029a066410d838723370f1c20e8410a2470294891874aa31f1cfc04151878c320a0a8c2c693062545060529141058146063a591778ec604d28b8c7130fde108a230c46108be1b2a185c05b061602d28b6c1f9101545ae03e90e9220145961a08418a2b303dc18d804305b6092416087af22471cfc03e43b9902a22121d8c3b10d860ee23abc0750ead1cce0478732a23b01b48b5476981de1da2844c07721111cc628287308e4f01bc393510583de441215fc093057d443e07c918ea12302548cd50718652461a446c06f2239222e08991229113023c8ac4887821641c2441c1ef2369220603b917090fb07bc8bb487b83de4592439c4ff230121ae047918490c30c8c88748598e16223242bc05f0501215625d9090810301a4040407d80d201f203fc06900fd020e03480828b131c242c445858e121612305c6cf0c151836367860c833302440cc429780da0a5a054c08f01510b0604982c0833702440cd419f8122067a248c06f0921029604780a489c30254270448f80de123a24ac06f0929124e0378492833b02440ce429b80da0a6a14fc06d053d0a660368298853b01b414e415580d605520a7c06b029d0546035815082a701ac0a9414d80d6053226fc09509bd029e04780a687071b441c143818da20e021c2c6d107090dfe368837e858b024c16244e3812a138a376c6cd0dd90f2e38583ca8b171c242c545878e12161a1e7c70b079d0f3638583cc8de31b3437842c381260b0a307c6cf0c1d181e36786068c131b3c30447a590e61e92427c873109d212644188808f6b220c3da478391061e0a395c86b0e5520a643588288ec721ac3b1480b90f645b2392c87b0e491fc643d880a8fdf1fc43f747cf8fe21f3a3dec7f10f791ea63f887a88f131fc43c448479092211a41bc849106d20964248824902b212440a4809909220223c3c8490f0d2146430885490272184409484390c221423f1c7e3108520be3f1882e90431f8c41047fb8fc61fea420c84110b11e5e4208796907f215c41f482b90ae20aa3c8c8570f211ca643e87288feb21f43fa479590fa1e52389c88b0e2522164448712910322043894869910e1c4a396c8850e251af643486bc80371cb400d472b8e56006a394c72900351c96392801aa2b703d4034915aa38b0f240fb83250801437e03690dea20304640359100a38307b48e0513780ea44da893c6d1224d45563849154a18f1b8486350a38136428a8e1c06320d113ae04e84ea8173025c05c40b5812e02d2152c07505490ab603a82ac855301d415442a780ea0a9a155c07505550b5e04d82d6a0a7026c829449f80ee127a0afc07302bd02ce04b80b28163025c05840b7812e02da045c0710115411604c9044836302640d841af813206ba0dac0990369128603b84a0894701dc251507988c641e2835c05520d540f603a903c8ec31cf443e87610269456e8ad807ca383024408981bb033146fe300803aa37b1f343dcc8610f71415607b9054a3770c7c07d841f06a946e630c8488894b01dc25251b7840e170a879c5d90fc3081c2e0444f90821f82223c44f0e2e111a408c7e310211dd643d8774a15b023c07882e3009202923a9c0fb012a42b42e990f30ea546d6088814ca3670c548d8c10506c546be1de8362a35b080c07451ab849a0a128d4c0d101aa170a3d6c7ad0589469e038805501151d6628b865a81971d6406551a582de0eea856c4fd215945c6264808a8e671ccc054476d866a0d8a3b2c8570ec91d5e03480cb00d21d5c435876d22e205328d1c41f043546860499118a33f)) (q (ReplayFast.packedGroup 6 0x396c7678ed51dae33b41c488b091433b1412088a091630acc46648a1886210fc06c8031054a0b6404e8097003e026c14088a111b622c41e49217127e24da46dc70b0d9a23344b089671246169413388b38f96449a458c2d9003e00c4140809701363ce449780a31b8636241c48dca91570f0c4fc8ec505b2007c01888db0502257416c80d9019a0d7c6ce88b10db2380445548b1813a026c90b88b31161273e917867c916322c40ca89aa91671a3c9b288b3139d367606d80d7013a02642e085989a1721bc3e4912692bb0b6400f803112ba3d2445382811b2d257606c82d9019a025c04d80991b36396476382e306be3b52453c09701320b7c16d8d9c91430b6400f8031050203641528097013622ac45088a704ce365c79c83c9126f36f416e8f4c91b70f0c4fc8ec511b622ac45088a70db2099c39c912691b70b6400f80311c160a0421c842b1c12027404d936d11b636a46d083c92269236e16c801f00620a0421c842b01b20a940bc936b12ba236c6858936a6db0b6400f80310502027404d8195226b365c90b893f927e099c13a88e6927f231c135893e925f235c133892e9c2b1b3489a4e0b8e420b6406c80d7019a0d7c20d844c9b53026c7058da9037a06fc70a4da99c16025c04d8d6d037636a2459c09726ca22cc46d80a3069e09ac6dc53658e161b342cf91349e930b649b24f3f84760792685c09b04ce365c79c83c91e7e342c1598f4c9e733d2473783891e7138060ca895c9bff37fc6b181bd1c014dae04e809924b5365e04b809b0132365c76382dd1d913b161f88097013208cc0f24eb987e2025c04d8099061a10fc0f24e59803e00c41404d999d8a0e2472c4cdb8712336c1588e589b0736641c48dff1cae070c6c14e0981ae00bc0af46318c621b2a6ccc09701323ae470481c31b31217e42f88689d7721a442186069c17025c04d80991b363aec0e18e0a9dbb0c4c70cc0d9019a0d8a707c01f00620a1a6d7c70b1091368604b80991b5e36821c6c6d9071936be76e8e19037e36ba6d0cda11d7d1ce63e78e0e871b0e34375873910f1259e04e809b0d1a259a9b4c03f00fe455c4354967a42e259a9b3c097013208d40f2536581b203341af53638e6e21a29b0c6cd0dd621bc42688490d661822707c8790dd9368670781c31b413b760dd81bd1ae536ce0df8db29c7b38f476e81bf1bc94d7e19b8255054d4d76874814ca6b70cc49aa535980ba02d212ec25b04ba1b2a9abc09306361d6a9aac24d054d493e22d924ea6a7042c21f835aa6a318ac249534f8232436a9a6c32903fe444a798cf310b92174c7914f31a03e17347904f2f9e6240bc2e68f2e9e6317242e98f30a697041417b80b4a693082c1ed81aea68f042c10280e8a68b10fc1ae534382164d0610380e8a67f1464251533d865e0d7a99dc32f05e64ce612782d6a66f3c347d78fd5040a0ccc21a8410a66b379c0238e3ea6671a1497c504f8c1e413c376533189de13b46ba532f8d561cdc43a5277a4ee123a996c4eb0d014cae01f932989de029a993c58309bd4c960fa811903314c8e0278134a643026c19c80e8a63f0cf4152531d822204646b2531b8252433286dc06b21b54c6616e824b22a14c5e03193158c320a1a989c06300754c462fe930f8dca1b2a986c31b04920b6c160530b81ce0354153802301154c26104812302bd4ba628892e8a21307bc8848152a60f082c1ed833908214c161ed90a2a6070fdc15e83dea603105c1ec9236a5ff0c241b2c10501690d761b280d306b94bf685287e8a5f710141b883dea5f317ac304484b8bd6212a97bc71f0e354bd608e81aea5e71b1430e52f186721062977c5330a894bb62b690bca5d7146c35152e988c6127a973c78903a14b9634a871aa5c71a4438d52e187e64b7e349871aa5bb1c0435f861ea5b70da43e7837ea5b316742ea52d78a66152a96ac71125a7023c04992b2a5a31a1c39652cf890615323ecc7d9214a44a2966c2cf21314b2e2d48596a59321c437652c78bea19e2962c1a90b2d4b0e19c8416a5831fd440d52bf828a152a95ec5f90bee00ea94dc5a525354aee2998594a57306a495bc5330b2d08e689d8422845708e411580e8a56b05042a352b386a20bb2958c3eb0e354abe40b87bd05dd4ab62b590cea5570b3c33d52a982fa078a953c7850f1221c4952c7130d5a1baa951c3e90e354a8616783dea53f0dac1e7529da2661baa94dc091011e4a6610b81ce906b455441a88710dd54a5e19c83db22494a5604b810301d14a4e0108280a523116c25f849ca43f086c90f80a4a51f0174059528d80be0a1a72fce5f03ea4a3272fce5f1cba07f47714e5f83f607dc0ff8e5ea51b07e40fb8ea0a5171d243ff52898922467c0404dd386420cb46e952878a2e0804938858f047216ea942c04700d603bc9408883250709b43a352818386029293fc31f083e100293ec5fb0cf149ee07884f1009602a293cc045095a124493bd19f00fd04ce0268132a4eb014405952738412048c0d752718b1e4112937c0d50bf6478a936c5790bc149ae052921f04394566084906980ae41a242cc1fb0712053209bc2b322b20c8c125804120aa044439d873d21fa1eac87290df058a0e2442c8136a4d3186424484cb0a8d499e08e820103aa06ba8a0c32304964502932c0f3009613d405452178d22485a931c05509a2) (q (ReplayFast.packedGroup 6 0x1c48198cd8a75f200c400908b2226003c0a7537f8be6187a68dd37f1a3520264048876a75b037c067866b0d2a0d7a3b4c0910ed14eae2f58606a7530ca48c553a78c324a3232cc7c90709195632c86bf0ca94e962598ff0a74718649b753a18c320c141424ec183864a226d1cda31d8206fc6d84da3838606ec6d1539f84da05329cec89110154e561c4832922114e161f68416a6f3116426f534f83ea4d3a674c86f198f1f241bf4cb784de449a65accb5199232cc0de8cc6996b32d465b81bf19d132d60e181bb19694c0613a868d0c1d4a268c080a6a4f3226486d5203933634da7cbc0711a7d3d0e00c80072511159e2ba856699a7011403f84790fea1cf247ec68d11f9276e03b89db096212dc72249db80ee01c466a84a919a5266e25884b71fc126562588d60930f01dc0388d5b096240922b3d0330ace01d4038801d0056356c7cc898705623fec7b690310782276c14345678ace261e46e852711a9159e03b807500e6159c38f90bb078640cc7c587031fde3a5c370899a8acf159c37180df01ba01d403980710782063c1d883b720e6105c1eb93008acf01dc038801d0056159c4ca84d90cc619841439395272e261c13780cf01be0d8c03b80731ea239c44cdc5532709265e1b49202932b159c06f80cf00ee01c400e802b13360a1c4ca84af0976343415783631a4d26564cd897b125226544aa89970ba60da4137837f0f921f9c736c3530851266e03b807113b621544aa829313361b849bb49db8cba4de429489da9cc3154c736498188aa49e22b3c6e901be033c03b807500e601c400e802b1cc21364331828706c63d0c2b38cdf1a26154c4c045679e8613fc9cd807500e603e47cb8e6d0aa6159c41591929f2f01d403982b5008639cc03f85530e8220ac2b34f4380ee01d40388d171cf73d0c15a8f789cc34e6c07080dd00ee01d44ca85d31cc23e147cb939d1df5398607080dd00ea01cc4c885531cea39ec730939d8b7605dc85e539b80ee01d403884af0976345a9ccc5330b754de632e866326f1261e9cc829306a6261a9ccc35312a54e5e4b1829313c94e56490829312814e4e15782b11a554e46999938f91620dfa9c6c45508ed4e2e1fb83ba93b7257c14989daa7131cf43fa847693030d4c4c053878cc60a1a9c2c9c112b60a4c46c503381c203742e04f9b9f3640ac3159032a70701dc03a86e124294e0620e937ca6ff0abc697537d81be033c1b1537b85660ac47a5537992aa0a4c4cd537780ee01d49bac5f30cad4dce03b80711a6e4dc61598faea6df00740158286a3271d0440184b1232549fe0f8927ea6db1c9c14c53658252047c0f152fb87d60f82973c4550956123a92cc247245b0cac14c51d78a56475c40e5135804a00b4019803920821522849c7f7101d3d2628c849e9e7f19049aa4f398d3e17ec3284ed7866e0be41af4ed588ba13aa768c58f21993b3e86582a49d8f0fb438d4ec58b06067a75cc06b03fa1d6a72dc0cf019a1174030803a9c2f164482f4e0d86460a7a705c12702bd38260ed92f49c0304040454dff890e017c3114dcb87e607940f4811d2199370e1f492fa9b7b01cc0388241031136a603a82a7006203a26d0c86f109a181a418c831039d363e3458d8e9b331c848494d978a9a14d42444d8f88ea181a6c2cd851086182435786b90dda43041c14d858f9a21d41c18d838d621bb2676c205264133ae0f281e319b7016405a49078be6241a4fcc56f217925c602e80b892df027404d922c91671b44459496d90a61ea415b4967909e21724b0c2931f1924fe0978382924b1c7c2ba87029247120c26b4917a4b20202488ce7f1ee60e247d5490d9f4e379c16e8fb6920f197c30e48fd84d6183a47bc5eb0d9e2192460c09d01321662456c4ef09da363a453d23f08a1228e1bd86ca9143385c70681bd1ae1065670483c313f22284456892311fa0dbc06c801f0062026415288c1124a3b144518907085610ec14088f7114e04bc0bc838126d61f1c48687d5032a0f346cc8cdb1da20ad467549078db21c2c48389110e4224fc9b5890d0b423852483c5a512ba245c483495d8db2385248bc09d0136245a4a8c3810f9e21e43754925888210e449f8924922f1a2c90b8916927f1a0c38d4925924603649a98439085e00c415288fd06de1c2c49b88a3114e04bc9b5890d0b421b3439690a5070223da491c9230d260fbc04b801f013600c414383149247248c22083ef25c9229e6d48da10792229a491c3ef1203025c04d8313061a1a5470748db8ad61512458c8430f9922b64508901116238241e189f912a2236c45683ef0db2036404b809b0062026415288d10dda21d43d3892304c21a4c1898343085e10fc15b8da1114e0e246ff81bb037e3612491c3ef012e026c91348b1878627e44a888a11202236c45683ef0db24dac4b787090b42248c4b8872111621c6a491c12f124621bc3e48925125f0da41c048db925e3ae44b8826111b604bc492836907061f3c43c892291b70fbc04b809903cd22861e189f91142236c4a84937812e02640a081e6925f0fc404b80991e7d248e377855f12d9236e46886d9124a099c466c36921c522c63418e1491574b9c38948a7812e02646c18da0914338241e189f905b2027400f809b006222ac21f843102fe228445888a71b2e485c14248b181b200c4152809b0132) (ReplayFast.packedGroup 6 0x4d400a8115052e0e342b789dc9aa7077c14580f5008201dc03a80730a5208743c7873f0ec6354c82a8d1f1ced354e03b80731d0a347e088813499cb01dc03a93731f09335629084a70516077c09b84bb19aa04449c08ce499ab01dc0398ea919aa3aaa672c0f5008207bc8e34cd58dfe389a09bc28b038606e403b80cf00e6007409b80b31b2104de0dc828b038601dc0678075003a04dc0598dc6826f07bc14581b90052077c66a84bb0376070c07a8077094e347c6f08df31be21bfc7138dd719ca0acc8c58de9269204dc6e64d1f819e00740594ce580ee00a418e832906463eec9a48f9c99ab06e403b80cf003a02cc6d1489b8ade179a290c28b025e01cc03881868a3f0ac47a84439803a477a0efc07700e20a2c69b843903be33fc28f85c500e201dc0398ce503de04440a791070f1e033c00e80fd043a06e40e180b31981147e038807700e633941458d370872077c67f81ef0222053c883878f01fa14a410e81b90386330407e807100ee01cc67281ef0222053c84580751a2e033c033801d01620b6428f8d1f05ee14a42908d2711360c74065451f81fa01c403b807319ca07bc088814f220e1e3c3b5911500ea345c06e802901260c8c12590db22a2147c1e3821d035e06ec67945bb838603bc05341df80ee01c40ef81831aa9077e038807700e6156c09780dd005233547208cc103be33cc0d881d70311077e0388077025e33547208cc1019e0074059807100ee01cc672811103ea053c3b590e50eee3904660855b025e03840dc81350336013c0268d4b1a1a3b546a985831aae0624067830b01c203740ef871b0bb616ea720c07100ee01cc67281111c8233cc0fa91e707a53906023807100ee01cc672811100ea345c06f80dd005206c486681b9026a1d7c3b1826d0e9621640a78d43017607bc1ed80a519fe347c16c82dd26a6349a66ac55b217910e6145807100ee01cc67284391aaa154466a8d5687a7011c90241d981ba00a40ec83d3035d335609780e101ba4ec221cc56f087133260e1922093b71b042a34809808e03bc76044bd8d8a152a21cc07100ee34dc0398ce5087235540c18cff097a17344f044bd80ee01c40398ce508720a2c09780e101ba355c2b385290b76277429986d70a9611bc3758809097910e62a8855d0ac2159c4ee428b99920a2c03b807108724f0469b4439851610e44ed4cc9896e332221cc17d0871334617180a8999301dc14584b11fc210e40be8e44998b21d4378428b8872150c66a8cd1051601cc038856f030612c466293d3199138ee3ff8e2f901a1382713d3ad1c0b4df4220c441249133566688439051638ec294807700e233547278e410a0201cc70280751c5e129c016801d0306387424493b50c32226c71382b12209390603a80771c5e0c741948e351c8210bc9be4e3b8a8610e266bc7cf0709334621c807700e2150c66884b11c7526f63b987e30b65226636b86ea88730a2c2d4807500e601c401584392792335c9ed89bd0a164f2c9ee8d2b19ce346407f831d095215546a68899274e3ae468790e1048e0abc14b8387071235149ea93d70bbd4f560bb93d4a7bb12bc4dec07700e216a40398d5519ca17242a893d913794f6e9e484b1097601dc9db939b0b5201cc0158fc71d5212dc28082b3063a405c9d393b927b205dc79385cd113644129ecc1770bc1430637690c107014f5e06f80dd0e4210629e8c0f705660c7440590db0e76001403e44398872335e03b8cd7096212ec7254cd780ee01c466b8cd488734f449e4843926f94f469e893c980ee4f2425884bb1fd94f2e25884af27954f4614593d108824df29e8c5a90e3605dc2f1937d27a212c425793d580e601c46808ce727a717342aa89bca7a3129c03b93d1276e0f0c9d653d180ee01cc0388cff1aaa174c672855113794f2e0388d5c913b092c88e428b851612c444e53bb84f6181424453b38d1a09d41c28cd99162183a44eccd927664eec145889d097601dc9e58feca79f0c8c3cc53cd8562494a44ec721113a12c403b937d278712ec7e3489d89624e6c15988f0912f01dc03984bb1d510a2e9dd93b319b201dc038802b27920a2c6aa939b1ab212d46a593a71a1a4f2c390937d1a4e0abc478428ba79201c49e1802b095e357425484ff1a9a4e9c68793cb00ea01c468c824700e6339c06f80dd00ce1c842ed937d1a0234ac0f780fd063a0abc1458d4508320e1c14b879d113a444a145c31d03de019c1c4841f052e225c14553cb82ee179a9e4c07700e234dc2578d3aa78f07bc11153c58e7224ba9e1c07700e2356c2578d56a77f037c067835ea77715bc9d9d3bb19b2150c9d984b100e24efc9e0c4a91a694efe9dd817d19b14eee9d984b101c2037403893bb0b82356a9d9d3c119b24efc9d9807702fa266a9e0ccd9277e01dc038817d1a6d4efe9d980e101ba01dc9dd902527334e642a253b38a52336403b80710056150c9cd93bb27654ef63588380a77714a42b389dd0ac226f29d9cd55276e4e9c9d993b8a73701dc03a939b1f294ee625d8f66a76f12ec8134cd98a52129c03b807500e200b400e8cd91c5e33544ed8e4f276e122430c93b31c4d4ede66c93b580ee01c466a84bb0ade392a66cc4b119b1237615988dca7670ac446e53b1a17a170a66cc07119a23364664818319af12bc66b4cd980e201cc10a81890ade)))) (q (q (ReplayFast.packedGroup 6 0x1a0c049808f04ea0bbc3db90a50f7a1b441bf86b50e2547c61b883b2a3cf09bc30451df8e2a151436087028d6f1adc34988f5069e231249ac56b25dd24ce36087008d6f1c5434188c50d6e251c3498691126623d449e892d0f6e09ac42792f90c1e27cc23a90c712551ade35b88c492671a0c047809323bd1ade3418091012a023c04989330d261a4447a893d125a09ac17587b70f6621c442790a90dd623f4304855b08de13cc35b858b25de24d28efc6930d2223d449e826b05d524ce36b8932a3a309ac34692f8a39f0cc415551bb806a008414351b987260aa28bbc24d055144ee2fa86910c3d448e0648492a24303dc70650558d920eda80dd0e900fd3e5e02a91209e9348940c84ec385b646ea706cf4326d936ce1258e0c871b0e346d98ec29e3f042c2f0474f89621d3a77ec6e50be6194277dc10906c5215677d88551ab93bee25893b69b6300fc6d849678d0a183c4b386aa9da304ac7684e4d80e204047264ef1820249d2760c2f30c320a1612782849cf7083497a4e4f81e6140c3994e418d961184713c5ff007537a622b84ed09bd373620d841907d20f926e3c6391e9136c607691229b4f0754822451f9cf60acc28f4a2b8a2616442df4a1b9b4e28ac508826f143528ae133826b1455369e4fd8a0b04ea27f2235c09d00e60ebc1d390cb0d9611ac01d4d91859e0c3a6afc6bf0d8a432c6a9c331054d339e23b92c10a553396345860699c71b542f58da10dd921961b488648bbb1a2c828428b8c5648b209bc5dd051604dc258807300e212bc6734cc98e8e27763f884e0930f070c6a9498383ae02ca4afc0471991256e39a86f085170a2c2eec56f0bb923762c881b0912f45443d8935691270e1c9834521838611c6077921e851704dc258828a871b070c0dd8da6851704dc257828b025e01cc038818908e204dc14584ff112e0e344498521022201c4033814d0e5e1dac047800321ca371c661489380e2037c07f88928a430a2c09780e101ba07f49d88986871b01c409b84710516044427f852100ea346406e8387071235148b2838d11ba34aa1c6c38d08e1237603886a71abd225e03a80711a32037c18e8893a0ce34aa290c07500e23464033843f086234ac6a2831d01fe0e240fd872f077a224a238c137051601cc038801d005611c46718111095213fc7cb8d35112e07f42aa895f1a421484023804d197e4e84684452180e211c4145807319c604449e4813709fe225c0fe855512be348446e876b21ca1484038807319c6044403a8d1501ba033c09a81b90ade090c21a83b11a660e244ad495f80e201cc67180751a2a0c7407f9278912f14842388071112e4f2246ec52108e201c409b93c9051601cc671811103be225e69e85d90bbb14a44f04471896204da213c45909c11006039818c83bf07f40ecc555029d04de03b81df0802266c03b84011fe201dc20081df00ea3e1400e802b01f204dc39d9169262a3d7209bc40103be0a2c03980771d2604442538137112e03e421385d91fde07f428088dd07ee177410a80cf003a09b43ba814d070e257c7d79337086a0f1c238871b03b20fb41f58edb01624c940df8de092bf01dc03a8f8500ce0acc18e939c884f077c2008077051601cc74980f900ea3e1403384271fde07f4280895f1f5e339418e9055273a1cea4afc40103be0a2c03980771d26044409b80f9084e3fbc0fe850111ba037c067923891bb01cc03b8e9300ea3e1403383b11faa0ca41c488930e5d109e2008077026e01cc74988970ab601d47c285a90ace14a44ee88dd084e0fdc1c483b112bd109e03b8faf042a3f5421a8983084e44ec37848dd83be01dc200852900ea23747c24897851601cc2008071025e0632200c13703be01dc1c68d9127863644200828b03be010444b81111b624e6c82a873d21ca371e067801d23a202ca6d8c077276e0104253807727360acc82a873d0f2a4e8c9dc8db1097637c26d8c247005a007417193ba9b23060c09b4d5385c6029266ac1fd0299100609b81df00ee060c200479986a210a23a7c4b7203511c606f80cf005a00741b086950911100625d84b7202d0e3621f937c861307ec9d4413783be0a2c03b81371e1a0e347828401277e0c24702440180ee01cc734811100ea3bec0208db101da1004238874b014a0b6421c8ef10ec245a2238c40100ee01cc7348111008245da200c0771b6203b40398e69022201d477d804101be037406780290372368c0d783c70e9e3c640fd8329071221648c587710562113c7788401083a0d6c16c82f308e23bf23a7c02901ba06bc1e380df019e01dc21793491dfa458c238c07500ee3bec125832301da023c2538067005a00748a887af0f621cfc395874f22d221ac77884711e5646e478f438d851601dc03981371cd2044403a8efb03be03740149055063a1cec3d5826d10b23c641c681b90f3236c46d19349035e3bf41e393188f330a2c0ef813700ee3c341c681b900e639a4088812f00ea3bec82a873b04da216478c87430f8a43f418e82b301ee129c067801d01620b641aa841d1e5601d403b8efb00e201cc66a8ef105fa3bf40c491f10f31335606f80dd24aa494a1c6c07700e639a40888075239e3bea09bc28b03be010403b807500e604dc66a8d53018a07bc0f88e931cee3a1425d852920aa0acc7548eab0e761cf437f90fd21ca) (ReplayFast.packedGroup 6 0xddc1bc803aa8c308c40f481010311517e2fc825ea8bb0ca49e6545ba1ca1d5283ec6d120f94a9643c92a4a8b31b5c36c8bb2a8af11b401d545587be19d436554538abe158c6095451825e49c2886c06b2219513e32e8704a7db05042b9854ca6db05049f6452d8a5a1aec9b6544d86ce0dfaa25c5750a994fd620293f4a893099c1bf54478cae194ca22c5190939510e0978950a6db4db42a55441a0f60a02a1fc575286150f62be9074a877099c9ea54398db24ee2a1bc7e7085150d61a88275132d49c693886ad0d6a25426c2c12f1b0950ce828886f0d72331a9c7c6b1271d1966097855b0cb21bc2a18c1410a994be645892f8839b16940e645858a5e1612a17c5a30b3a30b2628c27504de2a0a617cc2f0b3e167461a4c2f98a2168c617542d8282152aa15c27525b550a637285ff0d95509e13a826f15112e165b9859f1709507e36286c1283d50960ed854aa4e31b349384c4f989e16742d18c30989f30dc2cf8c5297e7313c5f6859f17e5313e2ce85a317d530ce619859f189d508e36b8c40a8431b5436b8c4aa83f0a8c32d541d8d9a4a72a0dc0e50361506636383dea82f14cc2a290bd282b1174a09c061091150460519298a81f2d1c1338aeaa4e34ee439686b124e1503683c8654a817099c573540986e210341ef5405a80a24baa03c5730a8d299e53385a30b4a295aa02c12f2179500e2d185a5148950062d38a0894cf30cc2d38a669c831b9472053ff98be168c61d4a29a7fe2dcc2d38a28a7ff168c2d28a26a7fb14cc9fdc06300be152a96dc6d125b54fe61a6905ca7ef0dc437186caa7eb0ef48f847358e6a1bb29f9c37107cd4fc61378996a7df09d41378a7aa7db08cc0f453e98f9e4fa29f5c84f0fd14fa6358837ea7cf09bc54553e58bd61b548284b578daa2d5a85fc3f7217d4f8e4588384a7c3164c36553df84ea33a667486eea7bb1b5437653db80b602e29ebc27527ab0da41bf4cd799ae1c4a27cc0a309f14b6e96d8712a7a70fa41b8840507c14f2e3608596a793016c05953c3842e45c21c1c8b107054efe1a1830ea77b14ec0d68596a7771a2c67153b98da24a729dbc37126214ed61b8840f07bd4ec684c83df041606c29d6d07f0c1133a61b48ce8a74f44a41c0836917394e8e0728418a5ef0fbc97b53a18d9a1b3c5c9539d826e268a4cec137133925ee09b897aa4931b5c924539b86724e061058416a6e700d4866536d825e0e029abc71d0e354d4e1a18428a6a31aec1bf534d844e03a29a3c3b5266f082409181b0a54f0d4c953531987ee42ca97ec8490e5a21bc85293bd0dd94b4e32e85f325814b1e2f586851d7533f637f8cfca5831b8432852af9dfe17347da46598cb221ba953c92f25fa10a2940c025050d3d267a4818e884b0d6418b43118622109293cc6d7170549d613f8622a4e342941c0526b840203a2884c06b221149a61de83b0925304dc494525f865e0d8a853d0a70709073610b81cca4ab08041215133a2661bc2929c6d916b149262af929ca3af03e48eb52478d9a4a9a91cc06324d148b6077926aa42308440af50f983ee43e2904c0f924211eb60fb87ac930f03ec4c3495f81de257a8c9c0f9232536163428d84a40b01b49a651e781ea08728dcc51924bd1cc607c8730a0a71a148f34e4d812e39326c8c6931b210f4e08983d299a301246684ec583f23b12768c50d26a13b0607992089c030ccc9a34de9808e4a026d3c0f3248d0afe19282be9b4b1414848488d864e2232444c03f1111366e12b91b89abf018c7604c9d89fa37a2515c20d1455322e10688dc8b77011c2dd4c89866a419a492c3c3124932061099164910701ac441488182122202435c0ed10d5272634892c6933f083476849998c6a357a487c0511c0123fe1069270902f0cdc82948158c5638323ddc5970d920f922c4c09101264a7a226c51b067603a21dcc517252109c64cf86b707721c2413886b7133e0ee4644870b0d26162438c8715012a023c04985911916327464087bb016e205c081810507b61132138c6910d261a0c04780931216273413a92af04e10ee635b86d10d060ee43ddc6b7133e09c604a808f0d06481427c846f0a4e205434987150122024c48785e70a9a151410382710a66369c6d286711b351626368868313161a4c2c487130f7a4b4c48f45898d0648142c486930d22024404a808f19120834938924909f211bc4cc87bb0f0e22f40e887b3825e152a2c4c693131616a490286d10d06024404a808f0f664b4c47f886910fe204c854852709f2162440a846f1216243c97748ff8d221a0c384870b1912242c0d488fe8f6716a43688683012202543d987bd0f7242a438989c90b1232244ea8c8b835225e2644c091012a024c64586711911267e91686b6902f205c40987bd133d48b638a92392459492640b87bd133148e648785dea45b20542939204933f1a4c4cf49c98da21c2c434499f8da21a0c434870b0d2223fa4ccc08f0126247c4c989ee91ff023c049897311fe264e13a82ee921f156c90286830ad615b4348890f0d2614944cf899312061b5c13a9360921f14944cc4815a40a1a0c04a808f01261a4c348890f13b209d417787b70f661eec85290a9102a13e423789c90a9604bc1c249c98122025429685330b162722910c24d054948163489204a43f412c1765205936248143498904a40b)) (q (ReplayFast.packedGroup 6 0x1ad4a6a89b8ab0704bc2b990bca237189c4c050c981ea086c73cd11b00fd39de86488f0936b01dc03a8073026e26d42b386e30dc225ac4d1857113863e544f888f1052639dc73c4f9580ee01d42aa855113e223c41498f94ab0301dc03884d8936b278429389b4aaff037401492a30e360fc40d7557d80ea01cc36386bf076d55ee68a862b1a6d55e6265854a9cef153c73b438b86de0fe41c5557780ee01d403986e52aa61b1c1dd52a187d64a8225ec695097a188aabad2ab059e5062955c6932555241e2418906aae71934a854987808e261a8c9c4ff232539361098e4c9b230fac6c84cd181e233426f4c0ef1bd1553e34a954ea7431b449d050498dc64122432c6d110c9100e1968402a72b01b49ca472f80d61cbaab8c72122794ebe03593aeaadf07bca945277896e011403f487da32612c4845887d002e001493b556d80aa42e2ab5c35906ae03a2ab4c59f0e59559e3bb9324847308e43765565866a4d0a2eac2170b4a1752ab1c2f3085e0f8a212c0ad0849205e33d88170cb55586a99835eaabf05641db402787da026404d80d701b248dc0134b85820202d25b8cb71170955762fb84810c39556e0ad818eaab31b1c35f83b4aaaf1ddc39e4471808e07c4238464b8c961b2aaaac213082d554e3728656aa37518ca8d55518a6614dc866551ba082546c01d554f8bf209f430f554d84024332aa5cf81056234caaa4c03b034a519a9c5d38b0e69551e0458188aa8b05044fc55438e162d72aa0c7090e162f6aa9fc4810a6a152aa9ed53d17b2167c5e8553d8b3a168c5e7553b8132026c1f255398e2e07a29b9d37305ad54ae04e952aaa6f084c1f0553587f22d62a6cc1a729b154ce19783350cf5543e2fa950eaa633eac6ee82e31eb5543e30f950f2a5f018c30e4ec180963b02a46c6c704a25232a96c20b21994a4e01a9292aa57117401d55298222053aa93c46909d554962b7854caa4734ec7d982b31f1154861d981730775547e19e82a683b7075c0ed8190aa3b15549a741a38346165aa8dd4f9027a0fb4a8cc1a5025a05b40f155178dca543436554eda9da2a42a78c04100fd4dee5598ac107f22b32684d4f11a124dec79e551584ce0adaa89c267224d54461db81270d9540aea8683b2932b2654815550f8bea19fc8ae861eaa1b0dcca8654df80ea037ca6f55038422063aa78d50329e154361ba803a9a933f046a482b31f25234e09b88d2aa170cfc15353d180da4f42a84cf8b1a7a3ed474b887b1e25541e7c48f5f056234eaa82c5b92a021702a81c2b5055e3452a80c1a3044e078aa7fc9e113a616ac4e154fd9a7e3edca7dc2b31f1953e6820803b027a151aa7bc1e903ce089c86654f58d920ecaa79cfd91f66107c78854f19ee64dec69054ef86f61182a76d127156953ae08f81210d9553a62a3818303d14d36118934ca9cf081420b54e587820eca5cdc36b06d22e6aa71c45d29c3145427554df80e6037420b83b0a9bb02b40f24dcb845603a40568dcaa9b71b5c57054d98a76165aa6ac68728395086a1086ec932f0fe44cb5425827a078a3ddc6871c2910261f985f50d260b3c33d8409284a06a43dd83e30682084c91b54d38a52149c6025425a84a10242fa8693059e19ec33f851509d611a422e861d07e61c6c39186f90a89509634985f5059e19fc33d851509d61174234856f0a8940ce3d5878a881317d434982cf0cf619fc04e94d720660b3c2fa86930cfe19ec28a94d329aa1b241f9809d09d600b422e840707c606840748357284a0c4a203c407081140cea6983f303521eec1f190332461535e3498d98a9ab02741f9909907be06840d4840701d200b427554d387e602b41ac8312a9a3145c26c4cd999b20dfaa18c46f2861533e0d4859aa99b0b8c6d854cb9f661a9c7ff50af87da42baa64c0d301a21062a63c2350bcd53161998418a9871b5c39a53518f9e4d422c3c58710fd52fe37094bea98309d45b754bf8e3a15dc86244d788de135a924c6cd24914c0e9818420a97b156c95a538fa71e1822a5dc6c50a6a511a713c5fd1c4d33166628608a9730d442e88428a96f11bc2a648358abe20d2a5ac7b50fcd52ce8a1852a998b210c66248978636225aa58c6df188d52be56a859f15c552b64279332a7cf09d49f354ab8326078a9f3d3e7161552a61a986aaa94f2124a52c7e70f31528e2be8c16a9431b24a4fc141293b15d42a3549b84ce2bb290fc351243d5266a458420a92f0a4c317525b8352496aa4ac26f06d24e42a49c82310fd524623384a4a91f0cfc767548d8c3a018c140548b8e6e1faa41ac6d7106952261a786aaa15343943ff4587a152161aa43c05d03cd52161338ae4a9070f04382546da8da166a978c3e525e20f82a40c3510d554aa60c192a8a81f0da4a07837e96372b1c58d835315052b1e1a88ac6a8ff093432b4ac7869e2b1aa3ec33f054951ee1b4907c8c4317cc310530f83c6079c08180b4a54b17cc987529da54a1f3c1bf86b50d624a72a3cc6b506fd51de1a782e8a8eb0d3421040278132009ca3350319e6617348185473a8c60f7aa38c6d90daa2f125b4c5270a522da2858d0b126b2079aa37c55f16d551b628985c0a5e7151438a92f2a8d72e242d58b82a8d31b348994b718b4616745b8546787c20f8c04d9462a8cb026404d83e29e3b17242e98f1c9e373c6c2e69010a8c7) (q (ReplayFast.packedGroup 6 0x53aea75803aab57166c73d8594ab5309d489955a78d96196c86595a6a3db008c8f655a7867a0e8c15255a580b202e2ad1c26f2265559628d9564aa6f146c289927c9e8f0834a9b4e41aa1a390268dcf471a3634427a3cf4705660ac47ac4f479e8e0ad47be55a18b9a0882acfc06901ee0c6c065559d807200c4015802307da51ca3e0d505056a1f02412c11103de2092849c45709c2424c23c4b8580a22e12acdc0610a894f869f083e4ab2f1b6437654f58d260b3c1f183df0d8e04a4645867e9b3f53d4acb8d9e8bdb0b8c078801900121e6c3a48795014a334413d85a70d0a17b42398ebaab3304740908596a9eb070c6cf531f8d8253d290ac24d07524c7a40ac50d1029387e076808087171b74149838a9b5b36b46bb4e13a42a1a8a708cd7b1c2606f470f4dad9c3a06f47084d9f9b5a06ec6cf5597837e3af25aacaef154209d45444b0d84ce09ac5c94af795ee2d541338b0c95ef09bc1358af6aa0b010ca825595808601fa3e1c7910f85564e15582a7073e432aac8c0330911563e01f80a4ab1b04640a7528da0f64a32ac5c11903350b4635082d10cf556268d480e8ab0f0fc40f2558584ba0b5aac1c5130b223b52ac0c5131da9559e12a863b054d555e2d7810f2a1315fc0d847c18f820d52877c31f21dd39760f88e5caa0b0ad403e54ff8aa61592a77c4590a0a1242a21c03f00fd50ce390856f0322178c0c48547077a501e1088e0aa71f00849c753cb86de0f329dcc20d035d0a263098288a71f00dc2445319807200dca77514983de45240a6530181260c6c16d87bea5b30e0c98047fb8ff61d428ffc055050e0a0478ec6950c393c6e38e85e694d303f48ff4a359e3a3c6a504ca3514120a4c534512d8be644b2962c255066e0a92953c51108c61292941c33523064182915c4af245520d63488834a4e3143c34e438f80d601b41c752698ade317a8bec33f055544ce89986af271d44cea1986eca24316ac96c50f590f22262144c0630511430e34286cf26c21abc35693aca0e7144c275503ba0821512205c22d0816111a817c4e90b293e561de8233088d3e462d088489d631b342d391329cef018ca954e058e2e0504a824df98b063b4a6cdc31d224131c610081ae98df081487a4c6980d245f24f8d0cb0551274e320924e9373010408981bb01ea066caab807e936b366c252949100720e7c15449a383fa1544a94497b8a164b9a4a9c4ff0aa64b9a493c50508b2123a45dc11303da066a21bc123191510b621b842d0e3505560fe8154911f1154255847690f716ec9418882906b17d433d48239f120e247ec46a981ee02022b3c26f2721019e0338219826e15cc4d140e18bf64aaa033c06700e601c40c4821501c227d410c856681c3270c4f0855f01c1086685e94fe81c3226443b8847217a53fc96c89d280cf00b44a480671386038409789e100ea01cc0a088bb043227d436b895111320d9c1b4887912d61fbc1de83bb2632262210cc9e1124a0f044c4896b11e2085c95340e193c201dc039855f13ea159c0bb85510a9e172c7344067938600b44f0807300e2019c2af89f5124a0504839818e80cf270c07080dd0b821aa403b80731d2e3fec2a98fee805b1b0410c949f005a41cc10c80670ab601cc038818f0dee04dcac089a28433278403393cb13e9019e03382190ace27d210cc9c30432019c4fa46a980ee01cc7f685551d29086637186e112d604dc4d1857d13e201d40398f951ced019e0168989043253fc4f08219129200b403382170d8216a436986eb10de1f5c3e481371346254c36088bb258a208ca6f4067843225243548066904726d447846a98b8e2782033c6d313c21bac43c87ef084610a418f81ff0d8216a443787830fae208c09b86cd00e2019c28080ff10161cec3548353253a4ee4938804d010231a4637818318e1208e94d888e8ab3168c424421993c200b407080dd1386249c2e08989070e1b4c37588790fde01d40398071129208642118421042a0d0ca84839b1f22351c43d8ea084331b4c3758877108e175445d8219070e21b4411886f0fae1f2403a807307ee0ec447889b513a614bc41a855903ea44044bd876b07f6559a4dac6c1258a25dc2cb91272a26064c130826f123a4a7c4f683f30d2a0af4702830e92f71bac436882310de20cc29788352076156404884fd2219249e4a4892713c21b4c3758877108e175409b802d0d82254c4d1421990f21fbc10c80ff085114c608885310ab1254e03980710ae64ad483988a903120da4a214927805a1b4c360807300e2249c4a9897b06d215cc95a907321862542016c9b524d226e407080dd0b821b04067807700ea01cc0388067005a00a400e939d094e15cc7cc8eb11ab6409495a84eb016606c48178df91dce025422c8505007e03b40fa807f0e761ff4136880b09220a548804991826e26424dac9b527962782934c9e1136a49a49e5c55f138549a69e58949136a1b4c934939d12d615cc1b49443217949a606e807300e200a41de9269080a06bc1198141030d4f2e07080dd0b824f2a934c07500e649a244ac141280d223e4478589258a2252a6ac36b079926e64e189e1136a157c4a486c1026e22644d1886f0f9253544bb870b225204bc2a58483137227b42d1868b249153564da89e10abe04dc4d194ff0b52252436986c1258a22ec2d2958312a2) (ReplayFast.packedGroup 6 0x59f41938d732d4f48746c056a58072035425256a389fa13fcb50cd79254e35da8cdc09303de0c8c15893cd220a4ea41c385010a0635c46b98d7d1b021f062178c8085b70c6c16d87c123364542b4fc5552cc55a760fe81f31ac6359c0b4966f19655a6eb21903d2d3318ec6bf51f3842619dc8f956979ae21dec6b4569589921904985849ead27007c04e80cd1af235fc04584c921d635dab48c6270d455a3e038810901d15a366b3902b070e01a403c80eb03220e741de83991ad635cc19481f110164f340498d692d1735b4b44c2f306b958ae6be962b0a9e59e46bd5687837206bab15cd7d2c561ff481580eb091e004c0048d7100fe0e741cc873f1ad648146b9568583e20c7c405567d81260c94889502ba05659e4b3e968382d635c2b40c4ff09fa140c6bb8d792cff3604b1992a6acf305cc6b8502b82de01cc27f84fd0a0635dc6bc8d81013a118c95390792cf21b943268087205559f627d819107420e546bf84ff0a0635dc6c08639292159ee14b90e7010559e627d809d09fe14042818d771afa3604231849d011248c2b3ac2b12c9735c41ce8d6aa6271184989563180ea541403e8d69007a0934022803b08c235d2875d67101fa085422c806f09fa02548758d6f2ace59d4407911303d607bc0f68d631aca13f4271857f266e58c40db50eb81fa116427e807102124564998964b1afa43ac0f881ef03da35cc6b18d6502e202646bd92312456360440e8801092218ac98483a91ad543ae8ac9331021258e407e806f09fa02542e9922b1032207c4058791063243ac111564ba2b24cc407e84fd0b9a14ac40e88012c9559de3518d80aceb59d40f796251ac559d6ab3806f012a13f407e880b1032116440084910c4e58dc07e84fd1af648ac99886a7099e558c6c0967381a60354351556786320c6c18e83211ada35acab38d80ac930c7427f806f01fe146c28a8d7d1af20254b248d6703e6444c400964b2ce312bcb1c564b924e15542a78d6302e235eab24c09509fe01bcb26964b1002444c0fe9648acdf59346b780ff056a010c040873b0ffa59ac6c0851b0a2a35f46bc89270aaa153c6b1966d82da35eab35c6a71add59a60838cb32c9a0ad40219650accf095412683eb244d59962178d70acc7057c6b156618a063602b2fd65f00465974045565f81aa596cb2ec4c91afd596e01c849cacb3127406a808aacaf4514b2ac43f1ae1594e3538d80ac97249cb2485532c95594607c8080ac9f05fc6b8564d896212bc659964b830235eab24c1691ac5591e1ce8d70ac8b4b14b21c3971ae159068808d64ac7f130cab1489d81262272b1ec3872c7735b49838d64ac7335ecb1bc1851ae158d607f832b056620562588814922f000c0088916ac6718e46bf518ba316358ab18c3ed03d158beb138d70ac5b4d7c6b6562b9ae258a60b78173196612cc6bd562782d6359c0f693091ac958960b78d70ac471f64a6a463787a20fcc85146318c6e18c2b10c4c11b8d587e1f980ad03d14bd62a392b525e9353625484b11a9958762e985c91de9367e2e98eea9143367c4504be198022f841fc8bc4962b2f0c5ff83f917bd2c465908b1107f22c52377c6ef1785586e07a821aac0b0facb024d879b0e0b7c16d8d8a9b0f361c16e8e70ac3302cc186561789ea13b46bc56158a3255cc32680390949584e0f7855302a55846088872ea6d303b49b4560f8a321292b06d35f26b60c52b05d0db275e582600b848eac0f3d8c7c682b11a7d581684c820b07bd580e11785e08bc708bc2f15601a91a0a0a6cec2611b2116fe2df8d9d01d157fe09481ae97af2f5c5db83f917e157f654893ef159157ee34782eea2e71c2c5e6419982321d2c3a3874d220e1dd43c8910122e60662afcc4b109523542afbc1092ac7015c0454e1187de02641de95630329272e04e809b01320f9c364859a871b0e3470848e7abb6239a4d6c56b259d26ae4e589ad0b3a26aa4e5c59f0b46272aa49c56b0a8d155ea498556abeb1c5c863553b87d254ea4b7c69312dd57ce01984a4abe31b0c3638650a78716949e14dad86e254ea6d1c09b01320dc484c4cbb9b4636b265cccbb2be232e416d8cbcabe30b7416f8d06abdf06f410e55ed90021242af5c0db01ae170268ec09b013234161f483e2997732ec68282e31a3957a61b1830cabcf00e401b837aa773166c9dc859497b31c44ad14a3f947e2f642d28a3c947f16842ce8a3eabcb29942d28c52abc70facaf082cb28e5578601d81ad28cd577e2d185a7147d57762fa8037059e0de49559217213214540d684eaabb7026c04e9216a4eb1a542439274abb30b3c1f58d912baf0c5408280b2abab0db40988380aba7169442455d18d0a1aaaae7c3410cf5573628a91e2ab9705b41da4cc7909a331c35c860aa817164483b4c518222054214dc24705620a6a5c5ca7104de283a466c6d911992a6e54d8b8b04d62c0a5a1cc5128162d0a827c685209d572635c837eab8f1ff441355c583524f4a841c6850c1e214c3e794792105570e3429132a33f467c49355a98d1a56a2ae0c2cf1b8556fe18e8298ab7b1ff43f955bb83f654a2adcc0f924ed309e3428687184d56de36c8238ab6b040426c488f809e223aad9c6e5077556c634995af8bf619eaa4bc6dd292d5156898951491ff0f7447f9454a77f0fe481f8421057a4efaad6c70b20b9))))) (q (q (q (ReplayFast.packedGroup 6 0x2b7627f807b1ad6593c1008207040a32cc6b28d7d1ae603e42aa907083a713fc03d8d6b0aa6074c6b3964f040208146598d651ae603e483841d38aa612bc2e981d30ca31dcc417856483a701ec6b5961303a6194255dd6251965143e2858d770a1e141c6c08d7908c6371a55cd0e9010526d69488d74907f19dc6b6478980f635ac03681eb220602446b282090416462c6b94651871235ca201c6771af108b607d80f703b3359cb278cb283a707ac107820b0426358c98e81d91af90576107820b2c82358a03dc1d300f632ccb2389b480f705740e982031ace03d41048d65041e35cc03d80d101c601f439d87430f561f1411682a5258a09141268d6d1ad23b0c15f91791add08b6b2381d282bb074c07180dd01ae010c0228d691aea093415382a50dca0e9c0ae931283a708b40e942e18c820a9a0e9cd63196620fc0e9422dac6e19420e9cd67040a35cc1038d7d0402359407181d3054a5b941c38d812202143c19687712daa113c07b840283a7359c1028d730402359403d80e501c6037406b8c7318ea095c12682551ad235b41f383c9045e4d341168abb14022ad42d281d30f121e1c38987ed05c229e49a9830c907f32cc03d80f515723604b72824d04aa35a46b6804300fa1cec3a1826d0f8a2b746b98ec3107d2b760f5820b2d964c740a74ab99966140c55c80432db635a255cc07b2dbe03d40f58ab900fa003c9ae4ab980d201ec0f580f52dbe45ac8818d65065a082c6b94651936a593c0c58393073e194423396448ca3593c0c58d7b1ac6359c03d8d770aa619446be85cb2c062b72328cd77136a0e7c1c9839700f62ae412a935f2dca189c2fd8d812212194255cc20d1aca35cc55c8d6c936b01ec07182a5258a095cb2f8d6d1aee26d46b18d71030a35ec2a99227042608346b98d6515730f9c1e48ab8a44f01ec96280e3054a095cb2f8d77136a358c6b881851af6154cb278d671afa172c2f08adc936b35b41078209042205c46b98d6507ce35f46bd83c90a9e2ae203dc9b51ac6589403d49b5a44e26d403d56758ee6201c249522781c60a9401c807b244e5916b4a8d7ea44f038c15596991aee038c152802301a201ec04592c51ada024c0f58d810a1a0c9c6bf84a72c9e359c26896e11af526d64da86271afe18ec3208d811aee442606890691aea0e1cb278d670a1a115407e84a9221212446b988030416084c845931d02aa35f24dac0d101c60a9c155802300720e1c0458d7f2c9e359c26890692d2a35ec6ba8d772c2642344a9407b83d6038c659807b26aa4d7c1558d69244e35b41c396751b02024c1938d631ae20e5c4da8d672d4603e4100931d0e5d01ee6bf8cb300d207ac06880e30c4e18ec320863f1b0235dc286807b1ac6083c10482031ae635946b3832d012203d44c087551aea4454b2282a5258a09146b682bf05b20d3c1af8d6eac8b037406b82a32cea0e9c0ae93131ad101ee6bf863b1b0219046bb850d19665ba403d8d7d0426081cb2256e99966034407182a5049a35a415a8d6f06c632cc6b882b51ade10fc2179645936a359a03dcd770aaa360431381eb070e054c3b988072dc6125403d8013002e1cbc19683272c8a35cab73d08d02a55b960719699054d489e6b482b5107f35fc9138d6e8b67153c4bd85b3107e200a201c4031add5b8e2aa8492adbf0e1c9628d6d064e024c07182a5049a35a401182ab03d603446b896df0116597c0c284a71aee35ec28696e18aa603f4b0556df996644146bf850d0c8235da4dacd7f196603d46b981eb01c601a44da838724420a9496282ab1ad2096412b8d6d0c4e190431f863b0d9635dc6c0850d2cfa260439f8d752b2a12cc29e8d7a936b35fc65980f51ae60394b6d8d69056a35bc6b892271b0244246bb86411369489e06880e30c7648fc1b1935f07de489a884c1eb065a143488485551afa08346b2931d2dbb02443975109a75e442404980131ada1254313935eadb735fc65980f501c6093479f93551aee189c31d8d810a1a260498b8d74adb34b140498d6cadaf0bcc1af56d5823202440f580e30ead5b4e1c382a4ad9f03e463456c98c8235fa0a4c2551ada024c1268d691ac65b2419e85551afa084c12286272d9e5b4c0a48d78ada70a8c12a8257067a084c8d485911b995b462c6932cad9f35a46b185531af615546be8245006200ac07485131af20524b66d6371965052622c806f008645fc39887ff02921ca2b65d69904aa35b41268d69007200c4015960f1aee15542a98d7d1af6146c918919b21e60432b64c2551ada09346b48039006200ac1938d812d8e48c46be85551aee1934b0756c7864e360418d8d6f2d32466ab62c20f02bd5916b228d6cad8746bc96256c1a58a35b2b5fc553029a35ec0f781831acd46be0848331235e35c2b5ec24d26295aee198935b055659d46b456b9821646b2b5bc3a72d6b410436556b389fa115c27056b18682371c28c803301d15abe20f8222ad5b0cc46b796ab867e594ab54c1fb00d60e248fc911322321e7400a829ea3f3003c00891f8ad4b107c405878b0eb6113c1c3839d24fe47146b183c71aca1cbcb0d810f2d0d0ea60f781f11ac60ea46b950e7a1ce02028cdd6a301d60424659810b1ace466c6b580d32d5235dcb5282a6ad53042c6b38109196607bc049806901d612c443e85552b2a35f439d873f1016) (ReplayFast.packedGroup 6 0x4c761b9941f2851456e0f7810f000a4c74b43915aa6a707ec39f806b03b259f46b6873b0ffa003c00b880b06520c7c6b58d6f2d8632cc9af86270c9a21cc6bb534f83f601ac0ec92e7268a1cec39f87fd04da05340078017247a3604b0a8d7709fe21ccb3e86272c594d160ec92771aea118403f84a7096235dc6bf864109414b9e0fd806b03b2000c0048005008605346b48773220e4d6c403862710e635dc3268d81247b140c1969112a33701b46b680930e76202c6b8911b9ae607ec6b181f10d5305ac6b345b385661aa226ac5cd03e635dc27f8d7f09a216cc6bd446b9aea35dc22a84ff00de027425381d900f6144c88d8d81247a359c235807102125a3c8c89197066635ac6b68d730c5607c4af6967c88d70274289911b1b0235dc6ba807b1966135497386270c5635ac9ad8331232226646b4806526be473c1538d6d006a00e48cd96d108d6358a973c4ff03b2260291ecd7709fe35d40ec807b2c9e042c65991911ad618ac4c0511b9aee35d419a911b2cae359a88dc07b0a260cd4b478cb309fe076488d84ff00de076433b921d1ada35cc04981f1064a45e2914c8071aea129c2e981d9245235dc03784ff08aa4b9c35384910a9e36043138d7d0cee48746b68d73012607c4877c41f21dd48a6353967ea42718e495351fd83b235e4b0b84fd0a5545ee28c807b066a5a3c00f88811afd1d4e04a850103b2593c6b3807100f615449ca8d730ea635bc08496b11afd1d4e2a8806d012a07cc28085d303b201ec18e87530eba4d3c86d81b90fc6555c6b2501b81ea01fa768c6971ae2419c9a2832f2b6126d64da81ff03e635cc6b39665247926d625881d90a1a01bc19380930196202c3ae908b0e76201c76889b50c5635ac9ad91cf1ad20e1c02180812d76358c2aa960902a926d604983270a1a01bc0ec875d100e202c39d84b113693b4603781d90eba201c405873b0962189c4dad17b10e52636198835f09fe144c3288d7922fe2014420898d1ada0c9c34e498d86620b642898d7922fe1ffc88a898d05f254da4c6d35f054e35b41228859864e0b02328c6270ca235ac19891cf06c60d7c1f7960d0d2a19941df8d708ca3189c3158d810a364182107d3af091d074e9068d7f02bb00944408d6f2ace593c6b380fb08c635e404a845b1aea119401b807b2c2e13f4b1b8d7b0ba612d4295898d10362064406880b2d0a32740f781ed1ae615fc6b18d652432057c9db952c818701ec18c83212d1e35ba03dc0c3196601ec25380d11ae206146bd9563096a35d2061c07b03a635dc07284bb096e26d46bd407b83b2074c6bb807b1ad6030c281850109fa36046be8d790422084c10684631ac635cc6b2838902ba32cc880908b1afe1d04b108205a4ee35d20aec0c309fa35e40e98d7702ba35ec0f5c4c720f1057603d8d6b018614046be82131ae608446b18389040e359c106931d03b2174c80d9148818707ac1028d67018635cc107820b0426358c98e8d7d0b9a05746bd85510ca2053a0aec8592d99030e0ec815d10b232cc06182051ace01ec6b5806d03d60ca406587911da2358c1088d7d0b9a088c80dc0d101c6107420f83631add3b4603d8d6b00da076406181eb0652444c3ce8389053e005439740c383b2074c6bb807b1ad6039404a8091018635e46b284630412082c1068d631ae635f4b548551093a131c6bd485983b201ec6b58ed10122000c0078d650412082c6b18d7320362162768cd7f040a359c0ec81d31aee01ec6b580e51da2360431c924f1aea47f419483231ae635b410986771afa49dcb0b85cd242547f607281d31aee3b446c08639249e35d40ec807b1ad601b40f59179a226442639f92769da307640e98d7700f635ac03681eb01ca0cac889873f24ee35d43c4c45b23f908160ec807b1ad607ac1018201040a44246b141d981f203f40ec415d8c4e074c6bb815d1966593c6b387890986131c6ba8d7b0ba6074c6bb92a71af2585c22b852b157338bc40d478983a635dc07284a282bb1e2403d8d6b06520a541488d73157205723c4c62703a635dc07287891aea3b0e9278d7e8f1301ec6b5806d03d6011493b87890e760a4c136880b0122003c6b2814d0412358a0e9c07b1ad601b40f580e501c613fc0e98d63041e082410882031ae635946be8d670652024407e911310023b0c65984b11da245e42a78d7b24523604b48849108aa35fc2658d74a4533b0c65984b100f635ac03681d31ac6080c6b380fd09fe08246b2809103d6083c6b9832922261cfc400862b23eb01fc0048490a2f301ec6b581d31ac6083c6b9832903d608246b280910406359c07e806d1d8632cc25884ff222620048bc91f50c5648a46c051f59c1a124415884551ad235c46bf91f51ae948a607280e32d213b4603d8d6b03a6358c1078d73065207ac1048d650122080c6b380fd00da3b0c65984b109fe444c40080e501c63b42761c1d31ac63b0c0b89178a44f12a4914517983a6358c1018d67042235f42e68d7b0bc212bc2a78c0c9d8713fc0e98d630412359404881eb00f635ac03682031ace03f41078d730652444c40082111afa039407184a71d8635ec2a78ed189263b4456ec6272ced074e27f807b1ad607ac56e8d6701fa074c2aa8d7d04260834884cd731aca4c7419483892db93b0e2688d7e83a72b746b384ff01fa21f465981d32c71)) (q (ReplayFast.packedGroup 6 0x354e0ec966b0c9e358c3be8d6b276e35c41c48d731aa601ecaf64d53840a35dc286864f1ac607d404880bd021e0e1c0ec872e8efb00d4768877d045a354c6b7477d83263b44a9b80350efa4cb2a9bc2051aee193c014802f006a01ec27d850d0a1636046be833f055a03a41ba812d0a7646a2768c0351da20cf4a0fd64305493b460ec8d731afe18ec6c086351da24ede1028d770a1a4cb63278d63012207d48cac10f017a1cba768c2051aee3604286864f1ac607d4048806b017a043c01b8035070e3b446b7822d054a4b143aa80e71ada1ddc1e4819f157715fc9964205a83e32cc55d8627040a0e1c3278d63017a00dc014802f2a6e35ac1c48d731ae2465405d81fd03de07d46be8d671aca145c21893071c0235b46b7824b05660a6487e873b2c0546563278d63040a54dc6b58d71071235cca0f8cb3276e2aec3138387017a01ecaab91951ade57b62178418a32b507c65993b71576189c05e8037045a0accb298519093a129c48b9194aaaf0ccc19c8d6f1ada08b4159889caa6f5b2455d541facba00dc0109658a76f2aec2819229ac66360255dc037157612928fec6a72d4d42261ed8d6c9577193c6b180bd021e13ec28b85111afa35e40fe809503b2436c0ec864f1ac601ac27d85171afa07f405e85111af20254405873b006e15442508d7b097e131c6ba92771965081610285171afa193c6b184fb03fa076408780bd0a2235e404a872e840b00dc102849c8b6701fc003829e840b4224845874123fa32cc1028d6b0b6635bc11692771aea19364e98d7e8b6700d455d83310c9908168fe8cb32112422c3a0877121c2129c05e85b3040a35bc05f8abaa3fb42243b98821094e593c26184c71ace35d46bd85d323fa48a46b78abb22f65982102cd7f098208128eed1dd010116ce15985b323bb001c14b50898c9e358c84480c703ea3594094812b157635bc01b84a50c86594a844c64f1ac6043c0a64abb8c9e358c03580bd006e42241988333065e35ac6b98d6d03f6024c55d81d9222543b68768db2a113193c6b180bd021e00dc014802f00f603a4b4780eb021632cc6b381ef029a1cbc845809100061d046b2807f025204ac25390891afd19362818d810c9a0a9a768c331006a5b4a55dc79d23ba36ca3bec38705511aa63be844f0f621de43ce824b07120afc14b834d2389193e01b86a91b023b44a0f864f0d52360419a8d6f067e35ac55d81231aca0d046b9833b1ada0f24125822d017a35c40b78cb32c52020c39d87ab05892aee1598aba9da31aa46c08127024a57b2354d5370c9e048c6b28091024e049405e86a71ade0cc4aab86a92c4a32cc6bf8ed1210e35da768cd6b00da14343aa80f51da2359a354d5570c9e1a9c6b783311ad601b40918d652a6e024405e93b70eaa58946b88cb301ea1aa2aabc1231aca193c3538d6f066635cc1978d6d07920cc46b5824b017a555ab01c083094e1272a9bc64f01ce034c0918d65024e049401b8029005e07e40f681f71afa359c6b992312c9e380419e8d81196635bc6b595372c6a35daa9bcd7f210e12929d7cd790c4e4a9a762c3c71d89193e017802900f6193c07493af1ae654dc6c086a71ade35c41cc842f299154de3278d7f024e049431886a2a1230e646b8464f83b24ebc6b9864f1ae20e64b13464f89f603549d78d730c9e35ac03681231aca024405e875d102242446c086a71ade59941b1509189f6146428d85151aee35f48488d78a75f193c6b5806d0246359404880bd03ee4ebc0ec953709f6146428d85150eba35dc6be8d79102242462c19090aa6f4ebc09381252a6e57b63188d7eaaaf445416255378d464ebaa0fd60f1aed4ebe0ec8d81275e048c6b28091017a07dc3278d6b00da4edc3ae88110eb6210401b941f1afa54dc3158d771afe4a9c2508d790982160c64e8d74aa6f02f4938541fa76e00dc90d8d771ae2193c6b5862b00da048c6b28091017a07dc889873f100205bcb1491f519654ede28685092d414ebe6c0864f1ad601b409185030c4e36046b281f7012202f434ec75b10821a72327d647275d191e323864f0d9502f69db8d81017a5a6405e8319006a0a9a9dbc0bd063200d4152832d1ae6590c05e53af806a0a92961cec51af131be25896711965192e322864a86b3170c6be40bd9ad60c8c6b683291ae60d641ed80bd0656360403d8c6f1afa428e8f9853b0b8531be6b583231ada0cac6c086771af20ca46b9835907b635941e3831d1ade01ec0178319017a5a3c65980291c02359c064810f006e160c76287790efe1cfc40884e3001211646bb9445094e406a1accd6b063a35bc03d802f063202f41948d73005203a41918d6d006a428c1ac92c2817b35ac1918d6d063a35bc1948d730656360405e8319021e01ec28d8d7d275e106c6378417070e0dd46b3841d085e19d42e69511075a45246b153af8656360428a8d790a3235dc22c851b1afa0c8c6b683291ae6032408783c707b635942c18ec50efe2044271533183fe589c1cc8d72a2f307f40f98d632d06359a8b4c0690a0207648bc4ab98072129495384a11af2145c6be84fb1afe131426484c11af632cc6ba93310b92115c55c910e91031a5c12280230c4e17fc9d783870dca0a8c3298d6b11020cac14f8cb321fa1cec0ec927722d235d46b48619098247b29d7c03500f6057a9cac6651afd) (q (ReplayFast.packedGroup 6 0x30c8ac8d752c9e359c2648d7709aa43ac6be846b1af1030e8ac8d752c4a358c0c28d7b0186154c2a88d7703a635f2061cd7b096a593c6b385d30a060764b128d6303de30342f081d31aee43ac22a820f1af2144c06147df8a2a0cd4b4747dd835e35923bec1ef0aa6083a287c4ff09524732102cd771ad608146b4850f2ca5081618e806f03b213ec06a802f00f61a9c6c085150a3635e46be809508b231bc102875b1016444c870873b100235fc247969f0a9e0e1c6bd91dd24c632ca102c1f303fa359c6b1964f040a32cc49388070e8a020a287c31d068614546bc851b1afa31bc04a81d909f6592465980432cde31a40f98d66889f0d0c6c085151af2146c6be809500de076427d824d04aa35a46b6831b2d3a1d6c3d8930c85c335fc55c82e0875f227428b8d6f094a00e4a859652875335c41d4877d1add0ea619282bd01260ea407a838700ea01a4017807b06860ebc15a8d711afe35a4b52824d09f6113c3ef807f0a1e35d403187dc8fbf13ec03a802f007a01146ba87ddaa56274c6bc85051aed113e20f873b089e1f741e3927e8a1f129c256850f1aee35f43209218889f00bc03d873b0e821f743c891c52c365a1c6b243af87520e1c6b7822d005e01ecb218d73083e113c1d78d71073a0e7c1c98d632c62456c9ae444f9ae635b404c8d6527e60f2446843af87520e1c116802f078e0dc493f87df089e1cfc8859631075e358a44ed1cf0f7f35c43bec387073a0e5c1cf83931ac64d3c6b94757856608b48c7464f9ac607ec8c546378bea188a201c55502e6358a1acc1f12d5d0cde19f863b1b510a3e22d9620840b153cb364155acaa359a0a5c331283d02f69a493050c6e1a4c18b402f806e08146bb83591aca00bc27d850b0a0a35f46e68d78805f00bc3ab8d66805f08146bb83371ad659340178029051e36040aa8d7d2aca35bc3be964f1966366c313864f1ac602f4035814b03b2100c8f481fb243a35ca3bec28f1b020cdc6b581551afa00a401787571ace593cab28cb3056635ba3abc28f1b02100c0ec814b0c9e358c05e810f03de436a147c1551afa0a3c0ec814b040a35dc3278d63017a043c017807b0d4e35bc3ab8d6703de21f4659968f0a2635e404a90da8eaf0a3c3538d6f0296193c6b183371ad6076405e82051aee18ac6a9428f82960cdc6b582051aee193c6b180bd03b20a3c6c0862b2d5235cc199966a851f052c19b8d6b0c9e358c05e810f06820cec6b98d6d03f60e248d0414b83b208146bb864f1ac6154c6bd83371ad605546be83591aca043c14781ef0296359cb2785d923f232cc88c8d811af218ac22c88731006422cb5f8d70851f46546b9828f06660d04b298d6e851f43b43278d63066e35ac3ab8d71070e46546b982051aee154c6bd81551afa0d646b2806b017a01ec3aa9115235e1efc147877d1ade10bc98384111ada0f1c8a882d906b91df6159877c8f7f0cdc6b583591aca193c6b1806b017a00d444e911d1ada091c1ed9305260e35a499d82d9083a1efc6b751af8c4e18acb5351958c9e358c19b8d6b07121d5e3ab864f1ac602f4087872f21db05546be83591aca00a4017807b012a35e428985912b111d5e0aa8d7d06b2359403d80e70eae02546bc8da58b22170a3abc64f232a358a19bc1551afa1d5c19b8d6d012602f41988d6f045a193c6b1806b067a35cc0fd875d10223694073807b0b8536961ac8d65040a35dc2bf85911b4a35e23abc1d906b2359409581290c9e358c05e810f006a1d5c659964f1ace07bc8768d810c96100c15683870e5d43b601a82a5235e59aa3abc64f1ac6076405e810f006a43b43ab81fb1ae600d4a0f51f98a3643ca88cc513281543b60aa8d7d06b2359401b80951af2428e2898dcd8b2213aa0aac1d902a91f0631382a682ab08146bb810f0c9e358c0aa81fd0aaa02f44e2911882ab05546b58387006a1aa6b5682a482ab193c6b186a9071205546b946a9840a35dc3548d810c56193c6b181fd0aaa02f408781d923f244620aac7c11ade08146bb86a91b0218ac0aa807b070e57b46b84155840a35dc3278d63021e0cbc1998d6d1ae60e2487681549aa75aa46b98d71085e4512354c64f1ac607f41028d770aaa02f408781d90d511f063278d6303fa08146bb8555017a043c11686a71b021aa686d8403812602542018d6c86b31aa41ac477d830a32ca354cd531b021df46b5864f1ac607d404882051aee02f408781d909fe35c4a8e872f1afa0e1c1c487c11ae50d666a98d810c9e358c0fa8091040a35dc03580bd1ade08b4996875d100e0d6428a851b1af235f422c855518de123a1accd6f0c9e358c3be8d6b0d520e246b9838706b2064c01b8021005200bc03d8dcd0c9e358c03d81931aa636046b783590d520e1c3be8d6b071235cc6b890a31afa08b40fa80bd012201ac99687550eee043c03d841b0cee0f1c96150a3805e00a401b80211902106c215946321460f92996c64f1ac61df46b586a9071235cc1c38d6f06b2354c6c08193040a35dc01b8021005200bc03d85051af219dc6e6c41b28c63732354c6a91add3b4690e8d7c8d5308b4996820509fe35da1acc22d1aa636043be8d6b0c9e358c0fa82051aee02f4087807b01ce0d0419d8d731ada0e241e486a9265a067c285857f06b1354eb358d530efa35ac3278d63066635cc1c481d9276d) (ReplayFast.packedGroup 6 0x41e2145c15d1aee02546bc85111d8508160ae8d77040a12740ae8d7700ca1464b294205818632cc03281551ad6129c3ab41d9808a12dcb28419783de359a0cac5011afa01940aa8d6b063a08b40618cb3056606543278d7302ba35dc03b850309fa36046bc809d24610656017807b2056057a0aec48b00ca05546b5831d018632cc159822d00f658d410284b109fe3604706862702ba35b404d833b01d201cc6b18197112206520cbc1fb051635ca0aec1551ad6030c659806505660c7427f822d0962383431396351b02122c102824b02ba35cc1a081d90516358c9258099013a35946bc84590eae1ebc40782c5032e138a145c1fd1da107660aa8d6b012613fc0618cb30962019418e82b3045a0656034916682bb05546b5824b012613fc0618cb30962019418e82b3045a01a48b380c3196612c403281551ad60c74159822d2cf607ec28e415580ca5aac6bf806502aa18ecb29415582ba35dc032834300f659ac153844f1b5101966b78d7f02aa01946b5833102bb190417040659ade055403b807b02ba019428184fd1b0235e419a809d01d1019615f815d051635b41918093018632cc6b881d91ade055403b806500d201ec889879d1b660e1c17c8d81066a1db40748195085e347217ccd6f00ca0a2c6b6832303b2030c6598069057e024c34e42bf9ae235bc91a911a82bb0a2c6b6824b0646030c6598d7103b235bc0aa806901ce13ec28b85191afa36040ae933103fa358a0aec0930eb61ec40ae428b818632cc14582b109a90a2e0ec8d6f02aa01dc032807b1ae20afc8cb828b09f6145c28885191ad235f46bc8d81048e025492c832b21c20cdc88e42bf9ae207646b7815500ee01946bf80c3196601a403d8d6d01260c8c9e7879d21c20be415f80e909f6145c3ad8d7d066f4cc475c8d62857f027415f88ea85f335b404981d9018632cc0348335066636046b9911b24790afe31986390d010a2e2358d6e82ab0a2c6bb806500f60afc6bc83371ada026c8cb91911ad610fc0398d63018632cc0aa873106520be20aac1ef03f6055219bcd7700ca030c65982bf1af245fc40290e108820cdc6b583231b660ea4398851d870e58bc6b14337857a0afc1458d7f00f6266419b868088830afc6bc8d77088244fc6b5444180ca030c659917f0ffe445412583230e621db46b88d81223621641999162857f35dc27f80c3196607641458069005e01ec04e91911ad60afc21f8d6d06c61db46b883331b0235cc88d967d0f3a22341c383892cc510fe03d937d232d0afe145807b013a46446b58d7700ca0afc6c0833501d201cc6b1883f075313fc0618cb303b201a46b8842f1ae6446c1c48307acfa1e746d942bf89fe030c65984b103b20194034832b057e0ac46b48d71087e10bc6b38d7303e211ac6b6919b2cfa20048fa42f9acca35ca15fc0c31966076440a428b81ce0a2c1af84fb01ce030c6598069005e01ec16c84410e320d8c17c83071ada35a40498249056235ac6b89067085e359c0f48d7301ea07c41d483250eb644dc3d89667057e1f72220c0e70ca10a2e0328d77018632cc145923f0eda14546bc917f100e1d1428480431ad20c1c220428b89f635dc0618cb300ca076425887271e86039c6c0828b1ad614746bc85131afa26d46b68ed70ca30d8c220c4411ae1147627d8d7700ca030c65984b103b23d0c3938d81051635ac6bf84dd131a1472284c4b12ca1100e25b961708ae5944197c9dd0e7505563a98d7280cb35fc032876d1b0223446b5862b1aee189c0aa92e91af2030c659832f21a635d2197c509008a12dcb0b90930c0a199a0aacd7f00ca1db46c084c11aea189c953850303b2030c6598d792c2e115c2709109101d01964688d6b0c4e35fc0618cb300ca48fc1af8d8101ce0c64199832f0c5635dc9278d75008a055433392e9242d05560618cb3094e0764281919b20360552032c8d11ad6189c6bf807b06ae1e5c2018d7700ee01946b68093064619446be85172be603a2328c4c11aea030c659917922d101966bf84c100ee030c017807b05e6465c032849715724212201c797094e23446b581d905b2189c6bf80c3196618ac27f86511b0235f4201939513a635b433b82f31af235a4158804301021cec3fe89270a9e15f46bd49d39afa07640618cb300d2024c191824b2cca35cc0ff90f6880713fc24584a703b20b646bf80c31966181413d8d690c320bcc6ba84d31ada115404996651ae648144008d710806123a3cbc8d11ad60d5c16c86271afe030c65986670c0a274c6bb862b0962360413d8d6905e6418428a921684f70ac412380432ca209ec3cb874293a735fc313866700f64ba44e98c0d0a323602606c6971391274e03b80e90066127a468c6271afe4d7c6b689d31b0223446bb80c3196626d43288d7c93a70cc491f836307de1a4cb0648d186620b823efc29b0086439a3bed0cb054d1d4e21a8d668187030c6bf44d59ade35a4235c32f2dad083e190911282bb0d7c16c8858818758946b1846b1b02030c6bb84c90c72371c974803902ba35e4ab98d7d1ad61d4cb1c40c3818635bcab396251ac6593c6b381d92c72004e27f81ef095e154c10780132c1511ae061966a841f12bc3be41d38992190498584a28187593c6b3969303a636040618d7083a7593c6b3807b22f61f7c6bb90eb1af1030eb278d672d26)))) (q (q (ReplayFast.packedGroup 6 0x35b403d802f06ba0bd46bf8149070e45ac6b281e9269105261e286ff0311030600883291ae60c746b7842f06465a2a03dc011018632cc03d8d6b063a0ca419182b11ade35cc6b68d691ae210bcb44407b802203240618cb300f635cc18f8d6f0f7e0a2a03dc011019201ea05ec01100ca042c6b7831f1ae60c6c6b683211b020c74b4d8d6a802b04340324011ad0200440ae8d6b002a01eeb2181551ac6019407580d3018632cc15282ab21b235a415a8d6f1afe042c3208d671aee052443e401582aa358c0ca8197032a0a7439d87fd0f5605546b181f51aca00440ae8d6b018200546b7802f00f60e8c1d582051aee0a5c6b4930d1ada095405e429780ca034c06780cd005e09341168d750f82143a102c06502aa358c0fe8d7d03ea35940618cb3075e4a1c323407b80ca065414e873b0f5605546b181f51aca00440ae8d6b018200546b780eb01a6030c659802f00f60a5c6b682052d2d0a5e9a48237260d081612482da832b00440ae8d6b018205546b1806501d6030c659806922060014021872f1ad20e1c10240c182aa358c03280eb01a6030c659802f00f6024c04880c10006003c6b68d6500fa09541ed93490e764c141368693029a587c216920682bb057400881551ac6019407580c3196601a46398c75032a35bc14b841d05321cec3a0874305c21e443e28d6706aa07bcb0d82230d12202c2d2809111550a660ae806501d6030c659807d053a000c14c42e1886235c214bc1951ade057400881551ac6019406980c3196601ec14b829903ea07f46b28d7d053a1cec87e82e11aee58d46c08c81070e105c86f908885c305546b181fd1afa0044353922923f90a7603281551ac607bc6b381fd1afa03ac0618cb324ee020c6ba964d097635dc1dc8d7a853306546b7815d02aa358c03280eb01aa030c65980691016444c88193d10e761e7400380830532129c2468627094635da14bc1551ac6019407580c31966024c04880c11ada359444987a0832b057400881551ac6019407580c31966042c6b381ef0f4235c41c3842f002a024c048963a802b05546b180650216359c0f780eb01aa030c65980691016440c39d8045010647ac00a8d7482bb00440aa8d6300ca03ac06a80c3196601a415982b11ade35fc6b48d71021610bc6b381ef02ba202c889873b100249dc0ca8d7500120014397829310e61e246bb415d82aa358c032810b1ace07bc04980912c7a05720cac06501d603540618cb324ee01fc6ba84bb002b12c46bd92911aed00460aa8d6300ca03ac06a80c3196601a46b981fb002235bc0ca8d6b07124f346bf80151ad106560088d6f032a35cc145c0c31966435c6b4804300ca22740aa8d6303f603ac0349137258a35fc12b8d6d0c7e59f439f9344802306540618cb300220ad4159828b1ad209346b5401180ca03ac0618cb302aa358c6b981fb00224ea46b54011832a030c6598011008635a4102c24d0d51076606982a4802305546b18d7303f6030c659806900ca03ac88181951ae605546b1806501a6024c00180111ada07646b4824f0516081439d90fd052e48846b5429787120a5a145c06501a6030c65982b3054a35aa102c06501d6030c03e8cb283b306540aa8d631ae6030c65982b503b235ac1c488ca83b35b640cacd73032a35ac0ec828b1aea00bc0498d6d04aa02546bc8065019e39dc6b4800f070e05546b181fb01d6030c6598205053a35ba162c5d922310a760a690e92a090a2e0ec800f00060e1c0aa8d6303f6019407580c3196612dc9ae807e83b305546b181fb00ca03ac06980c3196601a440591130e762004102828b1ade35d40ec82b51afe35a479f93551aee189c287428b82aa358c0fd80c3196601a403280eb10161cec06a80cf019a00bc1028d6f021a35c41c9839f045a35a4b34864d1aed08b61269312840b030c3df8cb2832b0e1c0aa8d631ae607ec03280eb01aa030c659806927524f341598d691afe35bc00ac15d1016444c397873b0f3a001400a927700fe0a7c6ba84b10c4e493c6bb415d80ca05546b180eb018632cc049800f1ada05346af908b1aea1d0493b4155805e01ec0af964b02ba35bc0aa8d77005e01ec0af806501d603540618cb305660434258823f01061cec2e0962a82bb00bc03d815f02ba42446b9415d80ca05546bb802f00f6057c815838701aa034c0ae8d6b032a18ac56e419580ca03ac0618cb306524f346b4810b1ace07c403489811aea35fc6af83071ad90576017807b2c8e057a0aad679005e01ec0af806501aa030c0ae8d8102aa35bc085819107420e54b19949082bb05740aa8d6e82bb030c6598d7b097600bc03d815f00ca03ac06a80cf019a042c0c883a1072a5a34a4884670e76220401d803d00fd0556061806506865a0c086406582ba35dc10280650a2e45e46be4065840a05746bb807700ca05546b181fb03ea07f46b98d651afa0264918965282ab06540ae8d7700ca05546b5831d018632cc159802f00f6057c1c3822d0e7643f414b829d000e189c95391e11af2100c6ba422d82ba35dc0618cb300ca05546b582b3045a07640418d75094e47ba102c19502ba35dc03281551ad60c740618cb3056608b41028d75008a12dc6348917012a4eba102c19502ba35dc03281551ad60c740618cb3056608b4034845b040a444c04a8d790516189c48b82bf894e) (q (ReplayFast.packedGroup 6 0x1a4c34089c90d0656141b893a1086230bc2ab90351835155e3848b250a5e1b7c2ab4b258a523042218c431167214a45928c0f16d64f7c5d44bb38db22eda59ccb391766310c9ef8b7c88634e843848d89189e10c26c4c52f0dae1c242ce85578b56155a36fc6df178d30ae2b9849d20f2145c95d856f1856362460a4c2b8ae6127483c8517257615bc6154d89a576534a615c5290a4a30aa6c3c13b028600ea6c0c1591c8133e60f68cf89aff1a24a4049b983da26e26bec50b2dc5004e07e80129af707bc0a94d7987d653d26bbc0932b3d35d61209432884b0fc42124d738b4a4a626b8c50526f135be27696b2916315cc45843a187820e826b6c4ff244d35ae17e90b685a317fc168428984a60a224bdc0ed288522ee01f8e1e889f153c4bd4441837622ea205c3bd0815009e019802683bb077422041d583aa113a6b4c691248506de10481b69acf01c4ab643118da20c426b2c3ed2a91358e1ba95109abf1b4494e4d558ade55c26a9c14129d1264e3468992804f007c0134d4d86e650a26a5c3e928cd3476081928e9307040c4c14cfb80be42e267cc0ef2bdd33660fa958c99a30b74ac74cb380ba11742444c7587b60344069952d26e60474b0f4c738d824152145c28b095e3532145c28b096a12ec6a5428b8516405a637c56d0e3a177a56ec33d05552b06366872d283a213c3578d8e957315cc96749338aea24cca4f44158aea105244cc193256d2116422889893bb1b84969937526fe0cfc91049d386560a7a4dad41d0dd61acc6d0499989b6478426c498d81a2170248bc8070a1d23ae1e085ec91a314cca4f48cb8a662252458c143090a1522455c2a304bd229e11a889d8ada3c6a449c56d2092224670592250a8d223639085e6910311fc2a2487d8282064241fc56f2569205699786ec8f3704bca5547958bd6525a394c6890e5917b6330943c892b1a24a3b429584ea4e4213cc0ed007e01f439d826d0ffa023c03481fd0a16077c2aa9103002e054c14a849482630abc123806d05c60124047879b0bda1d243ca8729215a334413c836d0b4e1a1c098907c9023028c2d3904b05e11f761f681a9261d0cee33f867906761a8a3e5c09321ed1a7634e8d871b111f1616a825e8f834f8c99943b784de4f8c82943b5876a0edc19e877c8f7f0d4c8ce47b18c2a199a3d0c8490ba650da31bc6910c6d1e7613787568f2f012c23b87fb014d1d5e36888690e26210c3e787568eb71a3413a884d0f921d5eae486088837157c44c4417984630742af8c12879b07a40f083ed2aa10e461a082130eb6146c3ce841b0eae0d04109875b082e0fc40f4811d032602641fb851b0d2e10144cf952d0b220554390921d0e361b94341926f0d960d9c1d1839106e611441a181092ad61a442f383cd0c721e5a1e6c2832c0e1aac42d87d7079a2b023cbc1450a86515a20dc2130a36170490e84170e420d04109875b07e2033cabf8693114e0d04109875b0f2e146c2e182130682163c0d486310722106a3cec5c30352106a3cbd21d00ee01d410983410a36170c0d4841b0dca384a20bc34104261d6c28d84170352170a3c4c4ff10f91dfe0f7821c8eb70794ac393848eaf084c1a0851b24624c8404c9587246d1d4e1b58cd88e8718ec8be4727835e06d410685948d5322b4752469d813e361c73782e31cf9119e233849c8ca3040c05b40c78e424a8a05fc565104e20a43fe878f091e031c05f821c8c9f142c2e5854f091e571c2b2464d87f22fa2323c507264d18fe0f2805903c518ce02f805b03cd182e06680d70485147639686b30c0d138e1f582cf2bba10249d844d58d264bda235c11d0361113e08e820103611106081843f80b202ca218cc5f177e2e3ca158b468807538c33f41a38b6e068a183c26f060e0e121d7c3af080633ec1588ef688070ad41578cf8875f3bac67b82b31dd10eae34982cf07d60c521d4c6ed06a6453a1d0c57d0dc61c121cac6b320a10cde1f981e2860f22c430542f98b4e4b42179c6852b450b9ea4c86aa85c30274289934085b71c5438c8448853b0fa422542998d821b241da4297aa1619ea145cd4d096e3552116c0750459095617391bd06fd083e34a8622840b1a5c41a41958f9650ea0aecb8f032a1b04623815d0dca2efc36986eb10de1f241028695281d081636086e5177e0da43698c4702ba0654375886f0f920dfc130937f0cbe065e60e8525186d065662f86e5177e1b045c78c4702ba065c2a5846f113221bc4268194832f0da4623815d025e0e043e790f4832b1a14307826f15d505762b088951839055610985c082971a4c167867e81871b1c35f83b2818314040ff880a817b03ec107407b8a0203cc277858303361dfc3b788110e9a137c00480a680cb03f4926403d80ba54aa017c6a30a2a19fa00ac10505ee4cf2008c02f070e03046b581551ac60044032801521ae35a4b6396c0802b030c05e8014805f030c05e8065021a03046b5801102aa358c032815d1ae600bc6b696c71ad209340a5402f82ba35cc0608d6b00f605546b180c3196602f403280eb005e09540a48d6522d600f40218d6905e60a020aec065018235ac03d81551ac6030c659801101920314075832d25ce360403e873b26a64e7a0a4d3492c3e4c12060cd7102aa358c0618cb3017a019407580c11ad2010c00883291ae60c746b7842f0646) (ReplayFast.packedGroup 6 0x375448b888285ff13fc04783a71e0638cc0f7961082a701542a4808b01a64d5412681d922da189c8358e7d121e054c17f84691cc6362c744817b050e380c30c81c31d063b04945850e88d301542a4808b01a64d5412681d922da054c17f8627121e0a1c30286190d4e365475383a789ea012c25484550a1e56f423c42ff8a9241ac0b781712995054e8a881531d52061474941538a9241ac73e890f242a058c0b7817129e6392c6f8900b1e4e070c23840c980aa152412681d9070e41ac73e890f01923e5c16c815305fe11a490a817120160c7c7e342ff85fe0c846fa90291e5a4a140bd8e5085ff3f1c7828dd702f645e20a9c54920d603247ce80550116034c9aa8071019a09340ec916d0c6a3e5c17f86e501aa034473e855b074e19e40a996b52a1a13a42e185e10d520cb41908fba8d53467481644699d5a0c8474243a78ab6152483580c91f3a015404580d326aa01c4066824d03b245b431a8f9705fe1b9433c81532d6a0e9c756832d1d39054e12680550a92076404580d326aa1b9473e92150ef60e8c234818a81933e5c06280550a92022c0699355049a07648b68627070e39f435487510192054c79a817b050e388430c81111e4a245c0a641538a92243c02a808b049a076416c80d326aa189c0a9817902f63ffa0a9c387050e18640a99285110637bc48bc9170ee5054e0088e4921da143a064c0c9018a0e1c2a981530ee6201c25784928ea31aa402a85490116034c9aa824d03b2031431383870ea2154c257915a8ea31aa402a8549049a076416c838720d639f4487875100aa152404580cd049a01c4069935503b245b431a86e51d451d46190832d1ba63c047de928502f638c2354c54920d61aa419683210ea23a0490a81711f793a0602a85490116034c9aa8071019a09340ec916d0c6a1b948358e811d474104ad347518d520c8419680550a92022c0699355049a07648b68fa905fe0b6431a86e520d639f42ad87511d021dec1d1818b08d219e23a8c321065a03142a4906b1cfa243c90a81631ba63c0471885d3008e070c91646a98a9241ac3548e8f02de3ee2354c2d901920c7c80986a9242a05bc7ef46a99d6a01542a4808b01a64d54066824d03b245b431a86e50c4e03ac73e890f1b2a3a8c257877b0746569c0c590b908d2114c22f8eaf0d521d4493d8ea6a02705c40c28e9a9d6b3ad490a90129f5301542a4808b01a656c49aa4f9d9f523f341938f9c9f530c6c1908fa8a38b154c8add15b02a535f60fe85552dce35f2886c091221911a604e86cb08d242e22c6c58d0a26549a80ed01d09ea37d28decf2509ea36da8d7c50d092546861f583dea33b15448cdc5c9188d2ece36b8bb2a28713f4277852b228602a24fdc35306a227ea8ccc56b0a99458e820854aa2233ef42a98fbaa1ff2fc41a98ae0a02311548884fc98aa615447e448ad915a15542a8900a915b40342a990108a93458c12688ad0a92364c126805500e245dc1538159050e036495e91fe8a9322b48b1824d21fe45dca8f854902f246622a4c8ad21fe45dc126951f22c646640c291ff0d8a15228ccd55923fd43fe45690fea22301bc2869110915b093402a88ad270e0934a85935f106a199289ac07102c6056489a803aa32b013c23d48ad80aa22b28c8c6cb231714ec8c5518f846a0cda8c5c539007543fe8b1824d1b27015414385f323fd22b612690fe8d5322b435484f51b251d463a5875110022084248852b1d52174c734517b83de05328bcd2851c6945b61268efd050d45ae7d785531cfd45a654483511595459e02381bf2651458e02a824d09060a1a8adc50d2ce9454616c8f96a29f0154143513f802e11ea89bc5e7040e177a898c5f5223b371c19d511b82961454955510b80b60a1a6cec3431b3944262d19400a2071c2c5f150f7891a32ea75fc24b06460b02733c3250581263606a898c9cbb1a4c30182cd0cf5395e72b81f503de07ec75f4e579cae07b40fb8e669caf397472b50f587d60b3c8c2412d8a7604b2876d28b24c9113604d844ca1d702448b64a4184160f64aff4a3994722902874c5ab1825439e30086031b0d342e68586eaa1bf0fa41ef4e6b83e607f473550d98b9240c20ecc1d9011542e6038805329d542de9f38aa3215b09ac1378b0aa12704e40f0509182ea060485e50898c0213a4340506781b6139c2cc859b24621b143405055808203d403e504b81260c6c889502b8e2a531a80bcd712332249a7a1d131057539ee4cf8e7b0a8d3cfe2a785511d393bde77b8c390d1e2d2a77bc68d0d162cd2774c26f25f232da47bc68b11ed097e166825e9daf119c32d47e587f21f941c54ed186a64fc2761c6d921813a9636692fc9cfb041c8d3462d8d7218b2560c68b158139be00f95909c833d7c7d982af1f1136a60798da89c3f485ca7088349c271a1c3428c3a9c1b1a143438bd29b9b1a143ce4dc78d4249f2524c6e907891f0e14c833d18e50d5607d83550f86088a51cca39149136a627784fd0e653686a9a8b5c9b371c2c1fc91709b132f442d28a3a985703bc0544c1187f24f2a51cc3f914710ed636383b4981f3eac3538fde97531a1456b4b6b8db22ec259cc329064a3dc2156d03d055a0cfc41a4b2583264b2a36fc1252d89155e09481b4886315cc83c849d0a2e4aec07394450aea15bc2ad86c70d861b242458c2b0cf2))) (q (ReplayFast.packedGroup 6 0x22d4014898900ea01cc03888d512820d4c45688d910de21e43f78e6d084208541fb83bb0d8e1f241c08919025e132c0c4491986fe5124130820f1231236637686d7138123564c488f106a64f7443c87ef273a00a403a807308420fdc1dd86c9119f15cc86748b7890618da452c8a5273922d69ce80290dca22d432f9376916b100401488b50782262445b89e911ca0d4c39a86d7137d22de4c488f106a623c42008029116a0f044c488b7128a09bc21087e7117f21343e495c920a522de4c488f1116a1a14ad194c3126122d6478898906a601d401486e500ee01cc1fb95b30d8e196c34b939d2aee197c20083c1116e251449d89310d0a22d245bc02900ee01cc1fb802b003a4e74abb865f050e037c067836300ce15e44f6826f1ea239c47aa8553138522d636b8814915b01d403983670d624e2a014c0292739108e3849568805300a42008423114900a69b78028913f22b475048458abe2112014c029113e229603b80710ae6248a44fc0290802108e33183c481bb0da4761402988022924038857300ee00a423784d2805325ac6f7802900e201cc2008573031204bc1e28dd7113e037c06783630846037244fc0df019e0d8c03a88b51baa24ec4d788e5272e0da445f85a7192e41f2211c0291bde25ac2008573078a375c211457d8bd60c1a211c423114a22dca4a889e8847262410b8f1b13c1037603b807500e601c41d7889f11da2354472857d1bae169c47488d9168632346438553191d00a62008dd91bde10040bb80dd019e090c0c190bd135a00a445b89b313ca23a44e885a70e1237344a040299bde10040bb80dd019e090c89786c912d608540c190bd135a466423780290362037c067836300ea108c3f3884d117e4eac45a8dd5127626bc47293970b4e1b4464b8848917f1a1434389ae884726243cc842908460d4c1fb83f9117e4bec4674def80e601c42b98141031208d40334ded8ae60f3495a4dd9878a375e33093829bab26241a988e492231554744440192224e7406e80cf00e601c42b98401031e050412149119386252448886d700e201cc9ce8579031e0854200812f00ea37541d886d700ee01c4269846f0906430437686b906d221bc4ab8963109a33926eac98907ee08e2488c91113e9374e0f9821c98e715ac033482390463a52488c07500e62444639957d27ee537a6dbc6e10e05244606f80cf06c6262406e807500e610644b588f106a6244268cc2b51a3136d64568e9e9b5705040c44d95846e53726c9c6c92316362e16a83e49afb0184a434d59859e4b341f186c706e2084c8b292aa96871b3c9634a9b8a66411248bd27327ea4c2243dc6cb07ba561232bc6c70d861b2432b948f2be1100603884008e9f1d3cafc8d588ef73d2c37f8f548ea3198c241857125e61c0220ac6e308291cbe08381812ac61532354c6c10ae2433a322c5f9049a187a31ac4ef10d51526029808a88e32d0c54d4469813249aa1d1d46b171d0bfe07980ff1ba107666f381c31e29074e2e98f3682a741e493e40c980aa09342a4808b01a603549aa80c903a647bc6c940c980e20154126854903b2022c06680d326aa1b9406486450c76364c143861b2d6a5574a8640c9849a01542a481d90116034c9aa862701d60354068906b1cfa243c8b680c92d7a054c31a82ff074611c423486a71d0511a623486a71b1511c66ca84691d4d0e8e27f84af070e004c2a98d7d0926200440e83a30a5611c48de43a38ab617141d18db508d23cc2238c6a70a563c0c27a8daa8747156c9cc42ff8a92243c83582ff1bea1a9c6eb42ff80aa152404580d326aa09340ec916d02a618d483596bd1cfa0bfc7348ead0746174c35384708c6b156c02a8549049a076404596bd019a44d2238ce851f86058c27a895f1c690e8e17f854920d60e8c0f886a71d0a48547dd43a380aa152404580d326aa01c4066824d03b245b431a86e51cfa5adc73442ff8a9241ac73e82ff1e5a1a9c78242ff80aa1524487824d03b2022c069935522da5af4064838701d611c417f8e5102f23fca17fc549121e015404580eb049a07641c380c920d6034c9aa916d2d7a11c40f7806b011e140c405874705fe1a9c71a42ff80aa152412681d90116034c9aa916d2d7a05e47cb82d924ca3f820a9c2ff02a605e40bd8fec82a70bfc2a4890f02a637c40c28de082a70bfc0a980c900aa152404580d326aa01c4066824d03b245b431a86e5070e03ac73e808f0d52387479681110a061cbc0fd81fd1e320e8c79446a985fe054c03580550a92243c12681d90116034c9aa916d2d7a03241c380eb03de11c47288e450a0613d402591510e6511c60f7808f022221ec397850320390bfe02a8549049a076404580d326aa45b4b5e8153019201542a4808b01a64d5412681d90c4e03ac8358e7d121e0bfc23886a90a1e200c845875102f205ec6f24751870e004444186a71b6d1aa62388549121e37b40c28dde88e309342a4805503b239f404580eb01a64d5431380c902a613fc03880cd22da18d43728387011e11a4238817b030a1aa470d81110e5e07ec0fe8f171e460e8e1d1919123511aa627f81ef0e5e044471c447189fe0e1c79081ef0e5e044472381791fc911a628783a70ffe18143a491ab05b2499217fc05505fe05ec7e98f071bb23f140f7808f0952404217fc387050e181417f80111b56) (q (ReplayFast.packedGroup 6 0x10149a393d299db121495f4ccf828237b2408c68f10210a76202829c997311fc4b44c8f86ea557a646c6870845321e1519552990b069c0964c838bf6250263fc13d00752a4e1f59574949b15bc4464a139426169c5914a4b9526292c5264c7d89d219e263dcc77184522662d4889898f304bc4fc4c77983e2dbc34295a3159d223611d888c979336bc4374ba18d3e1a84074464d980e2e84603864d179131ce34f8f390a2249f2603cbcd07f22eb2418c8310b1530163878546952716842d38c049497167c5254a7d94fa169c2d28c0694fb293c2d18a4a9493034c83749f5837e22224f6c56f048524860d0892093d342f42a3853729ed27963538d40876f17ac1db49d193a213bc2768dde93a33f8c27a8de29387274454940dfa17a151c2a685370a6a12244e1805d01bd27866f3803f01da45024e8c27514f9270e6be848893830b3433f49bfa3660c3a4d9c351102926beaf38466934f1b143648ed6934b15bca6349a18dae3852002c0051b2526760029162889b00142264469800a11a24c8c00523212626002918a92ef0014873496b800a33ea4b4c0051b0d258e002906692af00146c042e1800a0b824aac0051c4d00f6002803c929300149894945800a39da4a0c0052a2d24ee00295e09263001495e45bf800a16fa494c0052075248e002947292430014ab5491d800a559248cc0051ac923fe002934c91f30014a8d48f1800a54aa203c005080d23b600294f891d30014a8648e5800a372a46cc00528c523560028cec91a700148cb48c9800a4d0a461c005264122d60028e00902f001494a422b800a08aa3c2c005246103a600280e88077001401d470f800a4102338c005208516de17392aa88db17ec40b441781c603441af840a87cf0fe482e436187f24f0a0e8c3eb1ab106b61679419029502e600291730e12305c20b853303a21a442fa86710e1e29444d289a713421c2c60585b71af22cac05c80a318fa06b427384e90b22518c6a58c7907ce2fa40fb849d05aa0b4c33b835118fe00ec6428c7b021e14341968361033e03ac87d41ad800a14cc34885f50ce21c3c90b89c90b360b5416983d511fe146c0d6803b0d461924240846c8e1f00141f681a924b613a4a3345b798161c2460b853303a21a442fa8671082e269c8b993bd0b2a4ae421c84e914a20ddc16a85b721be2cac05c8be901460d441ae8c7a8ce3121c6ff854a8b6f001493a95e283a3302c0e885271839112e05c897100b2152a0e8c00518161c2460b8533082e269c8b988b50b6e304c2258d7914a22cac05181d10ada4bb444994170a8a166c8f6897100c206b46418c770076154c22d8c7e83a3302c8b98709182e105c45a844b14a235e459580a3183e14cc38786ad0e1a308c0e881930b362dbca0b82750ab64d820e8c709182e14cc387870d0d6619c42ad90bd0a8a04bc23781d10f0a181a338cc230e1e5304861444b8a660fb40d4925b089619c41f148b58e12305c29985950ade505a456c0b912e2016c31b444b800a0fb40d494cf1d8e13a42ed863f28cd105e45284170e12305c8b9844b0a6615b4976854500c222b4244845d24b6166c52083db08c24224370921c915b1a442fa80c726ae4fdc64083d11069112e63784178896105c3848c1713f22dbc0978c2311531ad435690c08897112c452cc1d0a4e302a34ec0a31905112e6118709182e1c3c3868b6f0a665144897443b90b635fa21cc005231640bc01d43af8d960b9e00291be84830d4453e422586a60b9a10fc693256108163cc948b1afd04de15e820481bf55340f440b18e12415a033c3db036500a6085925e800b001401483c3000a22d40334005800a02c2067c7210482112a058c8ed016231cc46940b18052019c4528dbd077a04bc46180dd119101d67f68f890c563ffa038c68b08450016002899d000a264400286d700ce00a403888ad1aea0ef4097813712524f144aa402b9eda356c1588f98800b0014033401d8d2619ea002c029000a0ef40148721003a0fbc96f401d81be033c03a8071003a00ac1af82811a11001646c8005115202c44b18969124223941378d84816300a4039c3f10e424b8a002c8d9000a01cc4b4802907de1c8449089570d0e568c38d869512c501ce10f88d4800b037c067807500e20d7c21c8d0900ea01c406f80cf06be10e4112801d037202c446c80290e421714253807300561c6c951957f087610ac16b83af1cae23a4014841d00e601c465c869d01ea452411180051cf123a601483bd11f123964748028844b239411248e98af236f2472c241005111467158ccf05623892112c71901be033c1af88d900521c84228896b043f0ef401440bb844a02ec10f48d98af200a46de812f13ea565c43787c9125e252246ac579114922d62bd88a4915b15bc452c02900e601c4120818e8f0b213c3c244d7856239ca200d0a10ada276a03bc11900ed0eee27f848e843315fc27540778afe066a016c69520b500a6200807700e200a41e0939d116a00b410c83bb11da239447486850cca135c67143bb805600742008029005a0a1c45a83c101be033c03a807106c6199468d402d91e222941dd86d313121bb443c87ef10de1f249ce802d0af2037c067836300e601c44a48e6d042a062409783852252098413389771b2224721ddc3bb114b100401483c113e90eee478939d114a) (ReplayFast.packedGroup 6 0x3dea814c26b2051456e34889c908da241c83c51538d8a19e28a8c69105523f4c3225149890619a2569c59d0b462b4a53cc35114f14506387912ea27b0d3c40a4b358d121a1c59a51358d121a1c53f4e5fa9ee397c858510ba95a1cb2096c1ab02594426a688998a07f0d04884460d8d9e183252ac5290a4a29526eec2cd206936360ee85e6997f19ec33e860109d501667518059075514260218508947b37746e28d8d061232fa2e1ca3d207e29120add1a90b861e140ad5109a70255542cb4c7d9a32026c1738c7d007543ee50a8d7f1489430e9b590c2a1ef1abc81450ed8a360cea72fc05d1cbd439e61d868f1699433e2b18b30a1870b9c6c0420b87be10641ef820b07c942e697491d50cf142261fc8bb8a0df151c36094ba9f3b3e746614c719bbe43cc63892b71da9419e10188908cdb180c3364f49aa063d224dac6ad1369371e2fd8dc7267219fa0abc15724e63f7a82dca390c9a2f5c87b8be0a0af49cc91282110b2d19b6173866d0136346276cd30f1cbf415ca7b407b9cbe3a4476c811900f5415e05a80d12199410e0d4853909d2166a7f1c0e7274519d65ee8bfb07f22efa336c2e70cea19b406c8fe2a01b351c258900ca083118c24b833aa06b575c1874c09a06a302281dc6870d0a30e2817c5c30bc140b638e8702a0531b3c9d65021a2a6315280ecba10ca9404e072833aa0230d040174fe38c02346484286a29fbf51b42cb4f2b8e162f7a599c6890d0e1a1459949d198c631642d58c4c931f027404b89d1131d3b3e1988ece9aa312c47954ccd9daa0cea665cccb055e333260dcc1b096a12ec6a84d5d8a52149456a4c1ba04212dc6ae4c099812149c60d4d3f9a7e3ff27cec4bb096237c26cbcd971f393f5e83c933f13913f4e962874310693e667cc8d149b6f1c7c6db4fbda0f251143404fbb9fce13d46f34fa9804a12827cecfed096234ea7ccc4b11f093e5e017867a9ef741e431c89c889cb139433c4d4f9a9e12a46ab4f67821655827a2cd1920c200bc30090849a3319ec33e809d05cd343e68c93931a1e0acc7aa4d199ef634647a24f399a1e12c47b34f379e7a371416f8f7087133f6c74b83891f1518f631e84669e6b305c8748c1c8023010401f80109e6303d41114d3fa74a34fa338c6c50d8219c2796cd3f096e3f9a4cdc99b2405365e25d84af1a6d340669f84b11fe1266e4cd93c099fb340c67e8d00984b30942d08a5297d74d648d485e094c3168c2cf85a714c12f3e115863e942b28542d3859f142d285650a85a1165d28f65e785a70b3e28f25e7cbcf0b4228ea523c6d7284616842cf8a52948b291c5f585a11489298e0a08d9694674c444aa894094630984177499d94c628c42cf8a32897b267425e451d8dda21bc438884d0a393b7604d80971db9304660881c11b5d267613f899c9e53026c04b83149e4b243c68a4f2384c22332790c2312c3d291e2d3859f148d2cb62b08b2c93574dac4d54b258dd219a22eac90f22b20c5a0e6c5d5164a073278cc72320b53c5e1fc8c11037656da782cf051e0f1c5c4d24d97846a0fcc0f480af107e15bc6cb4f05846a05042b78ab903c61534984848728c2551a781c26f27a92c661a78b189e0317447364b6385262d8a773c2b31f553b5e9f795fd04d62be2761c52916613ad625084650a8921f62b7887c9b2b0fbc6ca4eaf81e6459a668c0ed19a10e5635683949d4303f47504e9f81fa3a7a3c4c0f50f1132e69b58cb880cf082c03341ad87d606b236fc3a50dbd100e201867a8a3b1b3c28e4ead8a3647ca0ccc1f703313aa6342905093bb19744ee43958e1a0e52753c0fb2d0901960f980648fbf0ca4b5442b185621f7a4e5d55125e924ee4e5893a9d471a4caec4ea189fe48aa74fc1f32b4122ce38588b29d3b1a44a874e938b4a5042491d46512453a263cc8b0a86df0dbc5a94e819fce12a47f849a78d82269a619d42f186539e611581e29cef15043654e69abca29ae2ce85a114d522362b5888c9cc7050419b4e579876169c5384e518e2a1c5c1874c2d83524bc21b2c30506c9295e52b85a718592b5e50585a715ad392e10591649c931c3c440c5730a8e15cc440896880f73f5c7ed8ed900f637725ced12727aa2e725abc6d916ad391e59b85a3168d39165f783f917a938e68848ad50b4a2812338d47f0ce12b662b992ee941b28342d38ad89c6b0fcca8c4def9bde0c3a719c103062538c686594469b7b36f485e4e2b94a2169c6054bafa3521792531c5a70b422eba52bca630b3e295a616c5a1185937d63098df488674d7c2194e1b80b6017c0f44c858902386a09cc1391909389e39090589c431c3c70143b387ee0eca70ec0e7094910ce1538331061d10ae21584329c3717cc2438d789c0725a489749ed81ca146c2ef89ed0bc90a5e9af82969c03120c9f6415b82b60ec26fac53d0d9537be9e483129bdb1b1ca46861e9bc716ac6304ddf81aa03941214cb98ae642f465c92ee9bb311fc47645598d1615623bec3f126d90a6614c877c9baf15bc89e4dd5830e062c2a585732ac5372e0df8ee69b7b14ccad54d9394e22d340518c3a9b0f0fc40f44d8580ba07a26c0c5330d9535e638789409aeb121426d80530a990ece8d283b2881f103420780e88bfb17fc36285fd12d2151a6b2c30f22160c4a6acd59b0a8d352e10980e890fb08d443e4cfb86e2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2f7217fca6105fd17562b08c468b8714cc2e189cb1fbd06d631b84812bb601ec24388e90bea175417286e51af239dc01a88ab02ae0b540da827987e23b620dac2e500f618dc24185f50902576c24388e91af2250429e88ab05aa17540ab80350dca39dc06388ad036a09e41de807a8bab18dc24095db00f6121c4748533254a2c922e1c3e9080a370c16a893a85430a847cb415b89ce1272063c637227601ec37483bd0bea121caed848111d21a440638d9909061c8433486e51af225046c0915b054614f434f815b0bbd01ee03d8621177e149c5d8444591b223b4387803b0a8638d2201c4030b461674597407b8c4201ec221caeb07ab149c56d435596f614945b7407b8b861b6403d913b0c6e3f4c2418f050dda21bc3e4943b088a0f541aa4403967e108c59843d5a2761ba431b84830cd217d4376886f0fae121c24095db0d220fcc204802d0baa055c201872308861c3c476803b057a150c9b283370d96064c0ae929f0a4e0f52222c6e900f63c1489d8637090619a47e995db0d221bac1f9802d0baa1c8c212844302821112375c5c30db21bb443787c9287618dc241807b1e0a0d565a3852706a911161f98d87066e54040d38c7d17423972221c445088634221e5c48307951886782807a8b8718dc241807b1e0a155e5b485c280f722dc03d43cb8cbe188203dc07b079640e41e5807b0aae30dc2b18c0a8aaf1b64376886f0f920f2c2ad86eb00f61a1c2ab86d90a4a02e470a4557a80a29821e5c3cb0aae14a46054557879601ec61b43cb80f6208c1e5855690471a1c375807b0a4a02e453e94388dd701ec12f8b7b00f61bac1e5c6870a460f2a375c07b0b872dcc2928b6c8aaf14945d5436f964e149459843558a522c8a180c6870d122bf203dcd5500f50bfe612856114950bd63438689219e2c8a13dc709133a02e213cc5b91ff638f452a8f3484bf2df42b1946e83830b3c20141b3863e107c1aa407b80f6156c31b81c1179644ecaed86e9090612041e28fd3036642f48c584130dd219a4313825f059a25a212fcf8105b20bd47d0919110c106ce03d863703822f2c89d86e9078a18dc241918b090217d493a84132bb619a48ce8fd502ae38842dc8fdb095e3cd20abc2cd1cba485c34f84ea80f71ba489d8fd3078a01ec2998637090217d40e0927504f62f2c20995db0cd23dec0d9827905fe0c04299854302ae097a17fc41322b2558c0688fdf2bfe18c4607864d0a5219d212fc413030e34744438ddf1a120bfc8798a3d06de3f6c7c08fd504be3a421b7cd5d0c9909e65e5841300760b3417a827906033f647f68d3b0962193213cc5332772150c638827885eb243c8ac830c84f3061c9399211256d06ce0e08637090217d493a95db036600d4710425f84f234ca0d9c6e9038244ec5d98fd3078a01ec2998637090217d493a8bcb0826576c01d825f06ce15bc85e812f20ae25444118b5880f718dc2408e1f0c6e12042fa81c124ea1ba45e58413059a01ec5e885b9078a3f647fd8bd70cea16ac5fa908917b501ee5d9863703822f2caa086e91eb60af4375886f0fae170ca0e8877108e09ec2a184810bea49d4aed82cd00761c3c348913b0e464b9418082f506de0f147e9807b139213ac06a80e51bbe558c0d988a11a12283a03dc5b9082619dc3188557024a40bc39788a1147201ea817cd09030e08545708ae522422baa1b7d0b9199a03946ef81b320b60dba7adc1c1059a17d493a863709022f46aed8e2097973a8c02e83aa84f70b6489d86370c0a129c26584cf078a3f4c7af8f8904f634ea5becb7d0ac22db2592c483164a44ea1e5c0b914fa51a21b7c68707aa0f2c905836e87ab2f2c2948bd083830b9489d8fd3205e0d7437483c50cbe18dc2fa95db09024524684956329923d6c0e0855b217a25a48cb918a838344ec172865f0c6e3f4c37483c506ba4524684956301a240bc29984870d2207043918fdf0e360fd41ea91bf1069452631b8487090225c4172913b06ba1ba41e2865f0bea576c56791cd229215848ea91971c414756209918b2a622a028e6d13b05ca197c56781c11ab93d6e7ad8f81055e3eaa817c2e522760d747e986e9078a197c31b91bd1a12558c02b80d51daa40bc39189c90d2246fc1fa871aa37f18dc240913b0bea576c46c91970e1e18c2817d13b05ca18dc32f8fd30dd20f141ae91bd1a12558c06a80d10382156c11f902ea37b2b3c2928ada83831ba4378886f0fae1f241e286370bea576c24084870ade38840e0919786ee465a8d9cadb08462b928d5c26711994526567856315d506360c8818d0406057a4cec56318a5170e2e1899c965b1ab496444f98d121a1c5968b2285cb44ec31b86e922910b7e2d384f88383104c31b8971195a3d7c6f28fd9162228e416f82e501462deca348bb117aa24bc0e0929e84bf3f4c12f51a5a6be0a844df519d8c72417c4e44c7d815a02bc5d08c7ca32f44ec7e987c4a323552c7ad4d89abbe36228c5cbd70ac21932589c6890d0e2c4a8b4c2cd08052c7e58f9168932324c44c851178136025c06680d92bd13afe88b8ebea2f319442f34dbf89ea13b46df4d178a3e345c1578d26963f0d4c58f42e985d252d4a3a42eb869e0baa8b9c689227945b6b0281b086cb016c1b24ad395a652ba58fc34f163d2ea63438ba890bf1b3442f51678d121a1454251638cbe) (ReplayFast.packedGroup 6 0x403c3158f928a3b0b3c105447385aa248a1fec2cf01c21a8410542f385e6006c13095c285e72dec00d82610d1644cc345801b04c209dc201401b80f60bcc00d8c3a85e701ec00d80b707fa1a1c5338bff05e61b5c70a870914e211cc62a42f380f6006c34380b707fa299c5ff8a5b05e6310c10b8e6d15bd11ce00d807b14ce1a1c7958c5f00b2085c2af8b4d108a491c44c8e9287fb006c03d8e5700f6006c2e2868718921b5c70a8709172a22a4097926907f9102e242854c87fb42f462a43cb8d3218ba1c7c5331a9a32e2179c6cd0fce1fa459688488037006c132c6850ca22dea0e6d2a1217e364200dc01b05e61a2c0e685a70b3e09dcad4826519c60dc402c8a17143a1b941e54265ab52167c2d385a308de11d402c8a17143224d450941cd85e602dc0e6868b00b2147423788a9025e4b5cad486eb04c907363458a2f16ce1474237847516de1f1438486ad17121bb429992ef25ae21bc43b88db0ab604bc3c18847039a2e3a179c2f30d1644cc1c785a700f62e2a1c7c68b2b461474454846f025e4b5caa0840a85e71a2c5ae82770e161f1213bc5a7145d0996ad490d51c29006e00d827717b209945bd427784ee099400d80b705e61b64376886f10f21f243f78f03071e0ff41d58d91020a0d0c3b6819f08410ff657e8a4b13390e3e03d86cd148a26ca179c2f316a50df62bf905e84ef099400d80b717461b645af87391e05099613285a70d16006cad18a2e84cb1a2c00d84032b461a2c4c780592159006e00d8aa90db202dc5618a050d9a1bb443787d704ca2a54ad493c514fe01646088ab684cb006c55486d9016e2b0c376886f0fae281403d9167152a4f1402c8f17156d006e1fe801b1c72169c2cf89ff140e1b6463c93c480370ff43458a792266099413b851d115211bc23a8473025e0df453d8ab30db2257437687090e1602e443687d1071e006c96b919915c529ee4ff92d712ba1c245034a79816e0ff455380b71406169c34595a912ba29ec385805915690ff61fe85a713f90ff6345851d08de11d45468b6f12ba1c2456c8a98833f0fdc549401b8db21bb443c87ef10de1f243c195d5253642cc00d83fd0ede067c27a8d728a3b1b3428e86af0d5a3aea2f1c22f0ade3d242f1498f8d9a2d749298a2f131e1bb2530c3711b0126d62b1868b158211d44da4a458d0a2912525c68d0d162bf2454c8a91d4929163438b748ea31a44522425f8bfe097a354c6a90ea127b606a89ec81bf0fcc06f48318b4220c2460c70b168510e64608438948f07d48864a4581ce44c2397c1750e5d258e06a8962947b16a486c406798ea019a4d9cdaf16b526962af8afe933b09ac201498f8b4e2f224a0c36906d62a92408c34f1021102ea6d8e14816f250405b86850ca202dc4a0840b0d0a568c2938aea8ca3568c56d40b7816e01ec2058c5f27fe384c3288bdf0e164924624465180b210963498d910756109404b80af0ca2101c88d86c705ce06949664059859e3a8c5e580590042009496b89510d8e45b496649518296446c275494196f6102c49dc527171d24861de829c8f8b49e470a4651859e06b46828a930a2a2482205d4d7016d0a8e34b8a92816f01ec05b82a3166656a4ad18a8a854701ec05b8b3315462dec85682a3171e168c201c39521ee3852151ca4d00f602dc55190ad072a2dec59986cd145e169c83f85a7072a18243578e14816f0a8c03d8b33172a2bc45a68267016e100c9ff8d5f0ab6102a201ca4d016d09e6358827910b502de03d8b4d172a2bc41338b331cae02dc62f8d5f0abe312205bc07b0546364c5a68b9515e2099c05b83bd1b7509e63e49448816f25c432895a5016e4b5c13c43cb8bf63602151c07b054601ec6aa83cb166642b420184f989f256a43a7c52716f513e6ad48b8e88070e54723875716150f2e1518b95178646ac5a642a395162bc4ad48aa2814728bc0518b7a841f05e42a640c78e9e0614740407b80f6031c17282a30be6083c88b81578be649d4240830102ae3212151c2e507960a8a1d9c99b131d0c069b5853312810bfe11a8beb03d10a8e03d82e50dca17cc06386912276576c31b8c85090e3dec01a82d106e63534151931d0f8a430c73b853d0d2e1a7caa0830109f2100c17f83b3142a291452389b28807217c70a86d721fd0c0617285f300f618dcaed8c8506e60a8c3e284870dca00d48619541018e44ec7bd931d0d3e1a5c6a6853d04be0af473b869105a20d74378886f10ea21c43e487d70e6e0c04a34840321f60ece47f89a517d654e2180c301226a2c4c68783b3241522b61a98a7891571a1c59b44038d9a51a4a9e8b710806544c5694433a34a10ca450c0f3228504fe09f8d8490ff1a243438b1690c316d427392ba904725a496b46eb8e122d022eac58d0cf1170e28f8d171a190ed636283b484f7370c9e9935f04f5102e1de814104661df45c2819085ff514c2ea8c1c85eb00840a294f684f74cdc1d842798e422eba12fc373115506d62928c3c818f01ec348913b2bb618dc2fa80c70902121c47481b50ab60ef412f915904f20b943728d791cee055c7b3819084f30ef42e1843d2ab5097e03d86370906031c2fa84812bb6121c47481b5077a097c2ad86cd0816170c13d82e50dca35e44a08e77006a22ac0ab82a30f8a4c7c15e82f504f20fdc17f887f0faa482c310cbcd0a52)) (q (ReplayFast.packedGroup 6 0x2c345a5443b8d9a10ea340c21311851936370944e8c171a24a44443b8e264fa470a429d8dc61c7c1df829d21750ff62048bcb0c6d0e862f9865d0dc2511c91080e7067e12749694279869e0a4ca2a943a84831d6c21d422d8d1245cc13c9488841723fc849418d84de12543db90a5109e512435c905282a7532491940df8a9e155475940298aea054c340822d0c16085429980df218e198438a87170a9a0e844f4846f090a221c7248e69031a00a41278ab6831b55042dc8b3304821b3c38987cf031a0e8c6e6937b128245c4502837e831b1b3c43488430826063458888fd26f506361418f6522e2281206fc5330d0216e429b81532a9a15d4116860b0d921b0410580df1bbe292423394e7124a06340b5817f07fa2f2458a900d183d0ff652494e705b216e41fe88a50ea619348064753874609bc6ae43fd910e55042dc83fd07463cd4342828b0eae11bc3a98a3e87fb2924a7383fd1cfa19348068e431a8e37ac4fa8ee28c9b193451c867517ae15747038dcb1f3924961e089248eb312c400843fd9c523d5c6e08f651d9a3da407f808f03ee0c7c1e9806f09fe516a120c41306ba16e45e48b150f7e3efa105c20b031a05fc11685750d020854120854c841708b40a986810aea14cc36486c1078210541fe87170e5e27a46ef84671b2d054e3408575045a182c29986c104160f0420a87050bda1c5439789250a9a0ff46cb828f02a50ff6141835d0b723cd47da8f6113861efa105c20b0d8a4aaca2583fd0a661b1486386610e2a4b0482f927c87fb1a042ba822d042a1cbc120c35d0a6616e4237824107fa2f243ac87bf964e2b221fecb330a660ff41d18d5d04de183c84188530f7e2fca1fec35d0b721d641fe8d5c8eb334b425d8fce87fb0d3c59842419666090460f420b8c161a042ba83fd114a1b2486387170a9a121438786a104150ff6253818d02fe14d4a2286810aea08b429985b910aa0a2c31d8c8916e62c744f684a7031a08b42ba8535288a1a04364875907d60ff20c6c5750a6e1cbc0c6475982fe0a0c2388758963b343c6ae49ed897612bc2e48d568eb33ce425d84af1a191a062998c6f0d821c7411a90490d8a46dc28989ed0eb24b143404ac995920d3c58e42418d9e270c3078853109e1fbc1208be5191a2f9a120ce6d048210a2116c60b0aea14d436086c50d521974a2385370d921c042a68715045a44b2305c09b013a485c06d8533236e31bc3058937287e1c5c8638e6e9887041c8344c3d96de449c5e64c39a1a24a4ca0d84ea984b09fc13e803a9823044466a4011802201fa607cd511a05028e0518b0a96c32b147e3464b8d9641ec0948944810703d40414393867e564c325863b0726195a157c06f012a14148894131848e04c415795be940b2814afe8b6104ce2c72469c7170e2a0d748a388d3062928ce85e85470a9a14dc72f4a079b5a281a4e1ca3313852f6669c8d3d0b0633c25e4d02118912ebe342910a97574b34363814a9747485c3a89338935f26bc24e4b8b8da2335a5bec1411e0e08d40f44b75828254925b9d1ed262d2dc627a90650a1d0a8631c933e81e303c48254297a6be0a8414b44f384c201ea23ec4f308f92dae27e84ed221d2da61ec931a96a709b43fe85550a1658240ef4b199f9e2b167e48e8b0a9e3a1226bc4d7158a2c641578d170aa6337a58ccd0d0aa63372562c51f056a0acc73044d796a6154c73884d719c1227e79f889e8bcb17942334a8196322a041a88ac496330d4c58c42e9869a0ba25adc0e723052d4e68b8f50968f32d42588cba96871b8c8164b3fa3de3fb2598c5251d852cbe3488a7e965b55e42a347598a361d62191c06d06452c9e1a983511509179628b85e4964b0b2ca2f4b1795862b0446d4029805240d212fc2cb04bd0c8e12583230f952b8e18a802980520c5a4cec6692a9e2b8c34a955d158200ec09d8159046626746ea4b138ae242ea57ed35f2a3e0f7a575c545090225a2571c66904fe44ea52aca55149d2b666a784b1096e4062561c6950bf209f43114ac18d8a49d43874ab79c6637ba50bd07b142d2ad62b78e210e1e12042a24aa58dc6292a54cc5a7187129fe2fa8f9694fb14cc9fe944094f71a249b1948894f354cc7a24a718cca3d6252dc35d14b50bfe783954505fd296e3358f588ab31b3c2ac427b84f61b9467d4a4b8e3a411a519c26f04d62bea492c4150aea1b8c38b8715124a52742a691ed0a6e1b24387894900ba015c18b83150052064214cc6e305320ec250ec1451afa152a14ec371080a572c14e4a1986e24a8250bc25d2069212e367884a94272e843294a0786e228ca502c6051dad26ce1068da491971a4c9f688cb112a121436291690e1d0bd605782f4933b050479049299bb224a217fc56b27da050417f479b8f921f5c3cd420b85aa082a4c7d0ed0cf12576a6c84389153196c262865291330694a12487785aa3e5a436c261209d211e24c9040908b1f144b540c7816e09840638845108e1a145b59050908f1a2c5d99050908b1abc35c90e2818f031c2ad80b704c20bcc34292530dda21bc42694310c1d1f1601c9280818f02dc13086e90de221bc42686050e720bcc3428cc50c1e1a4c2f4846f02821df49f6854d25ae0bf463b866b018e417c33f479ba2521e6ca6a447388e6246239cc283016d1bae34690288ca337243158df28c5f) (q (ReplayFast.packedGroup 6 0xa3e2e68ef902163dcc06880d301aa205c6e281071a2a1404564845909de0a3c31a874b0e8e20043f889270b56137a147c4ef15921384407873f069e22ea054cf8b0a022b240548f85051e37143238ef9020e042c68a8f73007e03c47c384ef179622841a291d681e3041c68a810b1ee61f8c2808ac901d603c4295881b0e9227a443540f182163dcc0838d150a022b2406a84f50cee3e0c7b88ed501e21ebe4e187ae81e30b7418d845d00de0b04986824500323cf44a2853b103203c40fc81fd1da6048c73a481990021cfc2478bf30aaa48e40b08e748c8f1f8c047806f0a022b2407581f30c8e01948898755103230e488a852b1a2a13bc27a81091f0e3e0c7b980571f1a133c55b46478fc614045648b711a2a04247b9831f06363e047b88c79103a206c400880d0cee3e1c22c84ef124e191c26f85551da615fc73a83db036d31e656480eb0a5613bc63ac6771f0d2dc60f98501159203ac06a8c39103a20f429584ef09ea3e1c63a8f828fc7140456480eb1f1e1a9c7b981091a2a1f8c7c384ef0a5630e440e47e39f1e1a9c7b98109021601bc3f186a71ee6042c77c81f3021234542808ac901d6035434d8b711f0630e441e8c758b6231c62bf8ed498732b244e1c73f12f51f8e77c808f1592019439d89c2851f02a47c28f8b020a3dcc3f1828f17cf1a9c7c7428f9f0e040468a8f8b0e620a3c7c1473196d6206c4068d6e851f3e1c0818ef903e604147b981011a2a2f9c7b8831b051e1cc25f3c05d1f0e04140808d1517ce142417e82850c323a72284cd151a12142479e4be78e761ff4147917e8fc7040c77c81f3020a3dcc037850101d61f8c39f904b13a31a9c4e847e382063be40f981051ee601bc28080eb0d4e3e3c33b8f7120962f9c40087e297cf040c77c81011a2a2b24004901a8fc704147b986a71f1e040468a8873051f189cb3940a99f161f8c1478f8717ce371408280a91ee52f9e7c587e3051e3e1c5f38d1502123dcc190831b13a327447c74be7851e3e1c062850117ce1cec41c905f0afe16c25f3cac912f50a3e2808ac917ce207440d873f101a0a3c7b981050212270c6e2428f86420a3a5f9d4fb11750a3e7c68f8f051e35bc7c14be7959203ac29584ef09da37147c181051ee60c845f347e39f1600346e28101020a040c68a8f730fc61a9c0548f8f1f1a3e1c1478b6b1f051f8e68a8ef9159203ac034881d10321cfc032800300fd02a63538f8f24263e32006cf8b0a022b2407580d5011e003473a806b03fa202c3ae88190fc614ac27a84ef1f063e1c82f857f0b5e1544040d2911f1100360478f8b0a022b2407580d501a603340068ef9020e5ae468a8f7300d200fc04090eb01823b4c7c080a923ae13d47c186a717cf3e3c1478f8c8153048c68a803f1ee62b2407594fb12f61cf43a480a90d4e2f9a040c03f159203ac39d8819010214ac35394fb17cf13d47c7828f1f052f2e68a803f00d23dcc0478501159203ac06984ef114214ac8eb82d905ba20646848f7121d6030499c8ed307b63e02006c08f1f1614045e587f100ca00345f38f8709de13825f3c0691a2a022483c4bcb959203ac39d88190a5613d42778f831f0e41e426194431a292b2606a84a715923e2425a84af1f0647bc7c24b739c5a2c9e46e8f8695933e3456484a705422b2406a8f8f164e4a447c14b55838643c4ab74b27896e34540848b1d8d4e3dca564c4a701d63e647c281090202041c03784ff09523dcc6e28ef91f063e340478a490e92109c7c783211619109e0848f7300de13fc0838ef90202371452487470fe21eac3a4805715922c742138f86963b04247b981071df204046e2808f01d619dc7b8831b161b1d540f78afd82e239d2564c4ef1f0e2ade22e867709123dc430c930d1e79292602b8a6109de3e1c22e8a49132129862dd817b1c59292624489870c323cf251fc2851ee123760dc81bd1da6047446e49f599163b4a4f6d36913d30b744e8c6771ee1270e4bd8d14815302a405382dd03724d247b849918a8638b24b6c64528f903de3c580f70ba60d4c1114941a7d64742492c96d23a1248637f8fc691fb1b8ca7248c384fa09fc4c848b185060d747ac489f8fce52e2443d5331bdd07460d481d125711d4e34992a1059e1b1c7cb472984ce125226bc0f523c910e626b8d0e882f227c6da4405a66a3fdc4508de6877b024c91d43b19c9a0e421afc57f0b710b6e0de8de6846f1bb443886cd1c2a1ca445540cf846e03a2061c0c31b860b54ae080cf016e4ff4140429d931e1652067cdc305aa0d7c061829d0bea1a44ae093d3016e4a4c06781b11872404a067c3e90466033a14ec0c32b821ce213dc75316a9033e70d82808187370c16983712a76570420283e9077a105c16d871b110e030c7ca844704f608f427380e881874f4c1f48371080a0ef406795c11b860b4c16d888714560d7c16a8afd01864c7c1d8829d002a3d9c21c95c52a7227440b394bd1ff510e66e182d32b820dc416d840507d20b541af8afd077a4f4c067888714560a741d88123263e09ec21c88b118110b6e1de840505b5221e20283e91b860b541b8835f15fa0ef4061931f2b82263c19d8595231a3e5413d435f9b861014372835f077a33ec7ca80150ef9213e0a2870e8ea71d4c586942716110d7e2fd86e514c10b6e38a82db06be08f4490475395de) (ReplayFast.packedGroup 6 0x3e32024cf731df23e042238a42800f070c4c84001807a34540808dc502123dcc00182851df2049456480eb01a2174c02481b9037a04347698f87033a57fc27e88a1078e0f740008007112e3dc2024c03d1a2a04046e28003050a3be40928a690f2620840a4804908b611747c28f8709de3a820a4c2851df2000c0928a690f1a1d242e9803d1a2a04046e281091ee603ac91680a706b213bc22e8f86824b07c40f78f8101ef1b7c73a40498202371400186c30d92033402480471e7a38b408f8d66807b0a1403c80f7007a063a086c1c30c8d02f62a98788807b0a1477c80f71cea07bc03c8069000603ac1dc8f8509fe0434082805d1ee6059c39f904b1ee2096c05e809501223e1c7698129007902f60018079050a3be41dc8f85021a04147b9806901ee39d40f784ff01d601740b3873f20963dc412d86c901a204947c080bd1f1e0f5c75681291c1205220b3c0790006142405482512629049603c82851df20ee47c2810d020a3dcc27f80f71cea07bc034841f1d4e1e2c1a48f3081ef01e403482851df2000c56480eb01a21b7c092815f1f020dcc07b8e2d032201041dc807f1f0a1cec27f810d020a00f47b98f87012a3a9a07bc00301a204940af837306e21b7c7c082851df2059c72d8f891f0e025427e80f7037236f48d440f783e2482453480f70f1e3dcc61c81051b890a161618f83019a035406988c91ee6034440b8dc5020e345400186c30d922b244bd873b0f560a142778f8708ba428c7698359111206fc716811f00c200ec4b5825b1e7a4c347b843598006034c06682d905c60b7479e8f7104a2018c46c82d68587033406a80d311923dcc06888171b8a041c68a80030d861b2456480eb09ea0b0c7698da726d206fc16c82e31c5a3cf408f805f12d64764229860519a50b0e06880d301aa205c6e284f5019a23247b981071a2a2b240ce9368851f15fc147419d80061b1c36186c901a60b6416e819c851f32747c3419d90f63dc2054cd15159225ec0418dc5020a53f2002cd15007e3dcc0478003159203ac63494fb1a12094498b4003858637140828f7317ce1f8c7c284ff058637141e48f8300ba06747c4828f1a2a040c77c81051ee602a456483592036020c00194fb01ee00147c040f780d207c475380f686b30b0c6e283c91f0601740ce8f8902063be42e981051ee602a407587410f223e3400283591f01001606a80d1019a46a40aa91e30bce18c438b87212392163c00247e387923e0c06a845b0f5f12741fdc4c11f190f260ce8f89051e34541618dc502063be42e981051ee602a423785ad2b721d1441086a716d63e3c7c3846320f2486c31c84da85870f247c182c3019a035405480d307f63be44648f73051e3454564897b26d21cec16e87f11ee21a9c7c786771ade3e1a1e4c2c3019a035405480d307f63be44648f73051e3454142cac926d20b6417182dd1e7a3dc403182850c323e32161c0cd01aa02a406983fb1df223247b98be7015213bc7c384f51f0611748518ed32b02163406680d501a60fec77c88c91ee60a3c68a8ac90cee19bc7b8831b05ba0f243d782c287930f1c1e48f81085a40fa1fdc28f1a2a00fc0ce8f8901522b242e9901b0e7a1d043a287490f22208467c8ed30fc63e0c43584ef07f521ae56480eb01a216ec053852b1c5a13f459347e3851e34540ce8f89007e2b2480d874510421cf43a485d30152034427a8ec116d616ec5b9464791ba38b2147c28f1f0a04247b986a71f1e3e3426482a0851f04046e2808f020e3be40848f73033a3e2405480eb051e3e0c32384ef1f0e1174ac090a30afe3b4c0de81ed10d611040cd8e2d02321f8a435c4ff00de174c3b7877501961e2c1a582208c8f13fc0838ef9020237140ce8f8901522b24750881d1036200440687490b7638b43238009091e20662a987e382c639d2323c1011b8a041c77c85bb1c5a03ac06880a7103206e40de857f084f11ac769428f820e3be40808dc5159213d40258ea1103a1fdc9c6419d81520a3c7c286471b8a06742138f8309ea1f8a213c19d099a04247b9828f1f0a1a9c7c784271f191f8e0838ef909fe2b24075898d0b8a14ac40d874914c10676323828f1f0a02a406a810d21e63be2086cdc51a2a00fc27f8ac901d6085461c810d0e961de43c7880f103a0d0c4bd873b0fc63e0c0ce852b19f213bc27bced307f7560c7c3419d811e13fc03780eb193217142e890970afe206427784f71f0e164476981bd03da086c0ce880b07f656b240cc0eb01a216ec0538d7116e51f8e4bd873d0fea00fc27a938c8c8f0a3c0548ac901d6040468a85ad1f06191c03f80411321191e39d80a9051e040c2d68f831df204147b98f8509fe01bc56486a71f1e3e34265863d1f02487429e86308c7b0fdc20f8ea7088e25f22d6c1031df204147b981011a2a3e1427f806f159203ac022898100fe189c39d873f0fe21a9c7c7921d1f0207c4b3e8d6f18ea3dc2147c0a901aa0a3c7c643498b8a2632147c4c50c7a4862054c0d51f1602a42e48f89051e3e147c684c50542128c4d39086851f3e2c293828f1f0e034406980d50b9a3be440b8dc502163dcc1a482dd13a10d2606880d301aa173477c88171b8a041c68a803f00d2042c7b985c91f12140456480eb10d61d2c400873f17e622ec28483490e6616b46b684931f06189c30c84cb0ccd)))) (q (q (ReplayFast.packedGroup 6 0x29473a40f78ba6172477c909d1f1502a62b980a881e341e47c340a98a863e0c0548f8502f641e468a80cb9f0e031625b8045018356e42768457271102a62a18f83000212a422a814102f610fc68a8dc5008a56e427a9388811312cc04440a599b23b4a044d19f12f5020e0ba8ef88103107468a80f901220204216843d1f023dcc87c831f1ee25b3ca7e8d090c3235aa040c05d00020c2c79e935925fe0c0c7b98d0926023dc203bc69b1f1d012619a8515235900367078844800f05b473a40058a0614047c7891d1f15000e27a8796800300346e281011a2a01a40828f7300023e2c0038ef903e61734002850100062b2407580d100ee3dc402482d905fa342404181b30e761d047c0879116d2088c769834b21d501de03481f30b9a14046bb904b0f221cfc1118353010501260068dc50202345403481051ee600047c580071df207cc2e6850100061b1c36186c901d6034c12d82d710f60f5c7698f81012243ba006c0011f16001c77c81f30b9a140456480eb001a14ac40f8791043a012471680071df2001406881b9037a109a006c4f5001a3e0a024c0011f16001c77c85cd0a022b240758047038602247c1800d2966029a006c00501aa13bc024400780023e2c00180d501a2034c40b810b1b8a3dcc0038e2d001a1de403b82d905ba06747b88ed303f2096c16b81bf0226476a03bc00d0e96034406980d5102e37140838d15000a499431a8f8300933b547c3400d81a2034c06a88171b8a041c61c8d14800f034406980d5102e37140838d15007e042c00280011f16000c36186c91592033408f81d51da607e4003800d04a225ac229804929fa0a1c14086050c320b647c184f524ca1fec23c40498006003412880d101a6035440b8dc5011e041c68a803f02163dcc0008f8b0a022b2445d96cf0e7a0c7c190831b0e923e047c78f7107ae0b5c33b82d90c6a3e1a006c0d101a6035440b8dc5011e041c68a803f02163dcc0008f8b0a022b246848f3d11765b3c171873d06420c6c3a48f8f1ee218d463a400782163dcc06880d301aa205c6e281071a2a2b2402f80611a123cf47c188bb05c6455c9324005800215fc95b8005037200047c58501000603440948a41035e3e041ee81ff1ee2001c6e28101020a040c68a8f731df235dc2e6841f0f223cc2003c003000a06e45208f81025203440d783dd1ee200047c581ff0a0203ac0038f73021234540348c392cf9001e0018005037204a406881af07ba3dc40498a411f022ce40008f8b03fe03ac1a182dd000e34540838ef90b9a0124b57400780023e2c28080030d8e1b0c3648ac901d601e4034803f2d9e36a43998d091f0e13d43258f82800b00047c58501159203ac0038dc500ee3be4083810b1a2a3dcc00285c91f1200340b68e75014a562c0408ed2814b00fc034808f0ef21dbc39f874d019622ec1a280a48103042c7b981071a2a2b240ce8888801b00047c5800303f207f40ff8ed31cea3e041d29308800b01dc77c810b020e001c6e280011f160014062800d17963e140788f86800b03ac56480011f1614040038dc500ee3be40838d1502163dcc05480891f06000c2d780811cea1b7c7c0831f000902a601f883d10761cfc3a488bb069e0292040c0011f1603542aa855101023e12044c4f529663b0203bc0011f1607cc2e680eb043a01260008f8b03e61734280878b007b20e42d8400780023e2c2808003159203ac0808105020634547b98ef900d2173400386df1f02111c20f831f1d3e1e2c31e80c124da2612003c0011f16040c77c85cd020a3dcc0808d15159203ac06a8e750efe1e3c3c5873f16a656e40548f850d4e3e0c92786391f1d00060018ac901d60a1477c812500023e0c01e8d152b72011439d873d0e821dd43a48791000e3b4c0248ec1219208746e285c5020a425c7b9857f083e066c7c0811901ed01268d480491b8a000c0008f83007a16b468a95b90e761fc42bf8c9d1f0e118c21892ee800f00047c1803d1a2a56e439d87f1000e000c06881290362322c147404980023e0c142803d1a2a56e439d87f1000e3be400180d1037a04347698f87025206c42bf8c9c807b001c00082851df2000c06881011b8a00f40de81c31da638b409481b102f64bba01ec0011f0604046e2800700060a1477c81251d821d1c3ba803d0dbe29048d48e7500ee3b4a01ec109000e0a1456480890091001e0008f8300060a1477c8125159203ac0dc80071da600f408481011ee6371402584f51d821d343c886a71f1e0ec47c08447083e0c7c4bf822117ca1da42e984ff1f12131c7c2403d800e3b4c0dc80011f06000c1428ef9024a2b240758d152b7201146d3873b0e8243246e287750f22041410e8f730b8a107c84b8f810afe1b7c0cd81191ce9001e0dc80011f06000c1428ef9024a1b1c36186c901d6034c0038d1500d256e46d3873f1b8a04142d680ad1ee621ec70b8f711f0e13f48254007837200047c18003050a3be409280eb021204047b98dc51d821d343c886a71f1e0ec48d18f808003000c1428ef9024a2b24075803d1a2a04240808f731b8a023c0008f89077213347c2806f09fe001c0a4817b1c5a0784023819d014a1d1c31e880b1f020c841c88f8e82930a1477c803d1a2a04046e280011f12001c26681091ee6000c56480eb01a2034c02486df148239d476991b51492) (ReplayFast.packedGroup 6 0x3e147c480051c5a01240dc81bf1da605a473a81b322323e2c2e4811a8367001471685c502363e2c2c88c8b006e41ca08dc4ff03fa046a0ccc0051c5a05d60e1804882173454076809f9f123e1c0028e2d1a2a010425d807f0e761d043fe882b014e027c7c1844f03c23e12053c5c91f0e14447c2854f0ac9027e00290bd1da901260d9817500c6066468a80491ee6027ca7e8db105b207e204fc0491ee6066468a81b302ea018c0028e2d014e044c76981111cea186404f888905b20b7451f409f9a2a018c04c84a71f3212ec22d8f8909424c2429e8956809306640d9809f05b201242538f9908b6463424e40498332027c16c8d15036605d403180051c5a029c0898ed30132044473a800b021e03cc0238001023e25ec277873f1f0e117447890a3049e3e2c7b8850102163be402492571f1e3e040ff83bc833306cc0ba800123863e320bacf8d02ea06cc000906882eb05d40fb809f9a2a001471680a7022239d40898ed30366027c44484a71f3212ec22d8f8909421274984816d0dca46345ad891707e607a2053c0051c5a011c0538f890332072c0ea8d150ec225ea0fcc2dd22ba3dc20fbc2d9013e00040ba933d1e6d07560d980012c7e07520f0d0bd20bd07560d980a71f1206640e580051c5a011c7c281350ebe1d9c3ba882f03aa3e2c2a785c90ac9075622e80051c5a428cac08ed30afe11048488ef8839712bc15f8f84833303cc0028e2d008e3e1c2779288814f03cc0028e2d008e029c68a81991f0e46049954199814e34540d980f3000a38b4023809f033a3e143b08758814f03cc0028e2d03023be40b88e7503963e1427f81d51f0e029c0238824814f027407985c50b9a3e2c2898a2b1da6149c03580051c5a011c00080a70ed2066418c8d4b1f0107562778808839706cc0c08ef902e239d40f780051c5a0ee47c5819d0b9a3e1c277895e8367001471680471f06369c7608d150e961d8c0e584b51f1206cc09a41cb9f0600140018e2c83670014716811115f9000e760874b0ec603cc99180170005053e04e897b20be428c2bf814f1da5067625f907882eb345479e8f731a125332085c0051c5a070c2e6810a82c3023c0028e2d000204440fe90db2a520c643b584690e9216ec77c414f800a38b40df81130e761cf43ba87490336001471681bf000207e40fb8f8b1f02144c46a88b50339048682f8f8481f70cd41a08f731f0203ec8d1411b822215544de81de820b113c854932281e339d4054c11103bd02962a7855515fa3e22041c0051c5a0844103820d1cea3be476981bb0efd018604a84fd09da418a002c083015201840528f85000a39d497781610bc208443e9400581e2345400280a51f0a01847c181b30a0646e47c740f1800a02947c28105014a3e1404180a902ea178428b9222800b051c0528f8500c202a4041800501e234542a286c10d92178428b8467020b13247c640f1815201e40c7400580c23e0c0a08001020a05d468a800501e102960308f8301523e240a080830b8a12ac2a28121014a39d42a994ff104e1ff41368b53124e33647c589f51f0d0296041806101524bbc7c18f89095605042e2800102c24cdc77c8ed302c6345402280f500fe1d043c88cf901e1018603081410002029401b845d1f0e4a3c6e284ef000a046c68a40a59f0a046c68a80a91f1212bc0e580a51b89046e7c280a91f1212bc40c80f79826133c7c6406181523e2422d811b1a2a130c0b18e7501ee0184609411b8396371408d845b000a13bc7c385110f5d00160548f89097625ec3a288210e821e4407681410106171429585010a0613f47c58f8f1f0e322c04e89ed1da63dcc67c80051df1046e08d81cb1b89046e22d83fb023639d408e8ed303ea043c0548f890106171407b814f220e422c3c7874119f23be40ba8d15097625ea0e5c001028210fa0d9c1410106171408295b922de443a085c0ed12f6042c3a08f8b0f22374a0cecf7119a23dca0b3c1f504da1dd44059101264a0c641ff8387078e10447c041498986483a08fc97b01da491208cc78b068e088a086c7fd04da123c00b814e821703f44bd873d0e821d243c8932b19f213da082c00109ea03c621f8dc4810704bc0548f89010604147c2810b1cea01840868d1501f203c422d81190282063c5b68a4f042a03dc2b28827105609b43a08cd912f6565485381ca81ef154407b4119820a3e14078845b01523e2404185c901ef48347c540f1821a34540548f89010604147c28f8325de03dcadc874510422dac078410d810600042a44061800212d425d8f831a2a0184045410b81523e2408584bb02c63452085c0a91f12020c0828f85021a3e2c2e4814120f2042a086d20f25de4252085cf871f164aec60a93371bf104160548f89095e020c60985531cea058477c85d31839020e0548f891f1a04147c192ef02163e1426988190105042e2648d152b721d1441080f716d6417c7c34083815204149778f831f1a129c7c480831f0a132468a95b90e8220ac07b8564810704147c184a701523e242458d6d09a6200c41585650ba6020a082cf8d094e02a47c480010a8211fc26784c11a2a3e140528dc5112a10fa052c97b0e821d143c88821014a153c2a98f8b1cea058477c85d319f23a8476984ef21463e1a052c97b0e8220ac39d826d011215947c385d30b923be47c581612146)) (q (ReplayFast.packedGroup 6 0x14ac68a881d00a220041dd407789e2257a028c0a5001500460b88f888017001c7c384fd00223e2c03b80f71f1e027c7c081f100223e247c580071f0e02540028e2d0002002c68a804101ea406c085874116721e4422685d30105002e07b8f8f013e3e040088f8b042a001400080fd0016014459c810f0899002e7c580071f0e01ac005806f1cea3e140a48f8309da03ea087c2110315014604f8f8100223e2400081991b8a014408781b90165043e0f880071f0e0254405878b14d103de07b81991b89042e034810a81ef00447c58077013e3e0419681f1000e3e1c04a80051c5a03dc68a8069008203d4085d0dd203503de07b8f83013e3e0419680111f123e2c0a48f8500de07c40038f87012a000407e85d323ca04160dc928e81f7001c7c38457000a38b402784770fe61fe43f8876509be04d42bf81b903764cdc76940f780220014a5b409f80223e247c580071f0e001471680010332174c6e280970f0a3e3c04f8d1500821cc425d901b1f061cec353805d0f563dcc05a934b06ca0b647b88f3d0492216204fc1991b8a00447c48f8b000e3e1c0028e2d013e3e1407b8f8309da03ec08240f79f1a133c07b410589da223a07bc19901ed027e00080970f0a3e3c109851701d20ccc58e40779f12129c25a84af1f06483c7c240119f16004404f807703323e6407bc90f1b8901de0028e2d1f16041468a804101ea01fc39d877504da001c7c380111f0a141403780950332371407b8e75022207bc0a6880b00ee08341098ed31f020ffc8e040f79f1603dc0cc8dc500ba025c04f8c1300223e140038f870a0a11640028e2d020a345402080f500fe1cec3fe84910db601bc2ad80950002326464d821100ee07b409281f11da63e0409193090f0a0eb47c784610c5200ec1228725022a045c35e853080ef025c0038f870a0a11643fe849100de0254000880b063203a428d8076820b03dc04f80012ac503de0038f8700223e1428284591f06042c07b873d020a124403780952b7203f468a8b0d0c4e0c6434d92eb1f1d042e7c180071f0e00447c28505000a38b42e280fd09da1cc42958d151036207c3a487910b76371477881b902e21dfc73a4105800e3e1c0088f850a0a1ffc400881d01ee171407e84ed0a5503de0038f87007b203401e409f814e027c0538f83000e3e1c2e287311a2a13447c640a789963e3204fcf83000e3e1c7c684d11a2a56e439d87f1007b0d7c64e4011800e3e1c1dc8f8308ae13f42768011098e345419795b88023145c24e8465000a0ee42a54007800a38b40038ef9002205d46e24011800e3be40088f83000a38b400080fd013e039427d85131f1603dc0f985cd043a06e40dd8ef101663b4c68a80212b7206c439d857f0079027e08280071df2027c0028e2d014e042c7c2905f20f2385c2bf84c71da626e468a410b820a027c0858d151de22e141f9810f0bae4b7a087c10b1a2a2e147788105000e00145158336821713fc0088f8308aa01bc05381050b52001c77c80fd000a38b402784dd1932326cadc89810e761ff43ba8d6d0db6042c2e285d114563b4c048811303da06ec445819b23821c942c2852f06d617c4433410b80223e0cadc87410f2213fc0378105000e3be407e809d000a38b4000808301d20c640858da51da5042e04881ed0376135a082c0071df203f40008f8b03e6173407b821d037202cc01284eb0022001496b40f780223e0c04f878f0e7e56e468a80f703d63e1207bc0111f061e3c39f95b91a2a20047c580a51ad9029e0088f83094e12a483c8f84800f027c0038f8520f213147c64007813e001c27f809f01e600447c180a71a2a56e439d826d0e7e03e4034800103be3e2c2ec8a2b05c23b4c18c809103ea444a079c0051c5a044400340a78302027a008c09f000a38b40538dc5033a3e1402480f3038606fc77c8ed3030234547cc80110e7605b473a8b53058a3e2a053c09f0ae600049ac805d01661174659802d000a38b40538d15008206e404f819d1f0a027425880f900fe1cec39e87fd21ca04d408780170222044c01d88731cea3b4caa786270412057c37c887d133a1c8a053c05d0002027c266808a813f00140f0810b1b8a027c02880010166046c7c58f891f0a153c04f80051c5a029c7698113037204147c181cb01ed027e08d8f8b09ba027a08dc58d017f00142a340a78216371400080a71f1602fc0dc8c8b004202ca05fcf89014e3e2c28985911daa3e0c0028e2d017e39d408893230ebe1ff44a98120817f029c7c5810b1b8a10dc05f81da81f71fdc40e8ea0817f042c6e28051014e3e2c2c881b70246083404e8b85231216da053c10b1b8a3e2426e80051c5a172404f811b029e075c77c81f3017e03f410e878f220e20a44d18e750412048c0e580a7013a000407d80e8829f042c6e284dd1de2027a08dc10b1b8a137404f81b91de1027e68a80f9013d03ee18c8051170a00ec16c82c9048a39747b882c1206603ea05fc5cb08a611742318f831f0a12ac2a780be8217042c0cc8ef882170014716810b1da606fc024410b89ba046c0858f8b0b22053c7c28513009206e421b9077036639d20a7c4dd0236042c7c58d1508c60afc0a7411b823607dc7c185111f120014716804909ea06fc76981691cea058470b8f8a82c303cc280855102c107de000963e83ab268c846844e8237) (q (ReplayFast.packedGroup 6 0x3edc1418f590ab601e4034804301ea00440c48e8d025e07bc00a828d072e4d7c7e08f9f01260c9401e8049160a2e4434486d5102a1a6425d810a809309241338b490daa4f7486088750f961ae442883ca807b2bb48b391050daa1a6440a401580f2346c7be8aed06121b5439a4011870e0e741cc8f7d28ba3f02005c7bf000e0a0c1ae86f110f21fbc0058a0512b610a400886651f6e32a47e883c502fa05cc0c283871c6e3a34697888301ea1dac883908b222a1e3c3a0801520aa1a2468d8b0526be098c7338f9e80231efc1ae80111f6e3ecc2b9866a80231efc00386f110f21fbc0058a0508520d741e28387002219ac6548fd102fa05cc0c28e371d1a34bc44180f5220e1e3c5998015a8d207142e8877e8023189c37888790fde10a443a873700221c346548ca50d56132c26281850a0603f46508ca3130231b2008c4a70de221e43f7842912b607c443a87370f4e21bc3da8b3328d21aac2e88503065a005496a801100da24e4a8a88e2802303f4008401581fa244c48a80118eba47944108eb10a55002e3df828306ba296c2b98f54800f0d741418b1f04f6296c5388ef72742001c0088b1f06ba324c00a803d00161d5c550400b8b8a129c649875716ca250c4a3800a807b2c243ce8a88802b2d3c58f835d1e960f141c384a70c4e00545658b650eb600f43d190fd05761cec07c95b929e24eca00acaf50af23d542e28387094e189c00a85a10ad220b4870803d071e2e1a01ec75b031a1e8c6d982b6802b171401e875b031a1e8c15d809300d2005201ec2ff145900563ad8241031a1e8c3f3832705761e64a3a80f903e2140c8f24011963e0a0c13d835d14b6001c2e284a71dee4e845a58aef13d6279c5fe800b15320bfc537400b99261c4c82693f914f61fbc3d487bd064a140c3cc82bb05e203e40f884d70142042a003c35d05062c7c13d8f4b14b6129c1e28c9314e23bdc9d080150e26002c00887ef0f521ef43e78b4b17262bbc62e879905760bc41c28527042e001a00ac38f185d00461ae8283163e09ec6498ef727421c4c840875700161fbc3d487bd15422c245c6879905760bc410b8da680172b2c5b28dcd17f9001e020811e800b28f40e990308003002c000800507f63e0a002c00b094e001471680111a2a010400380c11f0d002e0038f8700163e0c0088d15096e56e4398873b0e7a17143f8803d193a43a47c5400b80223454000800b1df2116c24e944501ce13ec28b8f8f1f1600547c484bb0b9202043538233228a3dca00ac00108b61274a2290d300163be4079816d0002145c7c58f8f09f6189c73a8049002a2c72024c0111a2a03e47c780071f0e02547b883271d72210493840158002145c7c58e7503fa004468a80f91f1e0394073806900163be40038f87012a001471680150e761cfc1368775247a30447c08387086a4a5c2088ec51da5005600085171f1639d40fe80111a2a03e40028e2d008201a40058ef929e201247c0832d0a4a463400a82d91c9e3712024c0e724a1004600081f7002200142a640118016060477c4001809200040058ef9000a080c0088e0b0a8d00467c280491f1200040058ef9002205a468a84b3000a38b402080f900fe1cec39e87490fe2013c7c1815900a2002c77c800104063e140038f87000a38b475784ef1da654246b8408180163be40038f87000a38b402080f90e6201fc7c18745104214ac27780519a3a3712024c00b1df205b4000401180163be4000816d002234540dc80510092371402e804f1f0501460088d151f0a3e2425980bf0002049c0028e2d008206e40058ef9000e3e1c7c2845900de02540248dc5012e075c769811301f2013c03f8f830e76117c3928245007500460058ef902d200067c2800b1df239d402880010aa606047c440018022001c7c38f8508b2141404080071f0e3e1473a80110106249c25384590a0a01440028e2d022201bc04a800118a23364add83871da63e048d38f3d009a1384407872b04924a5c7b84083800e3e1c22c85051c750206717876a80a334540088f99000a38b402080071f0e3e1422c850501f20cbc03f404f800e032a008ce75000a38b408880071f0e3e1422c806f00163be404a800109de13b46e28f8300ba34749ac898303723b4c0fa801101f203fc68a8f7303020bdc1828f891ee23cf42a9908f049247da008c1f5000a38b40888f8500163be40038f8700221dac8838777055e066c18c85831f16081c40b851b1f1e0c841938f7305ee3dc2008c1f5000a38b408880071f0e3e14282806f00163be404a952903be154c7c58f89040e060468a8f99008201fc04081670e75002e0028e2d0002002c0f9819901fa17346e280831f064a3c0dc821d0f1e441c0278f85002203c2027c00b0b9a03f40cc8dc501063e0c000928f0372017405a804f012e16a410a8007000a38b422d848925760cdc0288e75104a01047924051836e048c46c8445184a2c92008cf8500a23e64257801080a3001c7c384590e7e200407e80051c5a0eec02894f11a29020e02781991b8a002c2e680071f0e1cc4792404f8016173407e80071f0e141c0028e2d094e020c7c1804f08ae13b4673408381060fec7c24083894e06646e2800b03e6001c7c3800108b2020c7c180a71f12153c1dd88030f2204145344083800e3e1c22c800b0b9a03f428384ed0e62) (ReplayFast.packedGroup 6 0xd4c15d88bf0f4503d6791807a81e7130497740f18ca237f2065c4830195038614592ef0fa5032e32f8d688183085478d40bfaa6646c200fc031003e240414040bd8aaa2d52053d52f0c3d029677082db1e29028636b8d0a813f17dc31140839dce34ca040caf7151a29dc13a8aae80fb42dc5788b4d04ce2e52030c471042e2812028cba101c101362c99044809317d40a5827d04fe5774274803a808b02bc18940439a820acc7dc403daaf6350200cc6d10329005634486d104ce29ec09b904c801f1a14137879d0d6a4e42005c4c121a5001e1ae8283003200f4003800b2b5201047a583c5070e296c2538f5914e21a149f2800f0c1e3d3c827896710a6130426786d70a061ea47a88d07152e124c07c82b7100a201c19590e10e8a16ca007d5a900821a1400785ef20a2182436b88530f521ef454b82b704961252007cf4b078a0e1c7ac8685002a1abc36b860910a621343d4885b2ba2003c02140159e960f141c38f590d0a1bb440a8875002a003c3d3804385762a5a020c351069e2a4201ec01900161a14003828306ba00f402180411e9629c47ac83c5070e01146628f550d5e17bc0c2904f102a003c68340458d0a568c4d28b0280831a1402040438506001c0058685003200f49f28043078a570c57c8b0706a6296c17f838f14222c042d0840280870a0c003800b00321a1401e835d1e9601061a9913315f100f68998a74803342dc0054017952e09ac57f40158dda21bc4268f4b1eb2183c82883c50bde0e1c0078d07030a13240b78f5500233d442a98e70801f189c28180f9130256e47a8873b0c8243f44e98f3a8017001c9d0828306ba1efc00580110cd6003c00a83c5070e005c775817702d605fc7128e711a0e006436b855f0aa61bb47a8887909821fbc214919917ed006602084a718a2422c3a080f900fd005e9d0800700160044335800f0f7e281421487e70fd221c437686ad0d621b5c00c801708e2439c21487e710920bfc4fc8a56802f156c00b40198f92006200ac7bf05060d747a58eff140a10a43f387e90f9221c437686b10dae005400cc12f07022dfa00acc9f05063d2c2ad801508e2005e85e8b33285e212200ac283046a006a007c0110cd6129c332862700161efc003828306ba005401e8043078a003c683804520361cec39e87fd21fa1fd400b8e71073a05941cc8f3b1c4a3d34194829f003246547a784c110e63d4200bc4a720361cf43fa873b04da45ecb0980171ea2130423d8f4e808b01140208f4f1c4a13040b28f51017a39c2007c00f04d22a141398a9c801f129c02182150c4e156c0078189073a0e6402680f520360ac43a08f750f2207c41418048809b0a0c6898d23048e07c4194829f0f3e1e44024ca690372006a007c00f01d603bc07a8cdb1979003e253804302ca189c0078049009a33846988d270c76584c2a98d130ee21dcc12390e1100e448c14f404d8c4e406c158873b04da013431d8fcd2c263a3a026ce732c263de2024c6270c72190469882b11efd003e253804302ca189c0078ce103de471469384c11a4a07bc0358215094e190424d8d130ba6140c195847100c2291c9368d29136633ba007c165094e189c80d82b10e761cf439f826d0fea003c02680490c82325c7398f771af611f435289a0809b1434b0989811d05012680d873d0fea1cec1368fc31d0a44fc8bd400f84da189c25382b100d205942ad84c100923de4742839703de35ec8bd9111001e48f2024c26d0ffa1a5c31394ef2c263a1c04e845d263a25a2021c2150c4e156c1418f4b031e0644690804301ea406c158873b00021ff431d86411f723ebc8d7850d092253bc2a7898108a63ec47da8fad013a050c7a4854112ad00f610a855b05060e1c36c83c50dda3d2c0c88d2110f228140978069008603d480d87ef01ba1cfc2108a9d160a24f40f88689247a44f200ac0110cd6199431387bf06ba133c26480151f5a3ebc1d38b851ba10056008866b099e002c2ad820e8023002c3df800705060d747ac8fb7195228141e28387002a0124008804d1d1a01440bc803d1c6d01461418fb7009a08542ad8189009f050400d404d873a05bc68d403d84d20854313855b2742051c088888303121dac3b8807921ca4384026804f0dda00f443a8b050f4e098c39a82b906520a7a027c6270dae013c3448b3a809f1c4c82e885f0f52140c07e87df057100461c38ca91f6e0a0c7ac855b150a2a748b38273002234bc0bc816f1c6e3a3408888830ed6439456f86d71c2a01360e28134802308541c38fb700f203d4008807d03123a3439d812f03de09b46bd814d0dae0db4860404986ba1efc7db83c5070e0a0c7ac8a05000e10a478487e902ee05ac0bf88711c6e3a3469786ed009a044436b815121161d0402480f900f901261ae87bf1f6e3c240b58e8d078a001c00582831eb2281400a8627070e05fc69784290fd221c437686d702ee38dc08881510ee2438414d8f7d072e3f040fd910700d62cec1338205127a03e491e401585063d6400a84290fd221c437686d51692526c5c84015870e32a47db80151a5e05e40b78e371d1a220c0f791070f1e012457691670daa38540e28a6880930a0c7ac80491692099c5c840499f6e34bc0bc8e3702de3a34441876b21ca04441418f5919521b5401e9285170a376a01ec6890266071470a4015842a))))) (q (q (q (ReplayFast.packedGroup 6 0x7e448a88fb00f621bc3e4826127aa23d20fcc1f90d120524063886f0f6a023c04982ef04c2095413587b50d12024c04782ef04c21f5c2c48149018e1f2400d807b07e225944b989b1125e06a4293812f03c608ec4ec426b829201ec4e64255829221c43668c8d00f626c20fcc149018e21bc49e88c50d121ed40a484f303f1073e4c5886f0f6a023c0498255118a09ac0e788f484d7535c5c785271259095643787d70b12030c4bc41f9811e024c17541cf8d120d3c17641498292262c0e78271123d073e16181f9039e085410b88df113a27da0e7c351058650dc048808f01261e0c3da81cf0e220bb20fcc2c30122023c049834d03f20a6c1768711039e1e1c3f6914c83f3095413382c3042e2e3c4fb871d04aa0984133826b0af61adc49e81f905810956161825512950a6e3dc87eb229909563688351011e024c0b087b90fd610a43db90a504aa0e1435a81c5057109c64fb829b13c61c7415888bd04e227540488095011e27142978831042a226a14dc2b1117a05241388091012a023c4ea898b042e20c429789c484e30b0c4fb8149131609c438e89e32536085c3c387ed1cda23ca138c2af12f20fac15882710536278a138c2af12f20fac16189f726ae09c42d389ba85870ac445e429b8e360a6c13842af856222f44fb82c313c64bb409782ae85870b0c94d87810faa16244a542c38292262a160c92b0a4a24b215fc56b12510ac615889f68573023c04982b88563229c15842b98d12487a159c0930f6a0582157c2af12950ac64f1852713750a3e0a8814a831b02b405781d1034206941678d9100a209040a88a78831708542f34149851e05244a3818d11720ac448d808f01260ae415983e912ea16243ed87b91026264c4f5818b0c6e1a2451842b984e2169c4db42b38b7a0a3a158d4d7051d063614794d711de246c147807313d6024c0c68946855f1f642c4428f851e0a7e2ba80fc81e327cc14f808f0126373c33b80f0853f02540478df6853716942d188ae851f277c29389b6831711bc04a818b136d0a1631d950a84d318143748269050a31ec147860504d2031c14d82f307e624dc0ca942d23da4e3c0d682850d1611bc671869328b22f74376886f10f221343eb87ef0c1e098414f8bf9277e2ef214fc2850c0a09a437480c705360bcc1f98937032a50b48f6938f035a31eca2c86ed10de21346c785e902ba228a14dc4f904d20dbc14282690c0a148c63b428f8b4626d2142c4f9050a09a45988b22835b06b46598945075506b61678693035a2eac725867c832b1b1429b85330a6a09044a8819500750a1617980c704f71ba4099426985e609a406382738c0a09b6374800684d30fcc49b88ca84c71a4c003409b8136027406c80db139d096eaed8695184a377401d424984820a1a123d161062d090601c86930c060902122c09b04250906166821284474fec14342218a86215210ed023096e3582109c67b29c219fa106c37f171d081636a86ed10de21d43e488510c5a0dfa101c06300aa134a0fec5eb0dd5015e2a68057180907b60f6920c83f3198c96e41f7a58a473c18741ed8a2e486c3308e52802f07b400b8b7e83db09bc0f6410590aa434c60d40fd8786041485d8b59020a03f438f870703ee198c5518b950bd635545c781f907e20fa41f78a2f16ba2c2c2d2870b0dd507e607e810515460a4c85d871f1b6e07e20fbc10503eb2dbc6aa8b8f0a462dea082c0fd0e3e1c1c38186bf1b6e42ec0fa81050292110a0facd550e3e42ec38381f50cc62eb42948bbe83eb42ec5e180fd217607d41db8ab2820b0a4c0008743207a07dc38c867a81fb1c7c38186c10a8a13546aa81fd03ea1c7c3838db721760414331828308de08141018b49161e2a1c1b480fc840711bc1068ab104062bb2106c68908de099c10693b3178108361b48c9520fa173c7af410589aa35540fe871f0e0e36dc85d90d30cce18641068bbd15d230640828b44841b1c7c3838db70f621c7c6db84d503fa07d485d852901722ca45d6868906d241f4293820c820b0da413381051eba12cc7af420d8b4a416452c4205977a316c5a2820386d209d496c41fd9aaa36dc49d8b7683f300040fbcadd239e11220fac71f0e0604bc4ed41ed84ce2cea0f5c5370a6a309403d41e788a2332c15a82b31c450786389860d0f9e57220efd12717b9076e2fa801d14fe59cc44341d38dc243120e5c6cf239507261a6826b1249071e4a094748383557447641bba14a21c46c1837e826b04d489641b78dc642820d9c65d2141067638a8ae32a71044eaed8112808b0fcc022419b8e8625b20ccc483162d06561f982f483230fb444c418f8d7e0ed20c5c68f05bd05d62ff8c8682db1a4c63e41678d2607020b0c68925650566300884682a317ec336414f958612f20a6d545046a2dd45be856f17d5052638f8dd6828f4ff4244414386e2012427141358cba0e8486886952ab904ce3498f18824f213c0f3412587d61472090c6ed10de21d43da811f8e6e046e81b81371afd045e07384ea822b0454346827506a20bc43688117070a070c0e494a6822f1f3c3e487130fce071c3cc411584ea1a3436887b70f7a1ee485287eb070a0dfc3cc86b5038a1c4a089c04907f9043e977865925ad042e1a78351159904161a782671e86512207ec68504de0e0c30740fb9a421bfc69740f784de) (ReplayFast.packedGroup 6 0x3ec62486852b462b8207dc6ed0daa1b5c62589c70de2156c0ab81eb0a8903c637686d72b523124031c06300f503ae13f807a80d72caca248ace80c709840dd87b710ba046c16c90d104c201ac3488689018203ac03180f11c4e2b32078c5f50d22084c41a86970bea09849fe810f0602120c5068acf040a14942468ad080c70b64344826100d603ac8ae805f00c65492075d0d104c20304075915d27fa2b4a075c5f50d220984109810f1aba120c567406b845a06ec34b87b700d5030621d86ad0d6a438a024c04909ad01960248064817b01243ae40bb82162c841a98a8a80d701ac41a40b59b9a09bca3c40a9a2ee07da052cac115d6151a04ac68d0ead024e14983531ef1023e4908fca810b034c06a88e480d70af4394404b95ca023c5a0804b18b201ac60b86a918aa1a145c4808501fa2fd403b8bb91e063b443e683f707f21cdc5ed82a32951023e0258c59010a03f45fa808f18a601ac60b86a918aa2e2403b8bb906d20a541a8827527ae50d462b89970f9a1f241fb81d317b61ee43f38717206e1e6415e821707be5284532408f809631640358c17297e315c0258c5900d6305c3548c55171201dc5dc83690ace2b92042c04b18b201aca514077809631640358c1700ee2c4c5fa40779712012c62c806b182e01dc62b808518aa17ac2b88ae5001e414c1a988530fde10a40608c4e810b012c62c806b0d52305a03bc06b182e012c4758c5880972e240428b41009656a462a404b809629940428b4100d6305c2418077025e46642b98c531cd23104a11807b18624f6c2af869d046d01de04783850f9e21e403b408f810a52145a0404b809631540358e01182d02160258c5500d6305c4eb819918a63104a11841b0abe21bc03d82611a162f6c3e482b880ef508c376406b8a4a30c2033c0fb1a55014e1f6935680971a14ad18ae480131a2410b80668007243c6f3800301a203540758109020e3edc0298085011e05ec0b1807700923c5474c81ef00d63ff42e98de7009606e4052846b20f215fc7fb84fd09de00243c6875506964f1a004c80d0e92137c0048c2a809707bc916804b23de3f9a047c003010a014c0838f150212243c6f393351c7e024c0ec8de90e961d8c0478d1f1d31023e6f38e3f1bd21d343c881711ffa174c53481f32002483c83c8fe7096a1012029cff1000613fc0838f1502123edc075890f010a014c7fe85d3095e2b3c04781631d32154c00981ef021a0462047cf150ba63edc6f38e3f012607646f4874d0f220d4c05d40538092000c04284ff00de041c78a81091f6e03ac4878de702e205ec74c8e3f03de014c8008093011e4a146f4841d083e0e1c3a38fdd10163204190900481273edc6f3807785b20b8c486915d1ec5014e0f785cd0179000e024890f1bce022c8d3956300a63d8c7f38e3f0006400403b8ff10a1602543a5878f01263ff40b881811d3239ac78a81d90222155407789871bd2086c86d8fb705b2107418c835a8127115425581d50c9e3a640b48f1480ef000c800808b00a60084ab1890f012602a47f38e3f1ffa379c03b81691d32268c3b5880d21ca0f4c7708201036241e42bf8ff709e2115c28384de80ef3f9c71f8ffd1bce3c540f985cb00ee3fdc96b905e8127022c0298e3f2ac60094487818103b2024c24e40a981160094054849c8007022c0128003241a3fc2001c90f2ac6022c010802500a6000c71f8fe71bce06e40ec81bf030205a41038ee11ffa3a640d88c8b0afe3fdc278920d1fe212ac2a99016815306e4ab1890f0126000c7f840959002441c2278ffd02e202a474c4003aac63f9c04580531c7e243c6f384a90005024e27d8fe71bce14447fb8fbb08ae33247604091848e453a047c90f02f6379c99a85211c7d02365c78b9b041901c6371948280cf574ca5240498292012443781f8809301240fc81488093252c02487d70b1225e2024c8330f921ed40488095011e024c0b3804900ce09841c2837f025e1aec96b807104e20bbc15789a880e3024404a890504d6242a033c04902ce052443888330f921ed4366808f012601ec00d852d00ce0b044c9890500e2242a033c3ed011a4b5c0d49043028a04f446c8d8b007501260b38049029221c43da841d0d9a0234047809308de019c03d801b07da05844c989050d164eec21189f3121617ec0d49043257235f446c83011e8e30b2033c46f02921f243da808d04c20a24031838506fe4f540978367198e0b0c348848109060b1414d89031212158407880b527b6040c1f687dd216211cc033821281e318642418095011e073c6fb8dfb1bce41e477e80f1073e37d2162c95904e223ea161c91504e226c20b3c7c90092052415c841d02ce074400d826106fe1ae435889ef0bba26ea0b3c04910f21fbc3e482c304c2073436483670d8e0e040b387b285871f240a482b910660dfc35c86bb0d623aa4160c091012a26c413589cc85730ff4130837f05670d9c158c11309c50abe388858a8537023c159804882c31ed4024808f0126058448a4271811e024cafd426b8b3e162a024c149009207e637681490dae27120e7c095011e024c6fb86771b9d01264c581cf03f20524063804929ae276429389b084ab098400d4049929607e443782550f9202341fe804904c2513427142558fae16243e48149129e13cc9ea423b859e076a0fcc149018e)) (q (ReplayFast.packedGroup 6 0x354c9b2813905fa084a0aec1ab03de186424381412a7e3c1434885f52bb61ba400a8035049e094413e8e9d106a084c7de90c30a2a42f40ef83c5030a416437486e702ba0b4447f8c0f1c0a17344ca421d933607d68b18fd683df01ec0d541d580aa0f144cd41c3835600542ad80c91a7d06b60908a8a8357037413482f3028204462b7883f16fa08d45ba8f0726ce40ac3628cb300ba078c33f91410bc20b544cf40dd82222ffc088826d01ba051e05c8bc281bb2f0c5d983f30dda21bc06e8239042a051c5ca879b17bd051e5ca88cd1b3a1cd206ec11107ee2c549508b950d920ddc1bc80dd035a1eca088c73903ea031c00a94d70222006c13081470ac605be4668bba828f006c13080c719d22f0a088d4d7016e031c37482330f8a0fbc00a81410efa051c70d85b91792243c3358489043903262ad807b234e035406485f50d2235a40018179217a41bc66640ef878a000a023c16f02f205fc72a8f331d6637ec02381c301de07bc08891c682b71a4432282ac825b573414e4113a276576c36086c90a76164c4618e9c821f012c065826b2bb617d434880a72a9e26246b48271006e043c906815b0b29043e13595db0bea1a44053954f131244ec6b48271006e320c09a86550cae1a7c0878e03002a17044c68211025a469c110410f8d22576c2fa80a704d6553c4c48d6903aa044c1388037190604d432a86a10b2e56640d58123224a407413a8723047a043a13ad5db1c0509c601d845b033509ae2fa8691014e14ccaae8301026a3a746f6940d0c86066e0ef8014821f111c0878186826b1a440cd813483ab1aa40ea857520e9075600a8d6922761a442fa90b903aa469c2ba885483ab17d4348913b01a6035453f833b049e13a4aed857503a9097e33186910c3908b605683aa823f09bc08f41fd99da0afa08bc5f50d22084c99c81171745073629280148397169c0ec41c98ade02920dbc529002906ce13788be8317095446640b985e6006c13080b8826b4b14ad74115896a005205ec807017902e64668b94812b039473c4053859254cc8c24015802a30840c58095045a04d41168b6f03162b3c452871d012a02e460f8bad0ada03f45f48ed1180e014c9588a51022a2caa0c5c18b114a2a94116418b802a308411683bf159e2dbc452871d0366307c5f4826f036e1bfc45f87e7031639b20dbc22d036e22920d9c22d114a1b8c0d9419f8aea01c208fc8bf1b9a1f9c780411b839639b2035c8d10095005600a806b0172046c60f811f17d2067c0e4837103fa07340e5c1cb0fcd07f608d8c1f0d9e01ac05c8261175d07265678b6f179a046c60f8ee90d16302a0cfcb6f159e2eb436e811f17d2046c60f80151e061f343e388510fa21e541c590ab0d2e067c5e6411b802a046c04a8627002a08b40e48bcd159e2fa41a987e5175a302c2939049183907261f584090475071e1f5823a823f005408dc22d012a4bda00ac11f02362cac1a8806b01722b3c00a8b6e823f01ac05c8c1f159e07f457d806b183e003c567411b84d62fa2035c06b045a1c7c07e809520b229442d2825e80d701ac08d804b0b3e302a08dc095045a046c9ab83f31c55046e1168c1d0a661694a4f8a5080d709c45f4806b179a0dc45958b6f159e0724305869704ce0d3438881c7183e046c41a87b7057a1e9408f82e88393099c1a6885d10c61e943f79475023f0fdc0e4406b96562dbc388836b159e01ac1338ee90f9a047c60f427184e22eb208fc7b9023d09c65678b6f04f22caa0e4c22d04e20ada0e3d1d110a61f3ca248367045a071c0e483f704e30a3447e409596de09c43498b2b04d62fa411680b9012a1d6c60e87e70f32085444e42718d22307a135c22d01fa15b4452425f8ada3072056c0ad015e28641b8840f259a446c0d282e6845b31ec611822d04be03c443a873710de1ed403d8261159e04de30581370929097e5958b6f184608b4078886f0f9213cc1bf82b3187908b65d68c2301ea2dba0dac1b51841086e1ae8f4a82171a442fa86e905ca19a4085420786ee362a102c5eb10c90806384858683f31c247c841f7803609843e486cd109229148938e0c83bf000c6804147a17a15cc0a392d6814328ec52980a1144d076634380c083ab25a485e4019976e00645c141cf882e312c31790148377077c5c74145828a2a420d8ca9f224e2af20c0d35f229505c675f8db2812b1d6c44f809482cf152ca9f844482c31c24920415787da11ca04ac275012905361b5856682931a2413388b2828b2d8c5a8409f8902027a08cd36b1045043e83595f70c49042e053915c80ef0fb40d486330fb9018e0858063021e17cc37283710d9601dc6d18119158101de08785f30dca0dc4365853500f609846c0810b01e221bc3e48e5900ee05340a283850d0604bc109824f190a54920a2ca15018101de08586e5021e030c2f9807b0dd21c8c1b886cb0a6a39641308d8101e221bc3e4869104263b1c1278a15190a215c1bf80770d6221fc89a83710e3615341e89521051a0ea208cc27d04bd043e08795db00f609f4130810b01e221bc3e48ac10be61b94642810d0d95043e065810b01e221bc3e485f300f6098437286911b8e41e42368677070a04bca9f8a7d042504363648367127e152a085c0cb06a903ee34488aa80ef03c443786cd10921c2403b40f18dda1b5c5c180f1167a) (q (ReplayFast.packedGroup 6 0x484795827b03ed048603183730d92007c02786e914ce05f4099810f803e03d2031c01f00c603d637480c78e72001a03bc6cb2236052c03b952680c7018c4b785fb0dca1b2c29b8d810a6a031c120803b0036252402f952481830bec1f9801a80c7007c031407787d6052c16793e080c717ec37286cb01e221bc0278d810a6a031c025895118661c240fb401f80c6007a039d0d100f5007e065801e80d3306c00a404980d20122016c3d500e6030401680f110e21b3403b89fd151e2a5438582f880ef01dc03980f110de1f24060806305ca09840169127021e2802060c0c101ea01dc016807301e221c4366801b021e231c5488a9505f21ab40a181211615043e016801b04c201dc03980f110de1f2443886cd06fe0e1435a812f05f22b5446b912f13f207ac025913503f103d60168a0e8183030c0394077805a013c54e801b15ae09845d480c0805b013c5788077149a01cc07888710d9a00b40258c8d15b500b607a83f300ee1a5476e807300c6066403d827d04fe00b434a86e90cd225742eb81c081eb01cc031913500f603d403d826100e603c443787c9036204fca7640f580e603c443886cd01ea06a48d940f587da18cc84f407781ea2a0c0278ae700e62e3c078886f0f9201ec56a82610d1e06ec1c280c1025e01dc56940f591c2013c5738073171e03c443787c900f6098413e827f03760e14097810e80e7056c0b880730e7202dc5518261030a03d40e589fe830b2a5407a8aa880e705c40278073171e06145734073809e01cc44680dc82e305c40adc15b009e239c0ca8199003d06560ad8b8f030b03d45564171830a056c348817114ee007c4839471024106160ad8a9101ea2a9a0b8c6d901ea29d4090c07b04c204820adc04f15e104fe36a81ac818f14cc29a86c5018d013e02785330a6a1b140ad82f3018f1a4c1228194809f056c302804f0356031c13482f319da236c2b583f302ba11bc4948bb3059a180c43680bf8d260c3c05f8314809f069c00d815b07e603c443787d7109a099430286931e5208b4027854b0a8e11bc9dd8ce50bd207540b892a9112a06140c18d53032647b49c78cb3027e00ec33f867908b60af417b83931a36554c54f929f157905c60d3801b009e075407882650a9611bc0ad92e12776151c0e188710d161ba4366819b0846012c1f98693070e0b640ce8433015e00040b88fa7059a25742eb87228337006c0ea80f110de2134132854b08de33942f4854702b60fcc3498f2925c2070c3728d4d18e61b2c0ce929106ea02bc01d847f0335075630286e9165a19aa027c1a7009d070e05b81a784ca1a2c078886f109a0984307846f08ea005446d86090d720e543e48559041905f611180b682f74c4464141738d26026c0ca883e82cf04bca49408581a202120aece0f222d056e302873904e5053e2ca804a82734adc025412d8d9a550c424412988de11d42118015126a012a088c1410c0a0bfc08840b985e602e45d2411983520b3c0e88d051b2a258c203411387d650244df410f9582059a070c0150e3a15ec637889b226e1cbc070410d8a5e1b6c10240ef8516134c00a40c9971651ec04040479dea3adc2c18ef2803f07bc00f8055008e0a040d595db0e1e447c02a870f00061864052817b0a95011e0f7824f035617e401c8691106a084c00f81ef00aa06ac04580d5121e005412880390dd214cc24e810d019203bc0ef841d030a011a086c6310cd102865e88033807200cc55a408d8b4e030200fc1ab03de05cc00f810d0232043c37486190c26186c09c8261002a044c85c94211a022154437855b0a8614f40c187c90dce1b2c83d808d06f65804293812907de076c17e8b470141044e00a81ab03de05cc00f810d0232043c130813502261b4c376886f0f9214a404641138c3212043099446821f576c30c84810c26186c1f488d90562457484f8213106a437c089857f0e3610ac087812c823306ac0f7801f0c3212043748015029e05740be811902b505f60d586e903de1864309861b002a42e40ad415d8dd218642408df50862056e1e28d00829f06ac0f7801f0c321204309861b002a215485c811918e647ba08cc49d0c9214444e4410d835607bc00f86190902184c30d81730dd215bc6aa810d10c20f1424e81c31ff9007e0b981ef0356005400f856f0a8a4bbc36285351836185c086d5db0426093c55a401f82b606ac0f782610dd2007c2fb8bb30dda21bc3e481191e3a19a42fb8f1d0a6a00cc01c80150a9602940be899b210e04342ab4119803e43440f7401f8dd206ac0b9813903de098400a8bb30dda21bc43887c90232057413e801f034e127406d814e834f16e402586cd15b20e8c9ea8c8d1761007e1f7813b12d2421400f849d1c220eca08cc0150a664bbc96b811920f605f412886e71336421c7964173827207bc0d5848704fe4ff402f952502bb012c7348709176608da0adc1ab0dd200541e2821d1ad104e60f781ab0dd20054aed85f50d220504a9f81391ad2053c96b81f50426457c8ae877d03a904e60d581412a7e576c0f784870c3205744768139030a000a09cc1ab03de121c0ae81730c32005409c8619026a056a0b9c1412a7e576c01d86910bea54cc1b288f92676485c41a82130a2a069c1054139abb60504a9f88ed0e1e00ec78286910bea4a4c09c94fd1ab904e61f9818302e6) (ReplayFast.packedGroup 6 0x31fc987401f82e2007a013c02d07da009c06a823319d5009e04d80eb019e42ba00fc01f013a033406b80d901b6009c0cc8e270b7d007e1f6871b003e046410380af00961b240b683e107ca00ec19c8bce80970fb405782070096176c31f8191007504660be8118803f0fb438d80eb003e062c0cc81950a36454a075c3ed05a60f941f186c72b9d007e05783ed040e03ac31f891911b200ec1f2801f131a1a02075c723019f08a406740af82de06140ca4097805a001a022c14b032605c4384859d22aa20dc442814127422ae4075402d87da02845268027015e06840d2818d005a0f643498127008a103404b90f5228a0d8c0f48e1b05ce16dc7cb839102f614fc78f40458d26009ca629165008906360508a4d015e10241f682cf07be56743648223024f1a4c013818d075502be050883f0d920284526802707da42641658127015e1c3a050c0a10171011602285b68143149c050419982e206620ecc513131d03ae0e680ea83ab1b3c0f041d18036151a053c0a10b56029a074c59d0b3e03a20e5c01b029d01fe253807e81eb129c07a4015895200520e1c4af002907062568014837712c400a41b1896600520d6c4b7002906ae25c8014835312ac00a41a7897600520d1c48d002906762ae8014833715fc866404b8b2e012a0ccc599009506562cd804a8317139c025418589d2012a0bec5b5009505c60d4804a82df14e4025416d8a76012a056c2152c39025e04b80ac80a325bc02840338bea097a012c025006504d609a915082b7039c88e414b8d0e03aa0a3c52701d501ce03985a70171037e06f8eab0aa2409a0a1c6c50ba904fe51b8a0b052629b209bcf0d0dfe3c9a082c105002904b683d822282432e3cb118bdc80b34f2402c4119a572012a006c00d18cd045e0068c08821f003459a410b801a40ea07dc00d220503d6006856881e7003462240f1801a2e02075c00d16f103a60068c3481bb003457a40c7801a2d3a060c00d180502e60068c3e816f00345f140a7801a3132050c00d18c502560068bc6811b00345cc407b801a2afa039c00d14e5018e0068a5c80131b44004402d87b64e6a00fd4d90095006e299804a801b007c00d8e01001a155c031801f00f609f407580a0801b007c031807b04fa098407595db005a0034a10886f0f92449c5ea8527156a2f72027c353174d007e016804f0036018c1f98693001a1ba4a10886f0f9201cc09f808d00961c6c3918bdf187644a4292812f003e0052046c00d284221c402786cd191a30ea039c00d284221bc3e4802d009e02dc1308bdf224e2e52029c6930c0639741668053005d018e07a800d0dd20b94031802d21a21b9c53e811680c71ba4063801b00f64344016811701e221bc3e482611c02551400a8529037500b600d802d1c02018a016c0f5059e1a4c00d81b9001a00b4374866501360464a1088750f4e01cc212808d008a0922046c261059e0b641a18357060a0adc15d8753085e27847d340738dd2003402786650d2601cc00d83ed015200b41e28c6512c22f0a039c01b07da00340618dad011a0254039408d8dd2030c131406380360fb400680630356030c6d6808d0d2602560e882cf015a43d49418b5b197d023603181ab00e7030c136406380360fb400686e90d2217d42048073021619a453f8835014e0d04491401b801a018c05c80950036018c05c827d01d6576c55a801b04c20234006942110de1f248938d8903b22f5205cc08d009e030405c818b176902e606080b9011a018c349804f1b32006c13080dd0abe05ba06ec04f01821bbc43787c90036098404693d51785030605c80630d26013c07880c310de3cac6cc8a6703ed02e605c80f110de1f24060808d009e2f7c12a9126818302e407888790fde013c031802d14320fdc8958bfe8173013c0a34091921e41ac048408d809e2e5404680f110de018c349800d038e2dec3438277025902360278b95001a2d5c05c8b5d0e162dec0468a2e8173018c349800d038d025634981c6811b169c3dd4063805a0034a1088750e6e21bc3da801b01ea03ec1308137143e2c2c0468b36803f15ac85e400d821e018c00685fb07d60b3c04a804f003e25bc3e289510232051a04ac0b7017d018e03183ef0d2616f400f804f010b30ec2938c5e80c7007c027800d028e018c00f804f001a090404a8b15010a09ec027824112de1a4c06e85fb0cf2417c32d86c103f902562fd92c5054a1a8400e4063803e00340278b1500c6021634b802d009e2ffc709822480c700342fd801d005a007c349896f0592030433c84e7010a1b04369804f162a1ba4376886f10f21f243f780630e361c8c11581a301d2587c09793a7027d02162fd800d003a4b1400f804f01ba194c32d88a901e5018e89580b8801b007c07a801f001a018c1b8896f06ea0d9c078886f0fae1f2443885fb0242012c0a1814b148a0dfc1c08261025e02dc00d83f3017e53dc15e82c9015e0f3c4748193012a02120a5c04b01e221c402786cd084630ea0a1c04f0d9a2f4c7068422810b25bc04286930bf623945d084e48243007c006806312de1a4c1ba837306ce1b24078886f0f92366409f837f04c2006c97081a302da048209fc04f172904861f9837f07020984097819c801b007c07a806306ea0dcc36486e5003e048405b800d22720a1a090c06306e2007c02780f110de)))) (q (q (ReplayFast.packedGroup 6 0x31ac65e8ce10aa6028c59e8c2914be099c4084113800e044c0d88fd10c321bdc8658d0e8227001c7e586190dee432c28f40ed800e1aa4690864d1f6602c40d88fae815b01ac056801b01fa15144b881d100fa0a0c087811302ee0224141807d01760d740798db91a0e03b401f807f0e8220ac6cf80f4822705e4087c0890176086a056c007003603f42a281d100fa0a0c087872f2ac605e444e8eed1ebe065c4c680ac821f03f4085410d9ede34440d88f6a82170224141807d01760d7409380f281fb15d40034097812e110a035c06b000d03ee044828300fa02ec1ae8c9281e70224141807d01760d747aa4097800e03cc5788adb0d162a8c453809681e7001c35491bc81e315b400340978112001c38e8415156615b45708a0f01e204bc897952503a2025c2f38af31a3a00a2078c5a70da224bca3d87cd214a1acc42181290c0d033ea1f8006816b1fac3e680b51cda09bc0e283848163434c75a4025804a02c400394bf018f1d3c5c7409382262202012c007018e2e543548557000e02245cb8b830d52068c5b39049004a2d6455184a106a61f945ae8691038e04d41ae8092818f001c0448b9716ce15d40638215042e3c6c5c740c78bd603c45c78089000e41245b38575018e11bc2a2801b0e12168406740c7818e169c5bd40f1800e17ac4a685750b4a03c42a2854708de23040638b5d12ee4fda078c08916ce006c38480cf82362a8a063c0890d0a2d645b386cf1b362d74302860710a601443f78e8880d3001c062856d018e199c200941300d1031e00380892bb61a4441a93570286380c72e82d507e90316003872f1139030663780068173292c00340b18142155a055c0070aea5494053c1770011028604480070dc2292c2ba8f1b01c2027668e8177005244ba04bc7090b420432046c36b06d22e7a044c29f000d01ce15582a901c600d40af4063894a1194953814e80b70564b074017800e0a0c07e835d0b86343c21c8a81002e3d4c6dc80891a0d011e1418063008e016a031c37d01dd011e00380fd05060d74384804700c63d4c68380c51e9d018e003828316661c2407e87bf00c61d5c5c74063800e03f410b8757028a2d7c6df8f40808f001c141835d008d016e7778cf7018a3bca023c13d027e27ec5018dcd144901160bc8104804f011c0568f2f1eda160c76540099e36001e050800902e6001c00485f524ea02840138695004a15bc0e4803504fa3974166825b0cfe1c5c075818b03a2177c6c6830d2a66232444d4027abb6001a004c0c1000e009c004801b255a073405c40278012006c00388cf022d007e04c809c8013043c0048007017207343488147135900260228709018e009c00f80090a5e029c091805a801303c4079800900c5016e4348737016235fc26e8c0d000d009e06780ab0119008600d92b4801b41e40e54007824a00840038133001900860068097000e050411a883f231e298c4cf926c801b0494003802101f601cc006810b011a016c00686cf01f61cb48528026818304940604007800e04966aa80a08247007c039411d816e0b82022c6d10089044e2b985350e1e25a420540dd820a186407740cb8a6a151205bc0e3216902ae06380dd029202da03dc727032901de29a870f02221c64103405f8556342202dcdcd00f501662c18eda809b33f40e18cfe809735941268e50806f2f640dd8fef1db6160c7f5402d9bc6312a010c02d01960dc496680210756012c08e805f006d012e01090f5059e0fac0659409075628641b892cd276a1a4c025802d00b20e6c5ad89cf009a04b202cc02121ea0b3c1f580cb28123bec0468059228a061a02cc0210756098406583711432012c006802d00e60eb408580770bf619946588756804300b401080ab00b1008601680cb00420dc496682cf07d65024349809b006e04ac091817b031e3e5a01bc371259a0b3c1f59409276a1a4c04d82e7051e3e5c026817a80431a4c04d80cb00b600dc010803507d61a4c04d92df1c421c8a02dc371059e28641cd869300ee0b9c02d8112819700b40258051859e1a4c04d83eb01961b1c1bc867f003a0f8c028805901a202aca84818511b101461bb86c904460eaa00ec2cf01961b1c00e911b2992478c0288059228e43d2065c2cf0d260fac09292a12c0a034ca628dee80971a5401683eb01360b3c11d95dd0096032c6128025022d051e2fa88b71bfe4574868921701d620d209fc77b1e76367c504413d86ba1efc09f8f3a824f069c6834119838603a60d38d36817f37c40dd8cc2815f070c0d38cc0813f070c0d38cf2812b2e2c76485811ea5007e04b8691003d012e2fa80be808b051c5c74027996e037200fc097004e098404f802d013617d43118487003e0fb4022930f027a0442022c097004e098404d85f50c46121c04f80e9003d009e0578689012a389c02580270326007c0538119171e011407841198e121b4438993510401025600f8095019f167c05c4095803e1c2405783ed011a030436892db0e2602541b880ce81d3069408840cf86a21fbc3de8118818700d401c86030221025e04b83ed005a033c06180e8813b02740ca40e9846605043be81e3170a045c98485730311012e01680e91356012a08cd303206d044601d82d51a3219fc075c5150431033e006802d022102be01680c680970fb40b8801b143a0fb40b880af040e) (q (ReplayFast.packedGroup 6 0x35406880d3006a002403381d10b82008409c81af02f2023c038819903ce0272047c039004600c401a80d1006e019c0e8802101aa040c00485c1027206bc46c817900361514069808f126208a430a8876811f00d401880230cce2554836402180ce0082034c1cf03f2085c06f8f9a80cf01a406a8039006e019c10c80d302f208a435189c880d300dc08080d5020600240688039093a151c1e68a9b00d206dc52a4069871a070c65d4067a3da00dc081800901a21c240808109006a15142a686c1025e05e409981c50e2e155c1238b3300ce18840cd836b03ca29ac83e40678062008c061403781aa00e401180bf093e00dc348848901dd00de01b82d5004600c401a82e7017e023a026c04d015e01a4033409d8072008c01888d9006a0b9c16a809d07bd00de05f81050206002401b408f81a63e5a034c1c1011d00de0118039006201a4474817d01aa02fc24f803501de47b449880371cee074201bc03501aa00e405f849f01de03440cd926118e2048c01b4069820e034406a8039017e127c081803500d2057c2e0825104c617340034069817e035406986a30072062c2ef8f0500d105b61248bb0820f199c05fc107028e00e4011848904aa03ba057c1a90356349a026cd251f8606c47e24007809a069c0dd8006813f027c05f81bd1dca06ec67a409f815e06f404f410d804a05b2083c031006a008c4aa817b007238c406a8039020e12740ba410782f6063c38b8715006200d4011895501aa034c01c849d288e19c410292c5049a01f408641038072035424e825b020e040c06a80d3006a00c4011807103921a8c0bd81990cae0ebc0bb8028839300d40188023020a25540e4425b84b6041c07782610c2a08fc0118031006a24c408380ef01aa034c3f0826503a204e493382d5165d0996638833a84c7098c6ab81c31ab5098e0d381bb2049098612d866684bf16ac0cb425b820e03bc01c8023028e122212ac0d52cb509460ac821b082e311a0f1c619251906560f1819522124f62065c517011312948f080ca809f0224027413781122c6a003c137000d093604489be809b0134003415d81120572124c0891c8900ce0198006848b229c00342439266001a033c067000d01c6038800684830224540423d81123862047c08f000d07b60f680068177022405d423b913a001a020c089008108e604494c480c3022403042378112234a014c007011200a211ac089116108ce0448b5a845b02249bd422b8112451a114c64d000d08965a1800684470a64003422181123b7210ec0891fc5086e0448674842f02245eb42138112377a106c401000d082e3bd8006840f022451c420593ba001a100c893000d07f60448b1483f302245f041f781122c420fac0891df507be044876c83d7022450241e981124a0a0f3c0892991078ea5f800683c3527c00341df81124bc20edc089158d074e044940283934b0400341c7811249520e2d1df000d06fe0449144834b431c003419fa136001a0ccd075000d06562bb800683231c1c003418f8e02001a0c6c6fb000d062e38e8006830f1bdc00341858dea001a0c0c6f3000d05f6371800682f71b8400341738ae2001a0b8c08917dd05be0448bec82db022451241598112104a0a9c0890485053e04483628297022420c414981122d9a0a3c65d000d05163308006828702241ae413f8cc6001a09ec6ff000d04d6382800682671c0c003412d81122e9a095c089180104a60448bfa824f1bf400341258112054a091c3c1000d03863e284a4818b41a406a91ee81731aa400340a381122fc204ec7191f2d024612c8296810702240c0407b81220a0a02fc5190d4501461af801c800b0144002801d0182031433380070112025c02f88a70ada02c438e80e11e3644dc06e8d1d02d605dc92e854701ce2d6c54d82ab1a1e079c21c80af013e06fc52f405f800e02242b680b10e3a178c92e80dd01ce2d6c02f4005800a01ec0cb4005800e15d400e85c506be0144082872f000901ee003856d0802029c84d405181fa0144035c1b7032d014604480070dc202e400480ab114e027200ec08900d6028c056807b07d6007400d80fd1ab2074409d808300a1044e01c81168107001c0cf8a070ccd01ee00d806b014602b407e81d1003a151409d941500f5014e044808d07020c1c3e48bff162a480200ec007015a03f40e8813b0036356400f80970126014c089801d0d2639741668123082a020a091c0070e2e37bc50b86e12ce5020e003801b0a8a11fc23781d1025e356400f81d322fa048c041967312d65862091c089082611bc0918d488107001c04484130dee0004041812394722c545f0857d00490076044801b1ab2151423f801f01260fac08b801d000e1b8c20a8715142d046e00d818b00f5045e46c82cb2341044e04481d10276006c6ac8b5b000e006c00f80930d26397408986c3142e57d483041138112001c72e83af0dc24a0a029c0070036007c049854503a2133c77881790bda1c1c38b805281db001c00d854508fe074c0f692a7039502b600385750036007c05280070112006c6ac954f04fa197472e82cd250659ccb0c40a38112001c035801b003e025c05686a901760d742ba81d10a8a356409d848100760034051872f2ac605e4062898d255e065a051c0070aea1aa4076816501450036907800c814725c40898d2b1a4e) (ReplayFast.packedGroup 6 0x8cc1158033012e04fc00085c1001e2e5c0958c6518c2047c2e48cae801f000400a80030686025c016800f018d00b60008005027e0212007c26f0d0a4ccc4298843109a1fbc3d4885b056e0aec355829100b61a6400780b51cda44ac2e781f100910006002813f000600cc0f481430456025c0c58225026608e48e786c1000200b41498b59178609bc0b387c0805b2e5c0958c65178a00bc7684015800a3ff4001803303d2050c1158015044a08e47ec802d005f2a4c0fc402d800600140198015044a473c0f4823302be01d2002c02d195a00541128004805b01ac0cf802d000604540e180e9021257dc0458fa91fc100b60bd81330027062c0354003802605ec0cc81450266062c0014013802606d40168013172e04ac04b813f18ca0d4c0d98c9f0fce047c2148c61042a0022016c01302562e5c04b819f18c2000c1a98c9f023e02e46324013807a039c0178191026a067c38a86bf005a18748f0801309ba1d42016c02f026a05f40c887170e2a025c01680a9000253f4149807900b100be021813f005a025c0278001052600f406980d9005e01e4834805902fa04cc04380551ca20b1c7244055812e0004149807900b205f464780d90f8a359c3e181630a9900be02a8043027e025c0278001007a34240178341005a1a4c8dd809705260364101828702a2044c0ad84dd002608945ac8bc3029a2e7a02ac043027e025c027803d01ce13240708d088087010c027c03d067a0cfc9af80e7009e015402f88350ccd017e7d58fb30552095c01c935f027e00b48d084a500e645ac10b4055807a013c154833f1cba02ea027d35f02fa089409980030e2e1c5409f804b005900f601e805505564d540be8225026a02ec7a5807d027e000a01ec09700020a4c01e813502fa013c7db403d812e0004149803d00f2010c09f8059044a0054264805b06a63ebc3158fb900be4bac5c785c91f69017e04b80f70109016e094852702e101665ac8bc301ee04b2021c09700020a4c0018225176e013c0d180b11f5d00f604b94fd1a12548c01e805f0232080c09f8287005a093c12986931f2d00f604b95231a1253f40008043005e1a9c690809d027e13043e28fad094a145c2888fb51f621724398402f8002010c01e862b26e100b6141807d021d004e00a8003006600b402c805b01fe13fc032806700020c74036802f131a040c7fc811d0a26018c2e0801304223a6a017d0031fea19bc3398677005d01b600a80030066016c0338001063a01bc07180b720063fd433986772b9a3e947ed824b0f5a3b7c03693091d2e0e240fd855315560d3c3e5406d82fa358c8f8931f112a06ba033c067016e0cfc801406780664d7c15382ab004600d40be8133026a1c540ba8d1880cb00540018033005a0164353805a80c700547898f0f016e144c51581550b823af4785821104463994155855320e2000202dcfb11f6a144c4c6811d020605542e08eff1f723eac108832d002639fa02cc02d002a153c8cd4055a6be0aac9aa817d1ca204ca019c145033100b67d78003002a03fc3538ff11fe605140ba9673020600047f7806d063a14042e4805503b600cc7f584ef09da00b46f08fe11e1a4a3c83481f300ca06e469b878b23cd00ce33b95cd1f463f540ff8322805b137427784ed1bc23f8494781d700b23fac2778de103ba0742001c015005a070c0018033188603140338faf0ba6073402acad506a605ba019c02d002a000c0e181151fc23eb415086a7020d00b601680e9020900b60cc8015005a18e404e81a713c900b608c8015805a532c00a8199028a05ec099823300660424835890f046d00ce06f8b3f020100b600a8199028a18e47f6802d03de042406f402d802a066431c8fed0c7600040bd81330e2e1c540a282290c4e3ecc06f8cad1956243c03d8de502623d7a00ac0151ff6263405b8103029e532a00ac03300aa08cc00a802d00b604fc4cc405b812e32b463085c7172e3734632402d80aa08cc0198c4b005a16a40318fed0aaa318474a81690b9a3c4200ac23309463fb400a80bf1ffa45647f24055a99600cc625809703d259cc7d980f300aa3fb4037850b0aaa3a540418001063a016ca918ffd099e05a47f28f110a1e03fc0f980bc810745f4048950a80b7548c8d38e4080ab016c99f40339ffa020c0f48fb302ea000407981a90302026c0ba967303d2025c05d95231c820a4c83491a700aa013c647803305ce0a1c8fd82cd20224c7a0d4cffd010605d400081e91f6604cc0be80970526013a079c6910d2603ca0bad35f0e860a1419f817d04b200bc38a8132810705d403a935f106a03cc349935f010604cc35f867a81071c5c9af80f301064d6c02541759ffa06a40be81330e2a1c5c0ba84a3094a057c09f87c5010603ca0d4cffd02ae057c0bac2332995057e25184a5027e13243e29507012d055e15482ab007238720a4c11700d1041e7ff81151fd1040e05b92ea81d3040406f800b01d23fb2080c101022a069c69a41019fca06b469d40df838606ec69d40c38282084a05fc0bf1a7606b40dd8fe523a63fb205fc115034e070c69a91d31a6d02be038826304be085a034c15900d102760d38d2080e301c40d381c31a85023e6d0814880e335140dd900a80cf3c440e18f0c806300e4018802302ad00de01b900b002a402201bc1150386401a010c0370206))) (q (ReplayFast.packedGroup 6 0xd7c2d58019002a558c066802100ad005600182170b5617141af8011003200bc0ac81891122039400a40198006085c0ce802f007a00dc2a08d5b03c608b40158f6d13e23b3c15a8641004d004600185c502b215142a6801b006e0d7c51a8217033a16ac6ad81ad203d000e001821b002208ea009c08f0afa08b2008c003043603c400c800f0006086c07880b120ce085c00285df226e004401281d124ba039c0df8033045a199c15580dd0871004600780f1020a00dc106400382b200440098003001e03c401140138476000e0018c468023000c008823b188d00460b98018800705640028011001e004c07885df019608fc0198003007603ba009c01102b203f40079067002600ec011c0b1006601c2009c00f0a8a153400d80c306be022420b401184762e3c11d8bdd0e1605645cd802301fa004c2978005032e2efc05c81a52962317c6308c37002223da009c23b027207440c9812f0025008e5ee870b00a1004e51a8120800b00240098029000a006601d80250a99001600987150e2e08840498039004602e400b8005003200c40c58029005a00d4092822b022e22442e084d903ea0cd432a8068806b004c38a87170442024c0118019006200a412395b5119602ca016c0130e2a1c5c11080930072008c00b802901aa039410e8233022e091c4e58e630165006600980170e2e00c438a8029005a032c95380890396036c06a80e5043a08cc24b8d750012024c00c8035048e045c01f928f033600ec731402d8e2e1c540168221001100b600480130936126400780b9002e00c40168029012600642fe80050046194c020804301a6038c05988911b55010e009809300461c5c016871511960b3450b922f01d6006a020c03f0046004c00b8717005a1c5401482470456224466781890a82285a01fc013006200a426d403b890611fc24280250a8e14dc004815d0076397424280250a8e14dc23f84830012057401d86c503a203ac34989c080030114000403d82ca000201bc179000100ce0bf800080630634000402f830e0002016c185000100a60938000804b05dc000400f800205dc0008025028a051c01491ed1cde04f42a3800f180900a60008025027a05dc2a6402796c22c645628910804b00040c18001004a05dc2a685471a3a00a2012c17b031e1c5c00487150442005c01280050c8a0292012c00102ee00240bd818f0e2e1c54110816b044e51840bd85fb1425005e0918000802b26bc05740118b3a167c61b400f80ba00a2004c001028603f40058009001e00442a68179009a02ac09b40118002003c00a80fd0246005c30a8611040a004411d822f02ee074406081d924b900460048010802f01f400480150cce461c0058017026e09140504017801e002407e81431eaa070c7a8400f8012005407e80b1028e003c8f780d52ac6042a007c001002a002407e80b1028e0a0c83c86390c8206340c3800b02861514067854d0d92006c4d3812f02ee1794599870901ca04dc5c7847115360252004c001002a063400580fd024602e40a2800f0012130407681570196033c2a680c102ee56942388a6b008d003e00080fd099e083a004c0010016002409b814301fa02e414184711eaa03d441587411ea2341c00a818d024603bc07c847f232601fc2a7803f001e36e444a844a8013000405c8015028a063407e8123048a45e489b80090bbe08040bb81d1225e49742c680e70556005c04b401580020054012820d02f20652012c0150172002c09b84710469006600080fd0986083a00ac00101fa0044053820c8023065c005c00b017206da005c0110016050c59980fb0002171407e8123002a1b4400c812f03a215342ce816108de212485287e7004a020450d806103d60d844568428804b07545ce401580020a0c091810d004a288450880411452288c50d8c9107cd004600581b701722ccc008812f004e00642938014804f06dc05c80fa803300042e281230192074c533811f1c7100560128a26802306dc05c800b0b8a03f40e8854d0a8e121436285370022005406b80e518e2006401381c700ed009e07e81d105060624104821100fa009a00cc5c5001606dc008801501ae03f42a385370d8a1b042a6848508fe0744267818f0e2a044200ac00101fa151c29b86c90d8215340e88123112254240a98189099e063c38b81de802303f42a385370d8a06dc2a684850016074406680d12a1201da005c0cf0282005400583ed2161002e00085c5002203f495a801b06be048c0fb8159146a00641188141019e03f495a9359146600a438b800b0485006600080fd256a006c2e2835f024600440fb8159146a05ac0bf82150b3a1c2405784170172028c1208aff184e0c4200ac0010b8a004407e92b500360d7c091801503ee0564aa882271469005600080990b8a03f495a801b0a6a1b1409181a1002a00c4049806a802b08740a5929706822aea008c0010d1203f495a801b0b3a1c242e2812302860d7c0088351012e00642ce87090b563f3c65387a08023171407e92b500360d7c0a180a30b5602ec0518fcf033a02e414181eb1ead003e7ab820b280e07b4008400181fa0002002c7170e2a4b14025833121ae0932001c0712ac600da000c005000600cc0f48143046608ac11e8001026a067c360817d0472473c2e080890126356444880390291000600a8003000a) (q (ReplayFast.packedGroup 3 0x32c4c695eb03c2024c01b813b023610fc26c85c1005e078c12e822b061a002a003c00102e600140d280b900060564006801b03a21514097846f000e07f400981f8801b1c240008005034a02e40018159000e085c0fe81f902da14bc36d868b011e08b4137808d1095001e0b98a34800303f40028007031e1b040bd80010a8d001e00185c502b20044003800d06be28d2006c15903a2003401b8070800f0044237802f0006085c047819d002a006c00f81d1001a4c6401b81e3045a050409d8969040e0084865843f003239ec04f80068033343c1a181d1025e04e40d79175015a00743598052802b000c10b80110b8a) (ReplayFast.packedGroup 1 0x240008005043d000600b8001001e000c2e2815901fa00cc01281d10a9a0d7c01d80b1015d00060018001000e05cc2e2835f003615140e88005034a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37253 : (runProg 6 (evenMask 217) (s37253,get4 s37253 0) p37253).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1.H1 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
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
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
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
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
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
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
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
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z506 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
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
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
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
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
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
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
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
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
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
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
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
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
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
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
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
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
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
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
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
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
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
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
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
  have Z1713 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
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
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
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
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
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
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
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
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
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
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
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
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2746 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2755 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2783 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2786 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2787 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2881 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2894 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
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
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3102 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3104 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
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
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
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
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3899 := (m.poolC true [13] [2, 4] 1 0 (by decide))
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3919 := (m.poolC true [28] [2, 4] 1 0 (by decide))
  have Z3923 := (m.poolC true [31] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3971 := (m.poolC true [62] [2, 4] 1 0 (by decide))
  have Z4050 := (m.poolC true [13, 19] [2] 1 0 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4118 := (m.poolC true [13, 62] [2] 1 0 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4122 := (m.poolC true [19, 21] [2] 1 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4132 := (m.poolC true [19, 26] [4] 0 1 (by decide))
  have Z4134 := (m.poolC true [19, 28] [2] 1 0 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4146 := (m.poolC true [19, 37] [2] 1 0 (by decide))
  have Z4148 := (m.poolC true [19, 37] [4] 0 1 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4160 := (m.poolC true [19, 44] [4] 0 1 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4163 := (m.poolC true [19, 47] [4] 0 0 (by decide))
  have Z4164 := (m.poolC true [19, 47] [4] 0 1 (by decide))
  have Z4165 := (m.poolC true [19, 49] [2] 0 0 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4186 := (m.poolC true [19, 62] [2] 1 0 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4194 := (m.poolC true [21, 26] [2] 1 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4207 := (m.poolC true [21, 35] [4] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4219 := (m.poolC true [21, 42] [4] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4229 := (m.poolC true [21, 49] [2] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4234 := (m.poolC true [21, 50] [2] 1 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4250 := (m.poolC true [21, 62] [2] 1 0 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4289 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4305 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [4] 0 1 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4326 := (m.poolC true [26, 37] [2] 1 0 (by decide))
  have Z4327 := (m.poolC true [26, 37] [4] 0 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [4] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4423 := (m.poolC true [31, 35] [4] 0 0 (by decide))
  have Z4425 := (m.poolC true [31, 37] [2] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4469 := (m.poolC true [35, 37] [2] 0 0 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4479 := (m.poolC true [35, 42] [4] 0 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4491 := (m.poolC true [35, 49] [4] 0 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4507 := (m.poolC true [35, 59] [4] 0 0 (by decide))
  have Z4509 := (m.poolC true [35, 62] [2] 0 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4511 := (m.poolC true [35, 62] [4] 0 0 (by decide))
  have Z4512 := (m.poolC true [35, 62] [4] 0 1 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4534 := (m.poolC true [37, 50] [2] 1 0 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4550 := (m.poolC true [37, 62] [2] 1 0 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [4] 0 1 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4685 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [2] 1 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5971 := (m.poolC false [3, 15] [60] 0 0 (by decide))
  have Z5985 := (m.poolC false [3, 23] [57] 0 0 (by decide))
  have Z5987 := (m.poolC false [3, 23] [60] 0 0 (by decide))
  have Z5991 := (m.poolC false [3, 27] [60] 0 0 (by decide))
  have Z6015 := (m.poolC false [3, 43] [60] 0 0 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6035 := (m.poolC false [5, 10] [60] 0 0 (by decide))
  have Z6039 := (m.poolC false [5, 12] [60] 0 0 (by decide))
  have Z6059 := (m.poolC false [5, 23] [60] 0 0 (by decide))
  have Z6067 := (m.poolC false [5, 30] [60] 0 0 (by decide))
  have Z6075 := (m.poolC false [5, 34] [60] 0 0 (by decide))
  have Z6079 := (m.poolC false [5, 36] [60] 0 0 (by decide))
  have Z6087 := (m.poolC false [5, 43] [60] 0 0 (by decide))
  have Z6099 := (m.poolC false [5, 54] [60] 0 0 (by decide))
  have Z6175 := (m.poolC false [10, 15] [60] 0 0 (by decide))
  have Z6247 := (m.poolC false [12, 20] [60] 0 0 (by decide))
  have Z6271 := (m.poolC false [12, 36] [60] 0 0 (by decide))
  have Z6323 := (m.poolC false [15, 34] [60] 0 0 (by decide))
  have Z6335 := (m.poolC false [15, 43] [60] 0 0 (by decide))
  have Z6357 := (m.poolC false [17, 23] [57] 0 0 (by decide))
  have Z6359 := (m.poolC false [17, 23] [60] 0 0 (by decide))
  have Z6363 := (m.poolC false [17, 27] [60] 0 0 (by decide))
  have Z6407 := (m.poolC false [18, 23] [60] 0 0 (by decide))
  have Z6409 := (m.poolC false [18, 27] [57] 0 0 (by decide))
  have Z6411 := (m.poolC false [18, 27] [60] 0 0 (by decide))
  have Z6471 := (m.poolC false [20, 36] [60] 0 0 (by decide))
  have Z6495 := (m.poolC false [23, 27] [60] 0 0 (by decide))
  have Z6503 := (m.poolC false [23, 33] [60] 0 0 (by decide))
  have Z6507 := (m.poolC false [23, 34] [60] 0 0 (by decide))
  have Z6519 := (m.poolC false [23, 43] [60] 0 0 (by decide))
  have Z6521 := (m.poolC false [23, 46] [57] 0 0 (by decide))
  have Z6527 := (m.poolC false [23, 51] [60] 0 0 (by decide))
  have Z6553 := (m.poolC false [27, 43] [57] 0 0 (by decide))
  have Z6555 := (m.poolC false [27, 43] [60] 0 0 (by decide))
  have Z6559 := (m.poolC false [27, 46] [60] 0 0 (by decide))
  have Z6563 := (m.poolC false [27, 51] [60] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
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
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 54] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 46] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [12, 18, 23] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 36, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 36, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h28 h30 h40 h52 h56 h63 h64 h76 h84 h90 h102 h106 h107 h110 h117 h120 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u104 := (R u40 Z2030 40)
  have u42 := (R u106 Z2136 106)
  have u53 := (R u117 Z2719 117)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u122 := (R u126 (R u121 (R u106 Z2997 106) 121) 126)
  have u125 := (R u126 (R u121 (R u117 Z3155 117) 121) 126)
  have good : Claims4 f s37253 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3645,(R (R Z7766 u28 28) u52 52),(R u1 Z3 1)⟩,⟨(R u71 Z733 71),(R Z4907 u84 84),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1574,(R (R Z5646 u63 63) u127 127),Z1574,Z1574⟩,⟨(R u121 (R u117 Z2550 117) 121),Z7038,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩⟩,⟨⟨Z164,Z3874,Z164,Z164⟩,⟨(R (R Z911 u84 84) u90 90),(R (R Z5064 u84 84) u107 107),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R u106 Z1746 106),Z6079,(R u106 Z1746 106),(R u106 Z1746 106)⟩,⟨(R (R u117 Z2771 117) u125 125),Z7239,(R (R u117 Z2771 117) u125 125),(R (R u117 Z2771 117) u125 125)⟩⟩,⟨⟨(R u71 Z361 71),Z4200,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1110,(R Z5200 u90 90),Z1110,Z1110⟩,⟨(R u40 (R u7 Z1986 7) 40),Z6789,(R u40 (R u7 Z1986 7) 40),(R u40 (R u7 Z1986 7) 40)⟩,⟨(R Z3118 u122 122),Z7435,(R Z3118 u122 122),(R Z3118 u122 122)⟩⟩,⟨⟨(R u76 Z590 76),(R Z4434 u107 107),(R u76 Z590 76),(R u76 Z590 76)⟩,⟨(R (R Z1311 u28 28) u30 30),(R (R Z5388 u90 90) u107 107),(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨Z2304,Z6900,Z2304,Z2304⟩,⟨Z3451,(R Z7588 u28 28),Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),Z3696,(R Z7813 u52 52),(R u65 Z21 65)⟩,⟨Z782,(R Z4937 u90 90),Z782,Z782⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R Z5701 u63 63) u127 127),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R Z2610 u122 122),Z7081,(R Z2610 u122 122),(R Z2610 u122 122)⟩⟩,⟨⟨Z264,(R Z4052 u84 84),Z264,Z264⟩,⟨Z954,(R (R Z5086 u84 84) u90 90),Z954,Z954⟩,⟨(R Z1815 u107 107),Z6503,(R Z1815 u107 107),(R Z1815 u107 107)⟩,⟨(R u117 Z2864 117),Z7262,(R u117 Z2864 117),(R u117 Z2864 117)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4254 u90 90),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u7 Z1139 7),(R (R Z5246 u63 63) u127 127),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u56 (R u40 Z2036 40) 56),(R Z6829 u28 28),(R u56 (R u40 Z2036 40) 56),(R u56 (R u40 Z2036 40) 56)⟩,⟨(R u126 Z3306 126),Z7464,(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨Z628,(R (R Z4509 u63 63) u127 127),Z628,Z628⟩,⟨Z1377,Z5431,Z1377,Z1377⟩,⟨(R u62 Z2358 62),Z6923,(R u62 Z2358 62),(R u62 Z2358 62)⟩,⟨Z3505,(R Z7643 u28 28),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3756,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u76 Z803 76),(R (R Z4978 u63 63) u127 127),(R u76 Z803 76),(R u76 Z803 76)⟩,⟨Z1650,(R (R (R Z5795 u63 63) u107 107) u127 127),Z1650,Z1650⟩,⟨Z2649,Z7138,Z2649,Z2649⟩⟩,⟨⟨(R u7 Z308 7),(R Z4124 u84 84),(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R Z1046 u53 53),(R (R (R Z5114 u63 63) u84 84) u127 127),(R Z1046 u53 53),(R Z1046 u53 53)⟩,⟨Z1847,Z6724,Z1847,Z1847⟩,⟨(R u121 Z2956 121),Z7300,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u106 (R u76 Z479 76) 106),(R Z4294 u90 90),(R u106 (R u76 Z479 76) 106),(R u106 (R u76 Z479 76) 106)⟩,⟨(R u71 Z1175 71),(R (R Z5291 u63 63) u127 127),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u106 Z2171 106),(R Z6847 u28 28),(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨Z3355,Z7493,Z3355,Z3355⟩⟩,⟨⟨Z659,(R Z4602 u107 107),Z659,Z659⟩,⟨(R u76 Z1430 76),Z5494,(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨(R (R Z2452 u107 107) u127 127),Z6956,(R (R Z2452 u107 107) u127 127),(R (R Z2452 u107 107) u127 127)⟩,⟨Z3547,(R Z7703 u52 52),Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3830,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z864,Z5029,Z864,Z864⟩,⟨(R u65 Z1695 65),(R (R Z5846 u63 63) u127 127),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2700,Z7189,Z2700,Z2700⟩⟩,⟨⟨(R u71 Z329 71),(R Z4164 u84 84),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1083,(R (R (R (R Z5164 u63 63) u84 84) u107 107) u127 127),Z1083,Z1083⟩,⟨(R Z1894 u53 53),Z6753,(R Z1894 u53 53),(R Z1894 u53 53)⟩,⟨(R u121 Z3046 121),(R (R Z7360 u28 28) u52 52),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u76 Z573 76),Z4344,(R u76 Z573 76),(R u76 Z573 76)⟩,⟨(R Z1232 u120 120),(R Z5346 u90 90),(R Z1232 u120 120),(R Z1232 u120 120)⟩,⟨Z2250,(R Z6881 u52 52),Z2250,Z2250⟩,⟨Z3413,(R Z7528 u28 28),Z3413,Z3413⟩⟩,⟨⟨(R Z700 u110 110),(R (R Z4670 u63 63) u127 127),(R Z700 u110 110),(R Z700 u110 110)⟩,⟨(R Z1496 u125 125),(R (R Z5580 u63 63) u127 127),(R Z1496 u125 125),(R Z1496 u125 125)⟩,⟨(R (R Z2502 u104 104) u110 110),(R Z6994 u28 28),(R (R Z2502 u104 104) u110 110),(R (R Z2502 u104 104) u110 110)⟩,⟨Z3611,(R Z7741 u28 28),Z3611,Z3611⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3658,Z7772,(R u1 Z7 1)⟩,⟨(R u71 Z742 71),(R Z4914 u84 84),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1582,(R Z5661 u102 102),Z1582,Z1582⟩,⟨(R Z2582 u52 52),Z7055,(R Z2582 u52 52),(R Z2582 u52 52)⟩⟩,⟨⟨(R u76 Z185 76),Z3878,(R u76 Z185 76),(R u76 Z185 76)⟩,⟨(R Z915 u90 90),(R Z5071 u84 84),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨(R Z1761 u102 102),Z6247,(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨(R u62 (R u56 Z2787 56) 62),Z7244,(R u62 (R u56 Z2787 56) 62),(R u62 (R u56 Z2787 56) 62)⟩⟩,⟨⟨(R u71 Z366 71),(R Z4219 u107 107),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1118,(R Z5206 u90 90),Z1118,Z1118⟩,⟨(R u7 Z1993 7),(R Z6796 u28 28),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u62 (R u57 Z3130 57) 62),(R Z7442 u52 52),(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨(R u76 Z594 76),(R (R Z4466 u63 63) u127 127),(R u76 Z594 76),(R u76 Z594 76)⟩,⟨Z1358,(R (R (R Z5396 u63 63) u90 90) u127 127),Z1358,Z1358⟩,⟨Z2319,Z6905,Z2319,Z2319⟩,⟨Z3458,(R Z7593 u28 28),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3727,Z7829,(R u65 Z25 65)⟩,⟨Z787,(R Z4945 u90 90),Z787,Z787⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R (R Z5724 u63 63) u102 102) u107 107) u127 127),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨Z2625,Z7092,Z2625,Z2625⟩⟩,⟨⟨Z270,Z4062,Z270,Z270⟩,⟨(R Z967 u84 84),(R (R Z5091 u84 84) u102 102),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R u40 Z1819 40),(R Z6527 u52 52),(R u40 Z1819 40),(R u40 Z1819 40)⟩,⟨(R u56 (R u40 Z2894 40) 56),Z7274,(R u56 (R u40 Z2894 40) 56),(R u56 (R u40 Z2894 40) 56)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4266 u90 90),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u7 Z1146 7),Z5253,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u56 (R u40 Z2047 40) 56),Z6833,(R u56 (R u40 Z2047 40) 56),(R u56 (R u40 Z2047 40) 56)⟩,⟨Z3319,Z7471,Z3319,Z3319⟩⟩,⟨⟨Z635,(R Z4523 u102 102),Z635,Z635⟩,⟨Z1384,(R Z5445 u107 107),Z1384,Z1384⟩,⟨Z2401,Z6934,Z2401,Z2401⟩,⟨Z3515,Z7672,Z3515,Z3515⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3763,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u1 Z817 1),(R (R Z4990 u63 63) u127 127),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1654,(R (R (R Z5806 u63 63) u107 107) u127 127),Z1654,Z1654⟩,⟨Z2656,Z7151,Z2656,Z2656⟩⟩,⟨⟨(R u7 Z316 7),(R Z4130 u84 84),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u117 Z1053 117),(R Z5121 u84 84),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨Z1854,Z6733,Z1854,Z1854⟩,⟨(R u121 Z2963 121),Z7309,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z506,(R (R (R Z4310 u63 63) u90 90) u127 127),Z506,Z506⟩,⟨(R u56 Z1189 56),Z5298,(R u56 Z1189 56),(R u56 Z1189 56)⟩,⟨(R (R u106 Z2186 106) u122 122),(R Z6854 u52 52),(R (R u106 Z2186 106) u122 122),(R (R u106 Z2186 106) u122 122)⟩,⟨Z3373,Z7503,Z3373,Z3373⟩⟩,⟨⟨Z670,Z4623,Z670,Z670⟩,⟨Z1461,Z5509,Z1461,Z1461⟩,⟨(R u40 Z2459 40),(R Z6969 u52 52),(R u40 Z2459 40),(R u40 Z2459 40)⟩,⟨Z3564,Z7715,Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3840,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z876,Z5037,Z876,Z876⟩,⟨(R u65 Z1703 65),Z5971,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R (R Z2717 u84 84) u120 120),Z7195,(R (R Z2717 u84 84) u120 120),(R (R Z2717 u84 84) u120 120)⟩⟩,⟨⟨(R u71 Z333 71),(R Z4170 u84 84),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R Z1098 u30 30),(R Z5173 u84 84),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨(R u117 Z1914 117),Z6764,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨Z3071,Z7398,Z3071,Z3071⟩⟩,⟨⟨(R u76 Z577 76),Z4362,(R u76 Z577 76),(R u76 Z577 76)⟩,⟨(R u57 Z1239 57),(R (R Z5352 u90 90) u102 102),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R (R Z2268 u12 12) u42 42),Z6887,(R (R Z2268 u12 12) u42 42),(R (R Z2268 u12 12) u42 42)⟩,⟨Z3422,Z7549,Z3422,Z3422⟩⟩,⟨⟨(R Z704 u110 110),Z4686,(R Z704 u110 110),(R Z704 u110 110)⟩,⟨(R u126 Z1530 126),(R (R Z5597 u63 63) u127 127),(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨Z2507,Z7002,Z2507,Z2507⟩,⟨Z3616,(R Z7747 u28 28),Z3616,Z3616⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3670,Z7791,(R u1 Z13 1)⟩,⟨(R u71 Z749 71),(R Z4921 u90 90),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1600,(R Z5678 u107 107),Z1600,Z1600⟩,⟨Z2589,Z7061,Z2589,Z2589⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R Z3903 u84 84),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z924,(R (R Z5075 u84 84) u90 90),Z924,Z924⟩,⟨Z1788,Z6357,Z1788,Z1788⟩,⟨(R u126 (R u117 Z2803 117) 126),(R Z7248 u28 28),(R u126 (R u117 Z2803 117) 126),(R u126 (R u117 Z2803 117) 126)⟩⟩,⟨⟨(R u1 Z389 1),Z4228,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1125,(R (R Z5221 u63 63) u127 127),Z1125,Z1125⟩,⟨(R u71 Z2016 71),(R Z6804 u52 52),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u62 Z3191 62),(R Z7449 u28 28),(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨(R u76 Z598 76),(R Z4478 u107 107),(R u76 Z598 76),(R u76 Z598 76)⟩,⟨Z1368,(R Z5403 u90 90),Z1368,Z1368⟩,⟨Z2336,Z6910,Z2336,Z2336⟩,⟨Z3472,Z7602,Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3733,(R Z7849 u52 52),(R u65 Z29 65)⟩,⟨(R u76 Z795 76),(R Z4955 u102 102),(R u76 Z795 76),(R u76 Z795 76)⟩,⟨Z1638,(R (R (R Z5731 u63 63) u102 102) u127 127),Z1638,Z1638⟩,⟨Z2640,Z7119,Z2640,Z2640⟩⟩,⟨⟨Z294,(R Z4080 u102 102),Z294,Z294⟩,⟨Z973,(R Z5097 u84 84),Z973,Z973⟩,⟨(R u40 Z1825 40),(R (R Z6563 u28 28) u52 52),(R u40 Z1825 40),(R u40 Z1825 40)⟩,⟨(R u57 Z2941 57),Z7287,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨Z446,(R (R Z4278 u90 90) u107 107),Z446,Z446⟩,⟨(R u71 Z1161 71),(R Z5261 u102 102),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u57 Z2099 57),Z6838,(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨Z3326,Z7476,Z3326,Z3326⟩⟩,⟨⟨Z647,(R Z4531 u102 102),Z647,Z647⟩,⟨Z1388,(R (R (R Z5463 u63 63) u102 102) u127 127),Z1388,Z1388⟩,⟨(R Z2425 u63 63),Z6939,(R Z2425 u63 63),(R Z2425 u63 63)⟩,⟨Z3524,(R Z7691 u28 28),Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3780,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u65 Z845 65),(R (R Z5001 u63 63) u127 127),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1658,Z5821,Z1658,Z1658⟩,⟨Z2660,Z7157,Z2660,Z2660⟩⟩,⟨⟨(R u71 Z320 71),(R Z4136 u84 84),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u117 Z1062 117),(R (R (R Z5139 u84 84) u102 102) u107 107),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z1864,(R Z6738 u28 28),Z1864,Z1864⟩,⟨(R u62 (R u57 Z2972 57) 62),Z7321,(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩⟩,⟨⟨(R Z517 u12 12),Z4316,(R Z517 u12 12),(R Z517 u12 12)⟩,⟨(R u56 Z1197 56),(R Z5314 u90 90),(R u56 Z1197 56),(R u56 Z1197 56)⟩,⟨Z2196,(R Z6861 u52 52),Z2196,Z2196⟩,⟨Z3380,Z7515,Z3380,Z3380⟩⟩,⟨⟨(R Z677 u30 30),Z4630,(R Z677 u30 30),(R Z677 u30 30)⟩,⟨Z1475,(R Z5535 u102 102),Z1475,Z1475⟩,⟨(R u40 Z2469 40),(R Z6982 u28 28),(R u40 Z2469 40),(R u40 Z2469 40)⟩,⟨Z3572,(R Z7728 u52 52),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3860,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z880,(R (R Z5046 u63 63) u127 127),Z880,Z880⟩,⟨Z1713,Z6015,Z1713,Z1713⟩,⟨(R u117 Z2755 117),Z7204,(R u117 Z2755 117),(R u117 Z2755 117)⟩⟩,⟨⟨(R u7 Z337 7),(R (R (R Z4186 u63 63) u84 84) u127 127),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R Z1102 u30 30),(R (R (R Z5182 u63 63) u84 84) u127 127),(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨Z1931,(R Z6769 u28 28),Z1931,Z1931⟩,⟨(R (R (R Z3097 u28 28) u52 52) u64 64),Z7404,(R (R (R Z3097 u28 28) u52 52) u64 64),(R (R (R Z3097 u28 28) u52 52) u64 64)⟩⟩,⟨⟨(R u76 Z581 76),Z4396,(R u76 Z581 76),(R u76 Z581 76)⟩,⟨(R u121 Z1274 121),(R (R Z5365 u90 90) u102 102),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u106 Z2282 106),(R Z6891 u28 28),(R u106 Z2282 106),(R u106 Z2282 106)⟩,⟨Z3428,(R Z7568 u28 28),Z3428,Z3428⟩⟩,⟨⟨(R u7 Z713 7),(R (R Z4706 u63 63) u127 127),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u126 Z1542 126),(R (R (R Z5624 u63 63) u107 107) u127 127),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨(R u57 Z2522 57),Z7018,(R u57 Z2522 57),(R u57 Z2522 57)⟩,⟨Z3620,(R (R Z7752 u28 28) u52 52),Z3620,Z3620⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3689,Z7800,(R u1 Z17 1)⟩,⟨Z778,Z4930,Z778,Z778⟩,⟨(R Z1604 u127 127),Z5688,(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨Z2602,Z7073,Z2602,Z2602⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R Z3939 u107 107),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z940,(R (R Z5080 u84 84) u90 90),Z940,Z940⟩,⟨Z1794,(R Z6409 u28 28),Z1794,Z1794⟩,⟨(R u56 Z2831 56),(R (R Z7255 u28 28) u52 52),(R u56 Z2831 56),(R u56 Z2831 56)⟩⟩,⟨⟨(R u1 Z398 1),Z4234,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1129,(R Z5238 u107 107),Z1129,Z1129⟩,⟨(R u71 Z2022 71),Z6814,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u126 Z3208 126),Z7454,(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨Z620,Z4491,Z620,Z620⟩,⟨Z1373,(R (R (R Z5417 u63 63) u90 90) u127 127),Z1373,Z1373⟩,⟨(R (R Z2345 u110 110) u125 125),Z6919,(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩,⟨Z3498,Z7627,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3750,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z799,(R (R Z4965 u63 63) u127 127),Z799,Z799⟩,⟨Z1643,(R Z5741 u102 102),Z1643,Z1643⟩,⟨Z2645,(R Z7129 u28 28),Z2645,Z2645⟩⟩,⟨⟨(R Z298 u102 102),Z4115,(R Z298 u102 102),(R Z298 u102 102)⟩,⟨(R (R Z995 u28 28) u52 52),(R (R Z5106 u84 84) u107 107),(R (R Z995 u28 28) u52 52),(R (R Z995 u28 28) u52 52)⟩,⟨Z1833,Z6717,Z1833,Z1833⟩,⟨(R u57 Z2946 57),Z7294,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u76 Z467 76),(R Z4289 u90 90),(R u76 Z467 76),(R u76 Z467 76)⟩,⟨(R u71 Z1169 71),(R Z5278 u107 107),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u121 Z2126 121),(R Z6842 u28 28),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3339,Z7489,Z3339,Z3339⟩⟩,⟨⟨Z652,(R (R (R Z4550 u63 63) u102 102) u127 127),Z652,Z652⟩,⟨Z1392,(R (R Z5487 u63 63) u127 127),Z1392,Z1392⟩,⟨(R (R Z2448 u107 107) u127 127),Z6948,(R (R Z2448 u107 107) u127 127),(R (R Z2448 u107 107) u127 127)⟩,⟨Z3531,(R Z7696 u28 28),Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3824,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u65 Z853 65),(R Z5007 u102 102),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u1 Z1672 1),(R (R Z5837 u63 63) u127 127),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2664,Z7174,Z2664,Z2664⟩⟩,⟨⟨(R u71 Z325 71),(R (R Z4154 u84 84) u107 107),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1076,(R (R Z5143 u84 84) u102 102),Z1076,Z1076⟩,⟨(R Z1869 u104 104),Z6745,(R Z1869 u104 104),(R Z1869 u104 104)⟩,⟨(R u57 Z3022 57),(R Z7353 u28 28),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u76 Z522 76),(R Z4327 u102 102),(R u76 Z522 76),(R u76 Z522 76)⟩,⟨Z1222,(R (R (R Z5326 u63 63) u90 90) u127 127),Z1222,Z1222⟩,⟨Z2212,(R Z6867 u52 52),Z2212,Z2212⟩,⟨Z3386,(R Z7520 u52 52),Z3386,Z3386⟩⟩,⟨⟨Z681,Z4651,Z681,Z681⟩,⟨Z1485,Z5559,Z1485,Z1485⟩,⟨Z2487,Z6988,Z2487,Z2487⟩,⟨Z3593,(R Z7737 u28 28),Z3593,Z3593⟩⟩⟩,⟨⟨⟨Z141,Z3864,Z141,Z141⟩,⟨Z885,(R Z5059 u84 84),Z885,Z885⟩,⟨Z1735,Z6039,Z1735,Z1735⟩,⟨(R (R u117 Z2766 117) u125 125),Z7223,(R (R u117 Z2766 117) u125 125),(R (R u117 Z2766 117) u125 125)⟩⟩,⟨⟨(R u40 (R u7 Z341 7) 40),Z4194,(R u40 (R u7 Z341 7) 40),(R u40 (R u7 Z341 7) 40)⟩,⟨Z1106,(R Z5195 u90 90),Z1106,Z1106⟩,⟨Z1949,Z6780,Z1949,Z1949⟩,⟨Z3114,(R Z7413 u28 28),Z3114,Z3114⟩⟩,⟨⟨(R u76 Z586 76),(R (R Z4419 u63 63) u127 127),(R u76 Z586 76),(R u76 Z586 76)⟩,⟨(R u121 Z1280 121),(R (R Z5371 u90 90) u102 102),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u76 Z2286 76),Z6895,(R u76 Z2286 76),(R u76 Z2286 76)⟩,⟨Z3445,Z7581,Z3445,Z3445⟩⟩,⟨⟨(R u7 Z720 7),(R (R Z4732 u63 63) u127 127),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1554,Z5633,Z1554,Z1554⟩,⟨(R u121 Z2542 121),Z7031,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3637,(R Z7758 u28 28),Z3637,Z3637⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3647,(R Z7767 u28 28),(R u1 Z4 1)⟩,⟨(R u71 Z736 71),(R Z4908 u84 84),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R Z1578 u63 63),(R (R Z5652 u63 63) u127 127),(R Z1578 u63 63),(R Z1578 u63 63)⟩,⟨(R u121 (R u117 Z2551 117) 121),Z7042,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩⟩,⟨⟨(R Z166 u12 12),Z3875,(R Z166 u12 12),(R Z166 u12 12)⟩,⟨(R (R Z912 u84 84) u90 90),(R Z5066 u84 84),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨(R u106 Z1752 106),Z6087,(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨Z2772,Z7240,Z2772,Z2772⟩⟩,⟨⟨(R u71 Z362 71),Z4207,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1112,(R Z5201 u90 90),Z1112,Z1112⟩,⟨(R u40 (R u7 Z1987 7) 40),(R Z6791 u52 52),(R u40 (R u7 Z1987 7) 40),(R u40 (R u7 Z1987 7) 40)⟩,⟨(R Z3120 u122 122),Z7436,(R Z3120 u122 122),(R Z3120 u122 122)⟩⟩,⟨⟨(R u76 Z591 76),Z4442,(R u76 Z591 76),(R u76 Z591 76)⟩,⟨(R Z1312 u28 28),(R (R (R (R Z5389 u63 63) u90 90) u107 107) u127 127),(R Z1312 u28 28),(R Z1312 u28 28)⟩,⟨Z2310,Z6901,Z2310,Z2310⟩,⟨Z3452,(R Z7589 u28 28),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),Z3716,(R Z7815 u52 52),(R u65 Z22 65)⟩,⟨(R Z783 u12 12),(R Z4938 u90 90),(R Z783 u12 12),(R Z783 u12 12)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R Z5707 u63 63) u127 127),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R Z2611 u122 122),Z7082,(R Z2611 u122 122),(R Z2611 u122 122)⟩⟩,⟨⟨Z267,Z4056,Z267,Z267⟩,⟨Z958,(R (R (R (R Z5087 u63 63) u84 84) u90 90) u127 127),Z958,Z958⟩,⟨(R Z1816 u107 107),Z6507,(R Z1816 u107 107),(R Z1816 u107 107)⟩,⟨(R (R Z2876 u120 120) u127 127),Z7264,(R (R Z2876 u120 120) u127 127),(R (R Z2876 u120 120) u127 127)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4256 u90 90),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u7 Z1141 7),(R Z5247 u102 102),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u40 Z2041 40),Z6830,(R u40 Z2041 40),(R u40 Z2041 40)⟩,⟨(R (R Z3315 u120 120) u127 127),Z7465,(R (R Z3315 u120 120) u127 127),(R (R Z3315 u120 120) u127 127)⟩⟩,⟨⟨Z629,(R (R Z4510 u63 63) u127 127),Z629,Z629⟩,⟨Z1378,(R Z5432 u102 102),Z1378,Z1378⟩,⟨(R u62 Z2362 62),Z6925,(R u62 Z2362 62),(R u62 Z2362 62)⟩,⟨Z3509,(R Z7645 u28 28),Z3509,Z3509⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3757,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z808,Z4979,Z808,Z808⟩,⟨Z1651,(R Z5796 u107 107),Z1651,Z1651⟩,⟨Z2651,Z7142,Z2651,Z2651⟩⟩,⟨⟨(R u7 Z309 7),(R (R Z4126 u84 84) u90 90),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R Z1047 u53 53),(R (R Z5116 u84 84) u102 102),(R Z1047 u53 53),(R Z1047 u53 53)⟩,⟨Z1848,Z6727,Z1848,Z1848⟩,⟨(R u121 Z2957 121),Z7303,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u106 (R u76 Z481 76) 106),(R Z4305 u90 90),(R u106 (R u76 Z481 76) 106),(R u106 (R u76 Z481 76) 106)⟩,⟨Z1182,Z5292,Z1182,Z1182⟩,⟨(R u106 Z2177 106),Z6849,(R u106 Z2177 106),(R u106 Z2177 106)⟩,⟨Z3357,Z7494,Z3357,Z3357⟩⟩,⟨⟨Z663,(R (R (R Z4618 u63 63) u107 107) u127 127),Z663,Z663⟩,⟨(R u76 Z1439 76),(R (R Z5498 u63 63) u127 127),(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨(R (R Z2453 u107 107) u127 127),Z6959,(R (R Z2453 u107 107) u127 127),(R (R Z2453 u107 107) u127 127)⟩,⟨Z3548,Z7705,Z3548,Z3548⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3832,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z866,Z5030,Z866,Z866⟩,⟨(R u65 Z1698 65),(R (R Z5852 u63 63) u127 127),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2706,Z7191,Z2706,Z2706⟩⟩,⟨⟨(R u71 Z330 71),(R Z4165 u84 84),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1088,(R Z5165 u84 84),Z1088,Z1088⟩,⟨(R Z1897 u53 53),(R Z6754 u28 28),(R Z1897 u53 53),(R Z1897 u53 53)⟩,⟨(R u121 Z3048 121),Z7367,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u76 Z574 76),Z4346,(R u76 Z574 76),(R u76 Z574 76)⟩,⟨(R (R Z1233 u84 84) u120 120),(R Z5347 u90 90),(R (R Z1233 u84 84) u120 120),(R (R Z1233 u84 84) u120 120)⟩,⟨Z2259,Z6884,Z2259,Z2259⟩,⟨Z3415,(R (R Z7529 u28 28) u52 52),Z3415,Z3415⟩⟩,⟨⟨(R Z701 u110 110),(R (R Z4671 u63 63) u127 127),(R Z701 u110 110),(R Z701 u110 110)⟩,⟨(R Z1497 u125 125),(R (R Z5586 u63 63) u127 127),(R Z1497 u125 125),(R Z1497 u125 125)⟩,⟨(R Z2503 u110 110),(R Z6995 u28 28),(R Z2503 u110 110),(R Z2503 u110 110)⟩,⟨Z3613,(R Z7742 u28 28),Z3613,Z3613⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3661,Z7778,(R u1 Z9 1)⟩,⟨(R u71 Z745 71),(R Z4915 u84 84),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1585,(R (R (R Z5662 u63 63) u102 102) u127 127),Z1585,Z1585⟩,⟨(R Z2584 u52 52),Z7056,(R Z2584 u52 52),(R Z2584 u52 52)⟩⟩,⟨⟨(R Z190 u84 84),Z3879,(R Z190 u84 84),(R Z190 u84 84)⟩,⟨(R (R Z916 u84 84) u90 90),(R (R (R Z5072 u63 63) u84 84) u127 127),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨Z1765,Z6271,Z1765,Z1765⟩,⟨(R u62 Z2789 62),Z7245,(R u62 Z2789 62),(R u62 Z2789 62)⟩⟩,⟨⟨(R u71 Z368 71),Z4223,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1121,(R (R (R Z5207 u63 63) u90 90) u127 127),Z1121,Z1121⟩,⟨(R u7 Z1995 7),Z6797,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u62 (R u57 Z3131 57) 62),(R Z7444 u28 28),(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨(R u76 Z595 76),(R (R Z4467 u63 63) u127 127),(R u76 Z595 76),(R u76 Z595 76)⟩,⟨(R Z1363 u28 28),(R Z5397 u90 90),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2320,Z6906,Z2320,Z2320⟩,⟨Z3469,(R Z7594 u28 28),Z3469,Z3469⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3729,(R Z7830 u52 52),(R u65 Z26 65)⟩,⟨Z788,(R Z4946 u90 90),Z788,Z788⟩,⟨Z1633,(R Z5725 u102 102),Z1633,Z1633⟩,⟨Z2632,Z7096,Z2632,Z2632⟩⟩,⟨⟨Z285,Z4064,Z285,Z285⟩,⟨(R Z968 u84 84),(R (R Z5093 u84 84) u107 107),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨Z1820,(R Z6553 u28 28),Z1820,Z1820⟩,⟨(R (R u56 (R Z2900 u52 52) 56) u64 64),(R Z7276 u52 52),(R (R u56 (R Z2900 u52 52) 56) u64 64),(R (R u56 (R Z2900 u52 52) 56) u64 64)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4267 u90 90),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u7 Z1148 7),(R (R Z5257 u63 63) u127 127),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u40 Z2052 40),Z6835,(R u40 Z2052 40),(R u40 Z2052 40)⟩,⟨Z3321,(R Z7472 u52 52),Z3321,Z3321⟩⟩,⟨⟨Z638,(R Z4524 u102 102),Z638,Z638⟩,⟨Z1385,Z5447,Z1385,Z1385⟩,⟨Z2402,Z6935,Z2402,Z2402⟩,⟨Z3517,(R Z7688 u28 28),Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3775,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u1 Z823 1),(R Z4991 u102 102),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1655,(R (R (R Z5810 u63 63) u107 107) u127 127),Z1655,Z1655⟩,⟨Z2657,Z7154,Z2657,Z2657⟩⟩,⟨⟨(R u7 Z317 7),(R Z4131 u84 84),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1054,(R Z5125 u84 84),Z1054,Z1054⟩,⟨Z1858,Z6734,Z1858,Z1858⟩,⟨(R (R (R u121 Z2964 121) u122 122) u125 125),Z7316,(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R (R u121 Z2964 121) u122 122) u125 125)⟩⟩,⟨⟨Z512,(R (R (R Z4311 u63 63) u90 90) u127 127),Z512,Z512⟩,⟨(R u56 Z1191 56),Z5301,(R u56 Z1191 56),(R u56 Z1191 56)⟩,⟨(R (R (R u106 Z2187 106) u110 110) u122 122),Z6856,(R (R (R u106 Z2187 106) u110 110) u122 122),(R (R (R u106 Z2187 106) u110 110) u122 122)⟩,⟨Z3375,(R Z7512 u28 28),Z3375,Z3375⟩⟩,⟨⟨(R Z673 u30 30),Z4624,(R Z673 u30 30),(R Z673 u30 30)⟩,⟨(R Z1469 u30 30),(R Z5521 u102 102),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨Z2461,Z6973,Z2461,Z2461⟩,⟨Z3566,(R Z7716 u52 52),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3854,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z877,(R (R Z5041 u63 63) u127 127),Z877,Z877⟩,⟨(R u65 Z1704 65),Z5985,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R (R Z2718 u84 84) u120 120),(R Z7200 u52 52),(R (R Z2718 u84 84) u120 120),(R (R Z2718 u84 84) u120 120)⟩⟩,⟨⟨Z334,(R Z4172 u84 84),Z334,Z334⟩,⟨Z1099,(R (R (R Z5177 u63 63) u84 84) u127 127),Z1099,Z1099⟩,⟨(R Z1919 u102 102),Z6766,(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R (R Z3092 u52 52) u64 64),Z7400,(R (R Z3092 u52 52) u64 64),(R (R Z3092 u52 52) u64 64)⟩⟩,⟨⟨(R u76 Z578 76),(R (R Z4366 u63 63) u127 127),(R u76 Z578 76),(R u76 Z578 76)⟩,⟨(R u57 Z1242 57),(R (R Z5354 u90 90) u107 107),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u106 Z2279 106),Z6888,(R u106 Z2279 106),(R u106 Z2279 106)⟩,⟨Z3424,(R Z7550 u52 52),Z3424,Z3424⟩⟩,⟨⟨Z705,Z4687,Z705,Z705⟩,⟨(R u126 Z1535 126),(R Z5600 u102 102),(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨(R u57 Z2509 57),Z7006,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3617,(R Z7748 u28 28),Z3617,Z3617⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3675,Z7793,(R u1 Z14 1)⟩,⟨(R u71 Z751 71),Z4925,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R Z1601 u127 127),(R (R (R Z5679 u63 63) u107 107) u127 127),(R Z1601 u127 127),(R Z1601 u127 127)⟩,⟨Z2596,Z7064,Z2596,Z2596⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z3915,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z926,(R (R Z5076 u84 84) u90 90),Z926,Z926⟩,⟨Z1790,Z6359,Z1790,Z1790⟩,⟨(R u126 (R u117 Z2807 117) 126),(R Z7250 u28 28),(R u126 (R u117 Z2807 117) 126),(R u126 (R u117 Z2807 117) 126)⟩⟩,⟨⟨(R u1 Z392 1),Z4229,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1126,(R Z5224 u102 102),Z1126,Z1126⟩,⟨(R u71 Z2018 71),Z6807,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R (R u62 (R Z3194 u30 30) 62) u64 64),(R Z7450 u28 28),(R (R u62 (R Z3194 u30 30) 62) u64 64),(R (R u62 (R Z3194 u30 30) 62) u64 64)⟩⟩,⟨⟨Z599,(R Z4479 u107 107),Z599,Z599⟩,⟨Z1369,(R Z5406 u90 90),Z1369,Z1369⟩,⟨Z2339,Z6911,Z2339,Z2339⟩,⟨Z3475,(R Z7603 u52 52),Z3475,Z3475⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3735,(R Z7852 u52 52),(R u65 Z30 65)⟩,⟨(R u76 Z796 76),Z4958,(R u76 Z796 76),(R u76 Z796 76)⟩,⟨Z1639,(R Z5732 u102 102),Z1639,Z1639⟩,⟨Z2642,Z7120,Z2642,Z2642⟩⟩,⟨⟨(R Z295 u102 102),Z4092,(R Z295 u102 102),(R Z295 u102 102)⟩,⟨Z976,(R (R (R Z5101 u63 63) u84 84) u127 127),Z976,Z976⟩,⟨Z1827,Z6713,Z1827,Z1827⟩,⟨(R u57 Z2942 57),(R Z7288 u52 52),(R u57 Z2942 57),(R u57 Z2942 57)⟩⟩,⟨⟨(R Z461 u12 12),(R (R Z4279 u90 90) u107 107),(R Z461 u12 12),(R Z461 u12 12)⟩,⟨(R u71 Z1163 71),(R Z5262 u102 102),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u121 (R u106 Z2115 106) 121),(R Z6839 u28 28),(R u121 (R u106 Z2115 106) 121),(R u121 (R u106 Z2115 106) 121)⟩,⟨Z3328,(R Z7484 u52 52),Z3328,Z3328⟩⟩,⟨⟨Z649,(R Z4534 u102 102),Z649,Z649⟩,⟨Z1389,(R Z5474 u107 107),Z1389,Z1389⟩,⟨(R Z2426 u63 63),Z6942,(R Z2426 u63 63),(R Z2426 u63 63)⟩,⟨Z3527,(R Z7693 u28 28),Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3783,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u65 Z847 65),(R (R Z5003 u102 102) u107 107),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1659,(R (R Z5822 u63 63) u127 127),Z1659,Z1659⟩,⟨Z2661,Z7167,Z2661,Z2661⟩⟩,⟨⟨(R u71 Z321 71),(R Z4142 u84 84),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u117 Z1064 117),(R (R Z5140 u84 84) u102 102),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R Z1866 u104 104),Z6740,(R Z1866 u104 104),(R Z1866 u104 104)⟩,⟨Z3018,(R Z7322 u28 28),Z3018,Z3018⟩⟩,⟨⟨(R Z518 u12 12),Z4318,(R Z518 u12 12),(R Z518 u12 12)⟩,⟨(R u56 Z1200 56),(R (R Z5316 u90 90) u102 102),(R u56 Z1200 56),(R u56 Z1200 56)⟩,⟨Z2198,Z6863,Z2198,Z2198⟩,⟨Z3382,Z7516,Z3382,Z3382⟩⟩,⟨⟨(R Z678 u30 30),(R (R Z4646 u63 63) u127 127),(R Z678 u30 30),(R Z678 u30 30)⟩,⟨Z1476,(R Z5536 u102 102),Z1476,Z1476⟩,⟨(R u40 Z2472 40),Z6983,(R u40 Z2472 40),(R u40 Z2472 40)⟩,⟨Z3579,Z7729,Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3861,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z881,(R (R Z5056 u63 63) u127 127),Z881,Z881⟩,⟨Z1718,Z6029,Z1718,Z1718⟩,⟨(R u117 Z2757 117),Z7216,(R u117 Z2757 117),(R u117 Z2757 117)⟩⟩,⟨⟨(R u40 (R u7 Z338 7) 40),(R (R (R Z4187 u63 63) u84 84) u127 127),(R u40 (R u7 Z338 7) 40),(R u40 (R u7 Z338 7) 40)⟩,⟨Z1103,(R (R (R Z5186 u63 63) u84 84) u127 127),Z1103,Z1103⟩,⟨(R u40 Z1935 40),Z6772,(R u40 Z1935 40),(R u40 Z1935 40)⟩,⟨Z3102,Z7405,Z3102,Z3102⟩⟩,⟨⟨(R u76 Z582 76),Z4399,(R u76 Z582 76),(R u76 Z582 76)⟩,⟨(R u121 Z1276 121),(R (R Z5366 u90 90) u102 102),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u106 (R u76 Z2283 76) 106),Z6892,(R u106 (R u76 Z2283 76) 106),(R u106 (R u76 Z2283 76) 106)⟩,⟨Z3430,(R Z7578 u28 28),Z3430,Z3430⟩⟩,⟨⟨(R u7 Z714 7),(R (R Z4707 u63 63) u127 127),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u126 Z1546 126),Z5625,(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R u121 Z2535 121),(R Z7020 u52 52),(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3632,(R Z7753 u28 28),Z3632,Z3632⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3690,(R Z7801 u52 52),(R u1 Z18 1)⟩,⟨(R Z779 u12 12),Z4931,(R Z779 u12 12),(R Z779 u12 12)⟩,⟨(R Z1605 u127 127),Z5691,(R Z1605 u127 127),(R Z1605 u127 127)⟩,⟨Z2605,Z7074,Z2605,Z2605⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z3947,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z941,(R (R Z5081 u84 84) u90 90),Z941,Z941⟩,⟨Z1797,(R Z6411 u28 28),Z1797,Z1797⟩,⟨(R u56 Z2832 56),(R Z7256 u28 28),(R u56 Z2832 56),(R u56 Z2832 56)⟩⟩,⟨⟨(R u65 Z415 65),Z4247,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u7 Z1132 7),Z5240,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u71 Z2023 71),(R Z6816 u52 52),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u126 (R (R (R Z3210 u110 110) u122 122) u125 125) 126),Z7457,(R u126 (R (R (R Z3210 u110 110) u122 122) u125 125) 126),(R u126 (R (R (R Z3210 u110 110) u122 122) u125 125) 126)⟩⟩,⟨⟨Z621,Z4494,Z621,Z621⟩,⟨Z1374,Z5424,Z1374,Z1374⟩,⟨(R (R Z2346 u110 110) u125 125),Z6920,(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,⟨Z3500,(R Z7630 u52 52),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3752,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z800,(R Z4968 u102 102),Z800,Z800⟩,⟨Z1644,(R (R (R Z5742 u63 63) u102 102) u127 127),Z1644,Z1644⟩,⟨Z2646,(R Z7130 u28 28),Z2646,Z2646⟩⟩,⟨⟨(R u7 Z304 7),(R (R Z4118 u63 63) u127 127),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R (R Z996 u28 28) u52 52),(R Z5108 u84 84),(R (R Z996 u28 28) u52 52),(R (R Z996 u28 28) u52 52)⟩,⟨(R u40 Z1836 40),Z6719,(R u40 Z1836 40),(R u40 Z1836 40)⟩,⟨(R u57 Z2947 57),Z7295,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u106 (R u76 Z470 76) 106),(R Z4290 u90 90),(R u106 (R u76 Z470 76) 106),(R u106 (R u76 Z470 76) 106)⟩,⟨(R u71 Z1171 71),(R Z5279 u107 107),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u121 Z2128 121),(R Z6844 u28 28),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3351,Z7490,Z3351,Z3351⟩⟩,⟨⟨Z653,(R (R (R Z4551 u63 63) u102 102) u127 127),Z653,Z653⟩,⟨Z1393,Z5488,Z1393,Z1393⟩,⟨(R Z2449 u107 107),(R Z6949 u28 28),(R Z2449 u107 107),(R Z2449 u107 107)⟩,⟨Z3533,Z7698,Z3533,Z3533⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3827,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u65 Z854 65),(R Z5023 u107 107),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u65 Z1689 65),Z5838,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2665,Z7176,Z2665,Z2665⟩⟩,⟨⟨(R u71 Z326 71),(R Z4160 u84 84),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1077,(R (R (R (R Z5147 u63 63) u84 84) u102 102) u127 127),Z1077,Z1077⟩,⟨(R Z1870 u104 104),Z6748,(R Z1870 u104 104),(R Z1870 u104 104)⟩,⟨(R u57 Z3032 57),(R Z7355 u28 28),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u76 Z525 76),(R Z4334 u107 107),(R u76 Z525 76),(R u76 Z525 76)⟩,⟨(R Z1229 u84 84),(R (R Z5329 u90 90) u102 102),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨Z2242,Z6878,Z2242,Z2242⟩,⟨Z3388,(R Z7522 u28 28),Z3388,Z3388⟩⟩,⟨⟨Z683,Z4654,Z683,Z683⟩,⟨Z1487,(R (R Z5565 u63 63) u127 127),Z1487,Z1487⟩,⟨Z2490,(R Z6990 u52 52),Z2490,Z2490⟩,⟨Z3594,(R Z7738 u28 28),Z3594,Z3594⟩⟩⟩,⟨⟨⟨Z160,Z3866,Z160,Z160⟩,⟨Z887,(R Z5060 u84 84),Z887,Z887⟩,⟨(R Z1736 u42 42),Z6059,(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R (R u117 Z2767 117) u125 125),Z7224,(R (R u117 Z2767 117) u125 125),(R (R u117 Z2767 117) u125 125)⟩⟩,⟨⟨(R u7 Z342 7),Z4195,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1107,(R Z5196 u90 90),Z1107,Z1107⟩,⟨Z1977,Z6782,Z1977,Z1977⟩,⟨Z3115,Z7416,Z3115,Z3115⟩⟩,⟨⟨(R u76 Z587 76),Z4422,(R u76 Z587 76),(R u76 Z587 76)⟩,⟨(R Z1282 u90 90),(R (R (R (R Z5372 u63 63) u90 90) u102 102) u127 127),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨(R u76 Z2287 76),Z6897,(R u76 Z2287 76),(R u76 Z2287 76)⟩,⟨Z3446,Z7584,Z3446,Z3446⟩⟩,⟨⟨(R u7 Z722 7),(R Z4904 u84 84),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1555,(R (R Z5637 u63 63) u127 127),Z1555,Z1555⟩,⟨(R u121 (R u117 Z2544 117) 121),(R Z7032 u52 52),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3641,(R Z7763 u28 28),Z3641,Z3641⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3649,(R (R Z7768 u28 28) u52 52),(R u1 Z5 1)⟩,⟨(R u71 Z739 71),(R (R Z4910 u84 84) u102 102),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1580,(R Z5655 u102 102),Z1580,Z1580⟩,⟨Z2560,Z7046,Z2560,Z2560⟩⟩,⟨⟨(R u76 Z178 76),Z3876,(R u76 Z178 76),(R u76 Z178 76)⟩,⟨(R Z913 u84 84),(R Z5067 u84 84),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R u106 Z1753 106),Z6099,(R u106 Z1753 106),(R u106 Z1753 106)⟩,⟨(R u62 (R u56 Z2783 56) 62),Z7241,(R u62 (R u56 Z2783 56) 62),(R u62 (R u56 Z2783 56) 62)⟩⟩,⟨⟨(R u71 Z363 71),(R Z4211 u102 102),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1114,(R Z5202 u90 90),Z1114,Z1114⟩,⟨(R u7 Z1990 7),Z6794,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R Z3121 u122 122),Z7437,(R Z3121 u122 122),(R Z3121 u122 122)⟩⟩,⟨⟨(R u76 Z592 76),Z4443,(R u76 Z592 76),(R u76 Z592 76)⟩,⟨(R (R Z1314 u28 28) u30 30),(R Z5390 u90 90),(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,⟨Z2316,Z6902,Z2316,Z2316⟩,⟨Z3454,(R Z7590 u28 28),Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3722,Z7827,(R u65 Z23 65)⟩,⟨(R Z784 u12 12),(R Z4939 u90 90),(R Z784 u12 12),(R Z784 u12 12)⟩,⟨(R (R Z1630 u30 30) u64 64),(R (R Z5717 u102 102) u107 107),(R (R Z1630 u30 30) u64 64),(R (R Z1630 u30 30) u64 64)⟩,⟨(R Z2612 u122 122),Z7084,(R Z2612 u122 122),(R Z2612 u122 122)⟩⟩,⟨⟨Z268,(R Z4058 u90 90),Z268,Z268⟩,⟨(R Z964 u84 84),(R Z5088 u84 84),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R Z1817 u107 107),Z6519,(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨(R u56 (R u40 Z2881 40) 56),Z7266,(R u56 (R u40 Z2881 40) 56),(R u56 (R u40 Z2881 40) 56)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4260 u90 90),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u7 Z1143 7),(R Z5249 u107 107),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u56 (R u40 Z2042 40) 56),Z6831,(R u56 (R u40 Z2042 40) 56),(R u56 (R u40 Z2042 40) 56)⟩,⟨Z3317,Z7467,Z3317,Z3317⟩⟩,⟨⟨Z631,(R (R Z4511 u63 63) u127 127),Z631,Z631⟩,⟨Z1379,Z5437,Z1379,Z1379⟩,⟨(R u62 Z2364 62),Z6926,(R u62 Z2364 62),(R u62 Z2364 62)⟩,⟨Z3510,(R Z7649 u28 28),Z3510,Z3510⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3760,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z811,(R Z4980 u102 102),Z811,Z811⟩,⟨Z1652,(R Z5800 u107 107),Z1652,Z1652⟩,⟨Z2652,Z7145,Z2652,Z2652⟩⟩,⟨⟨(R u7 Z314 7),(R (R Z4127 u84 84) u90 90),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R Z1049 u53 53),(R (R Z5118 u84 84) u107 107),(R Z1049 u53 53),(R Z1049 u53 53)⟩,⟨Z1852,Z6731,Z1852,Z1852⟩,⟨(R u121 Z2961 121),Z7307,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u106 Z484 106),(R Z4306 u90 90),(R u106 Z484 106),(R u106 Z484 106)⟩,⟨Z1183,Z5293,Z1183,Z1183⟩,⟨(R (R (R u106 Z2183 106) u110 110) u122 122),Z6852,(R (R (R u106 Z2183 106) u110 110) u122 122),(R (R (R u106 Z2183 106) u110 110) u122 122)⟩,⟨Z3359,Z7497,Z3359,Z3359⟩⟩,⟨⟨Z665,(R (R (R Z4619 u63 63) u107 107) u127 127),Z665,Z665⟩,⟨(R (R Z1442 u84 84) u90 90),(R (R Z5502 u63 63) u127 127),(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨Z2454,(R Z6961 u28 28),Z2454,Z2454⟩,⟨Z3550,Z7708,Z3550,Z3550⟩⟩⟩,⟨⟨⟨Z87,Z3833,Z87,Z87⟩,⟨Z873,(R (R Z5035 u63 63) u127 127),Z873,Z873⟩,⟨(R u65 Z1700 65),(R (R Z5856 u63 63) u127 127),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R (R Z2714 u84 84) u120 120),(R Z7192 u28 28),(R (R Z2714 u84 84) u120 120),(R (R Z2714 u84 84) u120 120)⟩⟩,⟨⟨(R u71 Z331 71),(R Z4166 u84 84),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1095,(R (R (R Z5171 u63 63) u84 84) u127 127),Z1095,Z1095⟩,⟨(R u117 Z1909 117),Z6757,(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u121 Z3059 121),Z7379,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u76 Z575 76),Z4347,(R u76 Z575 76),(R u76 Z575 76)⟩,⟨(R (R Z1234 u84 84) u120 120),(R Z5350 u90 90),(R (R Z1234 u84 84) u120 120),(R (R Z1234 u84 84) u120 120)⟩,⟨(R (R Z2264 u12 12) u42 42),Z6885,(R (R Z2264 u12 12) u42 42),(R (R Z2264 u12 12) u42 42)⟩,⟨Z3417,Z7536,Z3417,Z3417⟩⟩,⟨⟨(R Z702 u110 110),Z4674,(R Z702 u110 110),(R Z702 u110 110)⟩,⟨(R Z1498 u125 125),(R Z5587 u102 102),(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨(R (R Z2504 u104 104) u110 110),(R Z6997 u28 28),(R (R Z2504 u104 104) u110 110),(R (R Z2504 u104 104) u110 110)⟩,⟨Z3614,(R Z7744 u28 28),Z3614,Z3614⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3663,Z7779,(R u1 Z11 1)⟩,⟨(R u71 Z746 71),(R Z4916 u84 84),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1590,(R Z5673 u107 107),Z1590,Z1590⟩,⟨Z2585,(R Z7058 u28 28),Z2585,Z2585⟩⟩,⟨⟨Z194,Z3881,Z194,Z194⟩,⟨Z917,(R (R Z5073 u84 84) u90 90),Z917,Z917⟩,⟨Z1773,Z6323,Z1773,Z1773⟩,⟨(R u62 Z2790 62),(R Z7246 u52 52),(R u62 Z2790 62),(R u62 Z2790 62)⟩⟩,⟨⟨(R Z386 u104 104),Z4224,(R Z386 u104 104),(R Z386 u104 104)⟩,⟨Z1123,Z5216,Z1123,Z1123⟩,⟨(R u7 Z1996 7),Z6799,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u62 Z3181 62),(R Z7446 u28 28),(R u62 Z3181 62),(R u62 Z3181 62)⟩⟩,⟨⟨(R u76 Z596 76),(R Z4469 u102 102),(R u76 Z596 76),(R u76 Z596 76)⟩,⟨(R Z1364 u28 28),(R Z5401 u90 90),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2332,(R Z6907 u28 28),Z2332,Z2332⟩,⟨Z3470,(R (R Z7595 u28 28) u52 52),Z3470,Z3470⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3730,Z7831,(R u65 Z27 65)⟩,⟨(R u76 Z790 76),(R Z4950 u90 90),(R u76 Z790 76),(R u76 Z790 76)⟩,⟨Z1635,(R Z5726 u102 102),Z1635,Z1635⟩,⟨(R Z2634 u52 52),(R Z7097 u28 28),(R Z2634 u52 52),(R Z2634 u52 52)⟩⟩,⟨⟨Z287,Z4068,Z287,Z287⟩,⟨Z969,(R Z5095 u84 84),Z969,Z969⟩,⟨Z1822,(R Z6555 u28 28),Z1822,Z1822⟩,⟨(R u57 Z2938 57),Z7277,(R u57 Z2938 57),(R u57 Z2938 57)⟩⟩,⟨⟨Z436,(R (R Z4271 u90 90) u102 102),Z436,Z436⟩,⟨(R u7 Z1149 7),(R (R Z5259 u102 102) u107 107),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2083,Z6836,Z2083,Z2083⟩,⟨Z3323,Z7473,Z3323,Z3323⟩⟩,⟨⟨Z644,(R Z4528 u102 102),Z644,Z644⟩,⟨Z1386,(R (R Z5453 u63 63) u127 127),Z1386,Z1386⟩,⟨Z2408,(R Z6936 u28 28),Z2408,Z2408⟩,⟨Z3519,(R Z7689 u28 28),Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3776,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u65 Z840 65),Z4994,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1656,(R (R (R Z5816 u63 63) u107 107) u127 127),Z1656,Z1656⟩,⟨Z2658,Z7155,Z2658,Z2658⟩⟩,⟨⟨(R u71 Z318 71),(R Z4132 u84 84),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u117 Z1056 117),(R (R (R Z5126 u63 63) u84 84) u127 127),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z1859,Z6735,Z1859,Z1859⟩,⟨(R u62 (R u57 Z2966 57) 62),Z7317,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨(R Z514 u12 12),(R (R (R Z4312 u63 63) u90 90) u127 127),(R Z514 u12 12),(R Z514 u12 12)⟩,⟨Z1193,(R (R Z5302 u63 63) u127 127),Z1193,Z1193⟩,⟨(R (R (R u106 Z2188 106) u110 110) u122 122),Z6859,(R (R (R u106 Z2188 106) u110 110) u122 122),(R (R (R u106 Z2188 106) u110 110) u122 122)⟩,⟨Z3376,Z7513,Z3376,Z3376⟩⟩,⟨⟨(R Z675 u30 30),Z4627,(R Z675 u30 30),(R Z675 u30 30)⟩,⟨(R Z1470 u30 30),(R (R Z5531 u63 63) u127 127),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R u40 Z2463 40),Z6975,(R u40 Z2463 40),(R u40 Z2463 40)⟩,⟨Z3568,Z7717,Z3568,Z3568⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3858,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z878,Z5042,Z878,Z878⟩,⟨Z1706,Z5987,Z1706,Z1706⟩,⟨(R u117 Z2746 117),Z7202,(R u117 Z2746 117),(R u117 Z2746 117)⟩⟩,⟨⟨(R u7 Z335 7),(R Z4182 u84 84),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R Z1100 u30 30),(R Z5178 u84 84),(R Z1100 u30 30),(R Z1100 u30 30)⟩,⟨(R u40 Z1925 40),Z6767,(R u40 Z1925 40),(R u40 Z1925 40)⟩,⟨(R (R (R Z3093 u28 28) u52 52) u64 64),(R Z7401 u28 28),(R (R (R Z3093 u28 28) u52 52) u64 64),(R (R (R Z3093 u28 28) u52 52) u64 64)⟩⟩,⟨⟨(R u76 Z579 76),(R Z4388 u107 107),(R u76 Z579 76),(R u76 Z579 76)⟩,⟨(R u57 Z1245 57),(R Z5356 u90 90),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R u106 Z2280 106),Z6889,(R u106 Z2280 106),(R u106 Z2280 106)⟩,⟨Z3425,Z7561,Z3425,Z3425⟩⟩,⟨⟨(R u7 Z707 7),(R (R Z4690 u63 63) u127 127),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u126 Z1536 126),(R Z5601 u102 102),(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨(R u57 Z2515 57),Z7012,(R u57 Z2515 57),(R u57 Z2515 57)⟩,⟨Z3618,(R Z7750 u28 28),Z3618,Z3618⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3677,(R Z7796 u52 52),(R u1 Z15 1)⟩,⟨Z758,(R Z4926 u102 102),Z758,Z758⟩,⟨(R Z1602 u127 127),Z5680,(R Z1602 u127 127),(R Z1602 u127 127)⟩,⟨Z2598,Z7070,Z2598,Z2598⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z3919,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z935,(R (R (R Z5077 u84 84) u90 90) u102 102),Z935,Z935⟩,⟨Z1791,(R Z6363 u28 28),Z1791,Z1791⟩,⟨(R u126 Z2816 126),(R Z7253 u28 28),(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R u1 Z395 1),Z4231,(R u1 Z395 1),(R u1 Z395 1)⟩,⟨Z1127,(R (R Z5234 u63 63) u127 127),Z1127,Z1127⟩,⟨(R u71 Z2019 71),(R Z6808 u28 28),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u126 Z3201 126),(R (R Z7451 u28 28) u52 52),(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨Z609,Z4486,Z609,Z609⟩,⟨Z1370,(R (R (R Z5407 u63 63) u90 90) u127 127),Z1370,Z1370⟩,⟨(R (R Z2342 u110 110) u125 125),Z6916,(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩,⟨Z3489,Z7614,Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3737,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u76 Z797 76),Z4959,(R u76 Z797 76),(R u76 Z797 76)⟩,⟨Z1640,(R Z5736 u102 102),Z1640,Z1640⟩,⟨Z2643,Z7121,Z2643,Z2643⟩⟩,⟨⟨(R Z296 u102 102),Z4098,(R Z296 u102 102),(R Z296 u102 102)⟩,⟨Z982,(R Z5102 u84 84),Z982,Z982⟩,⟨(R u40 Z1829 40),Z6715,(R u40 Z1829 40),(R u40 Z1829 40)⟩,⟨(R u57 Z2944 57),Z7289,(R u57 Z2944 57),(R u57 Z2944 57)⟩⟩,⟨⟨(R (R Z462 u12 12) u42 42),(R Z4283 u90 90),(R (R Z462 u12 12) u42 42),(R (R Z462 u12 12) u42 42)⟩,⟨(R u71 Z1165 71),(R Z5266 u102 102),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u121 (R u106 Z2117 106) 121),(R Z6840 u28 28),(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,⟨Z3333,Z7485,Z3333,Z3333⟩⟩,⟨⟨Z650,(R Z4546 u102 102),Z650,Z650⟩,⟨Z1390,(R Z5475 u107 107),Z1390,Z1390⟩,⟨Z2429,Z6943,Z2429,Z2429⟩,⟨Z3528,(R Z7694 u28 28),Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3789,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u65 Z849 65),(R Z5005 u102 102),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u1 Z1663 1),(R (R Z5827 u63 63) u127 127),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2662,(R Z7168 u52 52),Z2662,Z2662⟩⟩,⟨⟨(R u71 Z322 71),(R (R Z4146 u84 84) u102 102),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u117 Z1067 117),(R (R Z5141 u84 84) u102 102),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R Z1867 u104 104),Z6741,(R Z1867 u104 104),(R Z1867 u104 104)⟩,⟨(R u57 Z3020 57),Z7332,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z519,Z4322,Z519,Z519⟩,⟨Z1203,(R Z5321 u90 90),Z1203,Z1203⟩,⟨Z2207,Z6865,Z2207,Z2207⟩,⟨Z3384,Z7518,Z3384,Z3384⟩⟩,⟨⟨Z679,(R (R Z4647 u63 63) u127 127),Z679,Z679⟩,⟨Z1481,(R (R (R Z5541 u63 63) u102 102) u127 127),Z1481,Z1481⟩,⟨(R Z2477 u64 64),Z6984,(R Z2477 u64 64),(R Z2477 u64 64)⟩,⟨Z3589,(R Z7734 u28 28),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3862,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z882,(R (R Z5057 u84 84) u90 90),Z882,Z882⟩,⟨Z1724,Z6031,Z1724,Z1724⟩,⟨(R u117 Z2758 117),(R Z7217 u28 28),(R u117 Z2758 117),(R u117 Z2758 117)⟩⟩,⟨⟨(R u7 Z339 7),(R Z4191 u90 90),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1104,(R (R (R Z5192 u63 63) u84 84) u127 127),Z1104,Z1104⟩,⟨(R u40 Z1937 40),Z6775,(R u40 Z1937 40),(R u40 Z1937 40)⟩,⟨Z3104,Z7408,Z3104,Z3104⟩⟩,⟨⟨(R u76 Z583 76),Z4415,(R u76 Z583 76),(R u76 Z583 76)⟩,⟨(R u121 Z1277 121),(R (R Z5367 u90 90) u102 102),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u106 (R u76 Z2284 76) 106),Z6893,(R u106 (R u76 Z2284 76) 106),(R u106 (R u76 Z2284 76) 106)⟩,⟨Z3441,Z7579,Z3441,Z3441⟩⟩,⟨⟨(R u7 Z716 7),(R (R Z4730 u63 63) u127 127),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R Z1547 u90 90),(R (R Z5631 u63 63) u127 127),(R Z1547 u90 90),(R Z1547 u90 90)⟩,⟨(R u121 (R u117 Z2538 117) 121),Z7021,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3633,(R Z7756 u28 28),Z3633,Z3633⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3691,Z7802,(R u65 Z19 65)⟩,⟨(R Z780 u12 12),Z4932,(R Z780 u12 12),(R Z780 u12 12)⟩,⟨Z1606,(R (R Z5692 u63 63) u127 127),Z1606,Z1606⟩,⟨(R Z2607 u122 122),Z7075,(R Z2607 u122 122),(R Z2607 u122 122)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R (R Z3971 u63 63) u127 127),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z942,(R (R Z5082 u84 84) u90 90),Z942,Z942⟩,⟨(R Z1813 u107 107),Z6471,(R Z1813 u107 107),(R Z1813 u107 107)⟩,⟨(R (R Z2851 u53 53) u63 63),Z7258,(R (R Z2851 u53 53) u63 63),(R (R Z2851 u53 53) u63 63)⟩⟩,⟨⟨(R u65 Z418 65),(R (R Z4250 u63 63) u127 127),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u7 Z1135 7),Z5241,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R Z2024 u104 104),Z6818,(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R u126 Z3302 126),Z7458,(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨Z623,Z4506,Z623,Z623⟩,⟨Z1375,Z5425,Z1375,Z1375⟩,⟨(R u62 Z2351 62),Z6921,(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨Z3501,Z7636,Z3501,Z3501⟩⟩⟩,⟨⟨⟨Z35,Z3753,Z35,Z35⟩,⟨(R u76 Z801 76),Z4971,(R u76 Z801 76),(R u76 Z801 76)⟩,⟨Z1646,(R (R (R Z5746 u63 63) u102 102) u127 127),Z1646,Z1646⟩,⟨Z2647,(R Z7133 u28 28),Z2647,Z2647⟩⟩,⟨⟨(R u7 Z305 7),(R (R Z4119 u63 63) u127 127),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1023,(R Z5110 u84 84),Z1023,Z1023⟩,⟨(R Z1842 u52 52),Z6720,(R Z1842 u52 52),(R Z1842 u52 52)⟩,⟨(R u57 Z2948 57),(R Z7297 u28 28),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u106 Z473 106),(R Z4291 u90 90),(R u106 Z473 106),(R u106 Z473 106)⟩,⟨(R u71 Z1172 71),(R (R (R Z5284 u63 63) u107 107) u127 127),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u106 Z2164 106),(R Z6845 u28 28),(R u106 Z2164 106),(R u106 Z2164 106)⟩,⟨Z3352,(R Z7491 u28 28),Z3352,Z3352⟩⟩,⟨⟨Z654,(R Z4594 u107 107),Z654,Z654⟩,⟨(R u76 Z1426 76),Z5489,(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨(R (R Z2450 u107 107) u127 127),Z6950,(R (R Z2450 u107 107) u127 127),(R (R Z2450 u107 107) u127 127)⟩,⟨Z3534,Z7701,Z3534,Z3534⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3828,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u65 Z856 65),(R Z5027 u107 107),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u65 Z1692 65),Z5841,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2694,Z7179,Z2694,Z2694⟩⟩,⟨⟨(R u71 Z327 71),(R Z4162 u84 84),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1079,(R (R Z5158 u84 84) u107 107),Z1079,Z1079⟩,⟨Z1871,Z6750,Z1871,Z1871⟩,⟨(R u57 Z3033 57),(R Z7358 u28 28),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z531,Z4340,Z531,Z531⟩,⟨(R (R Z1230 u84 84) u120 120),(R (R (R Z5339 u63 63) u90 90) u127 127),(R (R Z1230 u84 84) u120 120),(R (R Z1230 u84 84) u120 120)⟩,⟨Z2247,(R Z6879 u52 52),Z2247,Z2247⟩,⟨Z3390,(R Z7524 u28 28),Z3390,Z3390⟩⟩,⟨⟨Z689,Z4666,Z689,Z689⟩,⟨Z1490,(R (R Z5571 u63 63) u127 127),Z1490,Z1490⟩,⟨Z2499,(R Z6992 u28 28),Z2499,Z2499⟩,⟨Z3606,(R (R Z7739 u28 28) u52 52),Z3606,Z3606⟩⟩⟩,⟨⟨⟨(R Z162 u12 12),Z3868,(R Z162 u12 12),(R Z162 u12 12)⟩,⟨Z897,(R Z5061 u84 84),Z897,Z897⟩,⟨(R Z1738 u42 42),Z6067,(R Z1738 u42 42),(R Z1738 u42 42)⟩,⟨(R (R u117 Z2769 117) u125 125),Z7227,(R (R u117 Z2769 117) u125 125),(R (R u117 Z2769 117) u125 125)⟩⟩,⟨⟨(R u40 (R u7 Z343 7) 40),Z4196,(R u40 (R u7 Z343 7) 40),(R u40 (R u7 Z343 7) 40)⟩,⟨Z1108,(R (R Z5197 u90 90) u102 102),Z1108,Z1108⟩,⟨(R u40 (R u7 Z1981 7) 40),(R Z6783 u28 28),(R u40 (R u7 Z1981 7) 40),(R u40 (R u7 Z1981 7) 40)⟩,⟨Z3116,Z7427,Z3116,Z3116⟩⟩,⟨⟨(R u76 Z588 76),Z4423,(R u76 Z588 76),(R u76 Z588 76)⟩,⟨Z1296,(R (R Z5383 u90 90) u107 107),Z1296,Z1296⟩,⟨(R u76 Z2288 76),Z6898,(R u76 Z2288 76),(R u76 Z2288 76)⟩,⟨Z3447,(R Z7586 u52 52),Z3447,Z3447⟩⟩,⟨⟨(R u7 Z723 7),(R (R Z4905 u84 84) u90 90),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1559,Z5641,Z1559,Z1559⟩,⟨(R u121 Z2547 121),(R Z7036 u52 52),(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3642,(R (R Z7764 u28 28) u52 52),Z3642,Z3642⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3651,Z7769,(R u1 Z6 1)⟩,⟨(R u71 Z740 71),(R Z4913 u84 84),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1581,(R Z5656 u102 102),Z1581,Z1581⟩,⟨(R Z2581 u52 52),Z7050,(R Z2581 u52 52),(R Z2581 u52 52)⟩⟩,⟨⟨(R u76 Z182 76),Z3877,(R u76 Z182 76),(R u76 Z182 76)⟩,⟨(R (R Z914 u84 84) u90 90),(R Z5068 u84 84),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨(R u106 Z1758 106),Z6175,(R u106 Z1758 106),(R u106 Z1758 106)⟩,⟨(R u62 (R u56 Z2786 56) 62),Z7242,(R u62 (R u56 Z2786 56) 62),(R u62 (R u56 Z2786 56) 62)⟩⟩,⟨⟨(R u71 Z365 71),(R Z4212 u102 102),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1115,(R Z5203 u90 90),Z1115,Z1115⟩,⟨(R u7 Z1992 7),Z6795,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R Z3123 u122 122),Z7440,(R Z3123 u122 122),(R Z3123 u122 122)⟩⟩,⟨⟨(R u76 Z593 76),Z4450,(R u76 Z593 76),(R u76 Z593 76)⟩,⟨Z1341,(R Z5395 u90 90),Z1341,Z1341⟩,⟨Z2318,Z6903,Z2318,Z2318⟩,⟨Z3456,(R Z7591 u28 28),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3725,(R Z7828 u52 52),(R u65 Z24 65)⟩,⟨(R u76 Z785 76),(R (R Z4941 u90 90) u102 102),(R u76 Z785 76),(R u76 Z785 76)⟩,⟨(R (R Z1631 u28 28) u64 64),(R (R Z5719 u102 102) u107 107),(R (R Z1631 u28 28) u64 64),(R (R Z1631 u28 28) u64 64)⟩,⟨Z2613,Z7088,Z2613,Z2613⟩⟩,⟨⟨Z269,(R Z4060 u90 90),Z269,Z269⟩,⟨(R Z966 u84 84),(R Z5089 u84 84),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1818,Z6521,Z1818,Z1818⟩,⟨(R u56 (R u40 Z2888 40) 56),Z7271,(R u56 (R u40 Z2888 40) 56),(R u56 (R u40 Z2888 40) 56)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4262 u90 90),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u7 Z1145 7),Z5251,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u56 (R u40 Z2044 40) 56),Z6832,(R u56 (R u40 Z2044 40) 56),(R u56 (R u40 Z2044 40) 56)⟩,⟨Z3318,Z7470,Z3318,Z3318⟩⟩,⟨⟨Z632,(R (R Z4512 u63 63) u127 127),Z632,Z632⟩,⟨Z1381,(R (R Z5442 u63 63) u127 127),Z1381,Z1381⟩,⟨(R u62 Z2368 62),Z6928,(R u62 Z2368 62),(R u62 Z2368 62)⟩,⟨Z3512,(R (R Z7650 u28 28) u52 52),Z3512,Z3512⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3762,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u1 Z814 1),Z4983,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1653,(R (R (R Z5801 u63 63) u107 107) u127 127),Z1653,Z1653⟩,⟨Z2655,Z7148,Z2655,Z2655⟩⟩,⟨⟨(R u7 Z315 7),(R (R Z4128 u84 84) u90 90),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1050,(R Z5120 u84 84),Z1050,Z1050⟩,⟨Z1853,Z6732,Z1853,Z1853⟩,⟨(R u121 Z2962 121),Z7308,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z493,(R Z4307 u90 90),Z493,Z493⟩,⟨Z1187,(R (R Z5297 u63 63) u127 127),Z1187,Z1187⟩,⟨(R (R (R u106 Z2185 106) u110 110) u122 122),Z6853,(R (R (R u106 Z2185 106) u110 110) u122 122),(R (R (R u106 Z2185 106) u110 110) u122 122)⟩,⟨Z3372,(R Z7499 u52 52),Z3372,Z3372⟩⟩,⟨⟨Z667,(R (R (R Z4620 u63 63) u107 107) u127 127),Z667,Z667⟩,⟨Z1447,(R (R Z5508 u63 63) u127 127),Z1447,Z1447⟩,⟨(R u40 Z2456 40),Z6964,(R u40 Z2456 40),(R u40 Z2456 40)⟩,⟨Z3563,Z7714,Z3563,Z3563⟩⟩⟩,⟨⟨⟨Z88,Z3837,Z88,Z88⟩,⟨Z875,Z5036,Z875,Z875⟩,⟨(R u65 Z1701 65),(R (R Z5862 u63 63) u127 127),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R (R Z2715 u84 84) u120 120),Z7193,(R (R Z2715 u84 84) u120 120),(R (R Z2715 u84 84) u120 120)⟩⟩,⟨⟨(R u71 Z332 71),(R Z4168 u84 84),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R Z1097 u30 30),(R Z5172 u84 84),(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨(R u117 Z1911 117),Z6760,(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨(R (R Z3069 u107 107) u127 127),Z7392,(R (R Z3069 u107 107) u127 127),(R (R Z3069 u107 107) u127 127)⟩⟩,⟨⟨(R u76 Z576 76),Z4348,(R u76 Z576 76),(R u76 Z576 76)⟩,⟨Z1235,(R (R (R Z5351 u63 63) u90 90) u127 127),Z1235,Z1235⟩,⟨(R (R Z2266 u12 12) u42 42),Z6886,(R (R Z2266 u12 12) u42 42),(R (R Z2266 u12 12) u42 42)⟩,⟨Z3420,Z7548,Z3420,Z3420⟩⟩,⟨⟨(R Z703 u110 110),Z4685,(R Z703 u110 110),(R Z703 u110 110)⟩,⟨(R Z1499 u125 125),Z5590,(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨(R (R Z2506 u104 104) u110 110),(R (R Z6999 u28 28) u52 52),(R (R Z2506 u104 104) u110 110),(R (R Z2506 u104 104) u110 110)⟩,⟨Z3615,(R (R Z7746 u28 28) u52 52),Z3615,Z3615⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3665,(R Z7780 u52 52),(R u1 Z12 1)⟩,⟨(R u71 Z748 71),(R (R (R Z4920 u63 63) u84 84) u127 127),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1591,(R Z5674 u107 107),Z1591,Z1591⟩,⟨(R Z2586 u52 52),Z7059,(R Z2586 u52 52),(R Z2586 u52 52)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z3899,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z919,(R (R Z5074 u84 84) u90 90),Z919,Z919⟩,⟨Z1787,Z6335,Z1787,Z1787⟩,⟨(R u62 Z2792 62),Z7247,(R u62 Z2792 62),(R u62 Z2792 62)⟩⟩,⟨⟨Z387,Z4227,Z387,Z387⟩,⟨Z1124,Z5217,Z1124,Z1124⟩,⟨(R u7 Z1997 7),Z6802,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u62 Z3182 62),(R Z7447 u28 28),(R u62 Z3182 62),(R u62 Z3182 62)⟩⟩,⟨⟨(R u76 Z597 76),(R Z4472 u102 102),(R u76 Z597 76),(R u76 Z597 76)⟩,⟨(R Z1365 u28 28),(R (R (R Z5402 u63 63) u90 90) u127 127),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2334,Z6909,Z2334,Z2334⟩,⟨Z3471,(R Z7596 u28 28),Z3471,Z3471⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3732,Z7837,(R u65 Z28 65)⟩,⟨(R u76 Z791 76),(R (R (R Z4951 u63 63) u90 90) u127 127),(R u76 Z791 76),(R u76 Z791 76)⟩,⟨Z1637,(R Z5730 u102 102),Z1637,Z1637⟩,⟨(R Z2635 u52 52),Z7100,(R Z2635 u52 52),(R Z2635 u52 52)⟩⟩,⟨⟨Z290,(R Z4079 u102 102),Z290,Z290⟩,⟨Z971,(R Z5096 u84 84),Z971,Z971⟩,⟨(R u40 Z1823 40),(R Z6559 u28 28),(R u40 Z1823 40),(R u40 Z1823 40)⟩,⟨(R u57 Z2939 57),Z7282,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨Z440,(R (R Z4272 u90 90) u102 102),Z440,Z440⟩,⟨(R u71 Z1158 71),(R Z5260 u102 102),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u57 Z2095 57),(R Z6837 u52 52),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3324,Z7475,Z3324,Z3324⟩⟩,⟨⟨Z646,(R Z4530 u102 102),Z646,Z646⟩,⟨Z1387,(R Z5456 u102 102),Z1387,Z1387⟩,⟨Z2423,Z6937,Z2423,Z2423⟩,⟨Z3521,(R Z7690 u28 28),Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3778,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u65 Z843 65),Z4995,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1657,Z5817,Z1657,Z1657⟩,⟨Z2659,(R Z7156 u52 52),Z2659,Z2659⟩⟩,⟨⟨(R u71 Z319 71),(R Z4134 u84 84),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u117 Z1058 117),(R (R (R Z5137 u63 63) u84 84) u127 127),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z1860,Z6737,Z1860,Z1860⟩,⟨(R u62 (R u57 Z2970 57) 62),Z7320,(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨(R Z515 u12 12),Z4315,(R Z515 u12 12),(R Z515 u12 12)⟩,⟨(R u56 Z1195 56),(R (R Z5312 u63 63) u127 127),(R u56 Z1195 56),(R u56 Z1195 56)⟩,⟨Z2194,Z6860,Z2194,Z2194⟩,⟨Z3378,Z7514,Z3378,Z3378⟩⟩,⟨⟨(R Z676 u30 30),Z4628,(R Z676 u30 30),(R Z676 u30 30)⟩,⟨(R Z1472 u30 30),(R Z5534 u102 102),(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨(R u40 Z2465 40),(R Z6980 u52 52),(R u40 Z2465 40),(R u40 Z2465 40)⟩,⟨Z3570,Z7727,Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3859,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z879,Z5045,Z879,Z879⟩,⟨Z1712,(R Z5991 u28 28),Z1712,Z1712⟩,⟨(R u117 Z2748 117),Z7203,(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R u7 Z336 7),(R Z4183 u84 84),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R Z1101 u30 30),(R Z5181 u84 84),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨(R u40 Z1928 40),Z6768,(R u40 Z1928 40),(R u40 Z1928 40)⟩,⟨(R (R Z3094 u28 28) u64 64),Z7403,(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩⟩,⟨⟨(R u76 Z580 76),Z4392,(R u76 Z580 76),(R u76 Z580 76)⟩,⟨(R u57 Z1248 57),(R (R (R Z5362 u63 63) u90 90) u127 127),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u106 (R u76 Z2281 76) 106),Z6890,(R u106 (R u76 Z2281 76) 106),(R u106 (R u76 Z2281 76) 106)⟩,⟨Z3427,(R Z7562 u52 52),Z3427,Z3427⟩⟩,⟨⟨(R u7 Z710 7),(R (R Z4691 u63 63) u127 127),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u126 Z1541 126),(R (R (R Z5607 u63 63) u102 102) u127 127),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R u57 Z2516 57),Z7015,(R u57 Z2516 57),(R u57 Z2516 57)⟩,⟨Z3619,(R Z7751 u28 28),Z3619,Z3619⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3679,Z7799,(R u1 Z16 1)⟩,⟨Z774,Z4929,Z774,Z774⟩,⟨(R Z1603 u127 127),(R (R Z5686 u63 63) u127 127),(R Z1603 u127 127),(R Z1603 u127 127)⟩,⟨Z2599,(R Z7072 u28 28),Z2599,Z2599⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z3923,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z938,(R (R (R Z5079 u84 84) u90 90) u107 107),Z938,Z938⟩,⟨Z1792,Z6407,Z1792,Z1792⟩,⟨Z2825,(R Z7254 u28 28),Z2825,Z2825⟩⟩,⟨⟨(R u1 Z396 1),Z4232,(R u1 Z396 1),(R u1 Z396 1)⟩,⟨Z1128,(R Z5236 u102 102),Z1128,Z1128⟩,⟨(R u71 Z2021 71),Z6811,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u126 Z3203 126),Z7453,(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨Z615,Z4490,Z615,Z615⟩,⟨Z1372,(R (R (R Z5411 u63 63) u90 90) u127 127),Z1372,Z1372⟩,⟨(R (R Z2344 u110 110) u125 125),Z6918,(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩,⟨Z3495,Z7615,Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3739,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z798,Z4960,Z798,Z798⟩,⟨Z1642,(R (R (R Z5737 u63 63) u102 102) u127 127),Z1642,Z1642⟩,⟨Z2644,(R Z7126 u52 52),Z2644,Z2644⟩⟩,⟨⟨(R Z297 u102 102),Z4102,(R Z297 u102 102),(R Z297 u102 102)⟩,⟨(R (R Z992 u28 28) u52 52),(R (R Z5104 u84 84) u102 102),(R (R Z992 u28 28) u52 52),(R (R Z992 u28 28) u52 52)⟩,⟨(R u40 Z1831 40),Z6716,(R u40 Z1831 40),(R u40 Z1831 40)⟩,⟨(R u57 Z2945 57),Z7293,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R (R Z464 u12 12) u42 42),(R Z4284 u90 90),(R (R Z464 u12 12) u42 42),(R (R Z464 u12 12) u42 42)⟩,⟨(R u71 Z1167 71),(R (R (R Z5267 u63 63) u102 102) u127 127),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u121 (R u106 Z2119 106) 121),(R Z6841 u28 28),(R u121 (R u106 Z2119 106) 121),(R u121 (R u106 Z2119 106) 121)⟩,⟨Z3335,(R Z7486 u52 52),Z3335,Z3335⟩⟩,⟨⟨Z651,(R Z4547 u102 102),Z651,Z651⟩,⟨Z1391,(R (R (R Z5480 u63 63) u107 107) u127 127),Z1391,Z1391⟩,⟨Z2431,Z6945,Z2431,Z2431⟩,⟨Z3530,(R (R Z7695 u28 28) u52 52),Z3530,Z3530⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3823,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u65 Z851 65),(R Z5006 u102 102),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u1 Z1666 1),(R (R Z5831 u63 63) u127 127),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2663,Z7173,Z2663,Z2663⟩⟩,⟨⟨(R u71 Z324 71),(R (R Z4148 u84 84) u102 102),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1070,(R (R Z5142 u84 84) u102 102),Z1070,Z1070⟩,⟨Z1868,Z6744,Z1868,Z1868⟩,⟨(R u57 Z3021 57),Z7334,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u76 Z520 76),(R Z4326 u102 102),(R u76 Z520 76),(R u76 Z520 76)⟩,⟨Z1210,(R Z5322 u90 90),Z1210,Z1210⟩,⟨Z2210,Z6866,Z2210,Z2210⟩,⟨Z3385,Z7519,Z3385,Z3385⟩⟩,⟨⟨Z680,(R (R Z4648 u63 63) u127 127),Z680,Z680⟩,⟨Z1484,(R (R (R Z5558 u63 63) u107 107) u127 127),Z1484,Z1484⟩,⟨Z2486,Z6985,Z2486,Z2486⟩,⟨Z3591,(R Z7735 u28 28),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3863,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z884,(R Z5058 u84 84),Z884,Z884⟩,⟨(R Z1734 u42 42),Z6035,(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨(R u117 Z2761 117),Z7220,(R u117 Z2761 117),(R u117 Z2761 117)⟩⟩,⟨⟨(R u7 Z340 7),(R Z4192 u90 90),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1105,(R Z5193 u90 90),Z1105,Z1105⟩,⟨(R u40 Z1940 40),Z6779,(R u40 Z1940 40),(R u40 Z1940 40)⟩,⟨Z3106,Z7412,Z3106,Z3106⟩⟩,⟨⟨(R u76 Z584 76),(R (R Z4418 u63 63) u127 127),(R u76 Z584 76),(R u76 Z584 76)⟩,⟨(R u121 Z1279 121),(R (R Z5368 u90 90) u102 102),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2285,Z6894,Z2285,Z2285⟩,⟨Z3443,Z7580,Z3443,Z3443⟩⟩,⟨⟨(R u7 Z719 7),(R (R Z4731 u63 63) u127 127),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1553,Z5632,Z1553,Z1553⟩,⟨(R u121 Z2541 121),(R Z7025 u52 52),(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3635,(R (R Z7757 u28 28) u52 52),Z3635,Z3635⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3692,Z7812,(R u65 Z20 65)⟩,⟨(R Z781 u12 12),(R (R Z4936 u63 63) u127 127),(R Z781 u12 12),(R Z781 u12 12)⟩,⟨Z1614,(R (R Z5697 u63 63) u127 127),Z1614,Z1614⟩,⟨(R Z2608 u122 122),Z7078,(R Z2608 u122 122),(R Z2608 u122 122)⟩⟩,⟨⟨Z247,(R Z4050 u84 84),Z247,Z247⟩,⟨Z943,(R (R Z5083 u84 84) u90 90),Z943,Z943⟩,⟨Z1814,(R Z6495 u28 28),Z1814,Z1814⟩,⟨(R u117 Z2863 117),Z7261,(R u117 Z2863 117),(R u117 Z2863 117)⟩⟩,⟨⟨(R u65 Z421 65),(R (R Z4251 u63 63) u127 127),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u7 Z1137 7),Z5245,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u40 Z2035 40),Z6822,(R u40 Z2035 40),(R u40 Z2035 40)⟩,⟨(R u126 Z3303 126),Z7461,(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨Z625,Z4507,Z625,Z625⟩,⟨Z1376,(R (R Z5430 u63 63) u127 127),Z1376,Z1376⟩,⟨(R u62 Z2356 62),(R Z6922 u28 28),(R u62 Z2356 62),(R u62 Z2356 62)⟩,⟨Z3503,(R Z7641 u52 52),Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3754,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u76 Z802 76),Z4972,(R u76 Z802 76),(R u76 Z802 76)⟩,⟨Z1649,(R (R (R Z5752 u63 63) u102 102) u127 127),Z1649,Z1649⟩,⟨Z2648,(R (R Z7135 u28 28) u52 52),Z2648,Z2648⟩⟩,⟨⟨(R u7 Z306 7),(R Z4122 u84 84),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1044,(R Z5113 u84 84),Z1044,Z1044⟩,⟨Z1846,(R Z6721 u28 28),Z1846,Z1846⟩,⟨(R u121 Z2955 121),Z7298,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u76 Z477 76),(R Z4292 u90 90),(R u76 Z477 76),(R u76 Z477 76)⟩,⟨(R u71 Z1174 71),Z5285,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u106 Z2166 106),(R (R Z6846 u28 28) u52 52),(R u106 Z2166 106),(R u106 Z2166 106)⟩,⟨Z3353,Z7492,Z3353,Z3353⟩⟩,⟨⟨Z657,(R Z4598 u107 107),Z657,Z657⟩,⟨Z1427,(R (R Z5493 u63 63) u127 127),Z1427,Z1427⟩,⟨(R Z2451 u127 127),Z6953,(R Z2451 u127 127),(R Z2451 u127 127)⟩,⟨Z3545,Z7702,Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3829,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z859,(R (R (R Z5028 u63 63) u107 107) u127 127),Z859,Z859⟩,⟨(R u65 Z1694 65),(R (R Z5842 u63 63) u127 127),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2695,Z7185,Z2695,Z2695⟩⟩,⟨⟨(R u71 Z328 71),(R Z4163 u84 84),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1082,(R (R Z5159 u84 84) u107 107),Z1082,Z1082⟩,⟨Z1893,Z6751,Z1893,Z1893⟩,⟨(R u57 Z3034 57),(R Z7359 u28 28),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R Z545 u107 107),Z4342,(R Z545 u107 107),(R Z545 u107 107)⟩,⟨(R (R Z1231 u84 84) u120 120),(R (R Z5341 u90 90) u102 102),(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,⟨Z2248,Z6880,Z2248,Z2248⟩,⟨Z3412,(R Z7527 u28 28),Z3412,Z3412⟩⟩,⟨⟨Z692,Z4667,Z692,Z692⟩,⟨(R Z1495 u125 125),(R (R Z5576 u63 63) u127 127),(R Z1495 u125 125),(R Z1495 u125 125)⟩,⟨(R (R Z2501 u104 104) u110 110),(R Z6993 u28 28),(R (R Z2501 u104 104) u110 110),(R (R Z2501 u104 104) u110 110)⟩,⟨Z3609,(R Z7740 u28 28),Z3609,Z3609⟩⟩⟩,⟨⟨⟨(R Z163 u12 12),Z3873,(R Z163 u12 12),(R Z163 u12 12)⟩,⟨Z909,(R (R Z5062 u84 84) u102 102),Z909,Z909⟩,⟨(R u106 Z1740 106),Z6075,(R u106 Z1740 106),(R u106 Z1740 106)⟩,⟨(R (R u117 Z2770 117) u125 125),(R Z7238 u28 28),(R (R u117 Z2770 117) u125 125),(R (R u117 Z2770 117) u125 125)⟩⟩,⟨⟨(R u40 (R u7 Z344 7) 40),Z4199,(R u40 (R u7 Z344 7) 40),(R u40 (R u7 Z344 7) 40)⟩,⟨Z1109,(R (R Z5199 u90 90) u107 107),Z1109,Z1109⟩,⟨(R u40 (R u7 Z1984 7) 40),Z6786,(R u40 (R u7 Z1984 7) 40),(R u40 (R u7 Z1984 7) 40)⟩,⟨Z3117,(R Z7434 u28 28),Z3117,Z3117⟩⟩,⟨⟨(R u76 Z589 76),(R Z4425 u102 102),(R u76 Z589 76),(R u76 Z589 76)⟩,⟨(R (R Z1310 u28 28) u30 30),(R (R Z5384 u90 90) u107 107),(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨Z2295,(R Z6899 u52 52),Z2295,Z2295⟩,⟨Z3449,Z7587,Z3449,Z3449⟩⟩,⟨⟨(R u7 Z725 7),(R Z4906 u84 84),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1564,(R (R Z5642 u63 63) u127 127),Z1564,Z1564⟩,⟨(R u121 Z2548 121),Z7037,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3644,(R Z7765 u28 28),Z3644,Z3644⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37253 ok37253)
